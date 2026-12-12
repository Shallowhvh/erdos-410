import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
open Finset

/-!
The sumset lemma from synchronization.md. Instead of maximizing the size
of the fiber D_y, inject triples directly into a product of two finite sets.
-/

namespace SigmaSync

def Preserves (A : Finset ℕ) (N h : ℕ) : Prop :=
  ∀ a ∈ A, a+h < N → a+h ∈ A

def Missing (A H : Finset ℕ) (h : ℕ → ℕ) : Prop :=
  ∀ a ∈ A, h a ∈ H ∧ ∀ b ∈ A, b + h a ≠ a

def sums (H : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | i+1 => ((sums H i) ×ˢ H).image fun (a,b) => a+b

def seq (h : ℕ → ℕ) (y : ℕ) : ℕ → ℕ
  | 0 => y
  | i+1 => seq h y i + h (seq h y i)

variable {A H : Finset ℕ} {N d r : ℕ} {h : ℕ → ℕ}

lemma base_zero : Preserves A N 0 := fun _ ha _ => ha

lemma combine {s t : ℕ} (hs : Preserves A N s) (ht : Preserves A N t) :
    Preserves A N (s+t) := by
  intro a ha hlt
  rw [← Nat.add_assoc] at hlt ⊢
  exact ht _ (hs _ ha (by omega)) hlt

lemma sums_ok (hp : ∀ b ∈ H, Preserves A N b) (hd : ∀ b ∈ H, b ≤ d)
    (i : ℕ) (s : ℕ) (hs : s ∈ sums H i) :
    Preserves A N s ∧ s ≤ i*d := by
  induction i generalizing s with
  | zero =>
      rw [sums, mem_singleton] at hs
      subst s
      exact ⟨base_zero, Nat.zero_le _⟩
  | succ i ih =>
      rw [sums, mem_image] at hs
      obtain ⟨⟨a,b⟩, hab, rfl⟩ := hs
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      obtain ⟨hpa,hda⟩ := ih _ ha
      rw [Nat.succ_mul]
      exact ⟨combine hpa (hp _ hb), Nat.add_le_add hda (hd _ hb)⟩

lemma seq_ok (hp : ∀ b ∈ H, Preserves A N b) (hd : ∀ b ∈ H, b ≤ d)
    (hm : Missing A H h) {y : ℕ} (hy : y ∈ A) (j : ℕ) (hl : y+j*d < N) :
    seq h y j ∈ A ∧ seq h y j ≤ y+j*d := by
  induction j with
  | zero => exact ⟨hy, Nat.le_add_right _ _⟩
  | succ j ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc] at hl ⊢
    obtain ⟨hz,hb⟩ := ih (by omega)
    have hh := (hm _ hz).1
    have := Nat.add_le_add hb (hd _ hh)
    exact ⟨hp _ hh _ hz (lt_of_le_of_lt this hl), this⟩

lemma seq_eq (h : ℕ → ℕ) (y j : ℕ) :
    seq h y j = y + ∑ b ∈ range j, h (seq h y b) := by
  induction j with
  | zero => simp [seq]
  | succ j ih => rw [sum_range_succ, ← Nat.add_assoc, ← ih, seq]

/-- Two admissible partial sums cannot give the same translate at different indices. -/
lemma separated (hp : ∀ b ∈ H, Preserves A N b) (hd : ∀ b ∈ H, b ≤ d)
    (hm : Missing A H h) {y : ℕ} (hy : y ∈ A) (hl : y+r*d < N)
    {a s u l j : ℕ} (ha : a ∈ A) (he : a+s = y) (hu : Preserves A N u)
    (hlj : l < j) (hjr : j < r) :
    s + h (seq h y l) ≠ u + h (seq h y j) := by
  intro eq
  have hs (b : ℕ) (hb : b ≤ r) :=
    seq_ok hp hd hm hy b (lt_of_le_of_lt (Nat.add_le_add_left
      (Nat.mul_le_mul_right d hb) y) hl)
  let f := fun b => h (seq h y b)
  let w := ∑ b ∈ (range j).erase l, f b
  have hw : Preserves A N w := by
    refine sum_induction f (Preserves A N) (fun _ _ => combine) base_zero ?_
    intro b hb
    have hb' := mem_range.mp (mem_erase.mp hb).2
    exact hp _ (hm _ (hs b (by omega)).1).1
  have ej : seq h y j = y + (h (seq h y l) + w) := by
    exact (seq_eq h y j).trans
      (congrArg (y + ·) (add_sum_erase (range j) f (mem_range.mpr hlj)).symm)
  have eb : a + (u+w) + h (seq h y j) = seq h y j := by omega
  obtain ⟨hz, hb⟩ := hs j hjr.le
  have hbd : y+j*d < N :=
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right d hjr.le) y) hl
  exact (hm _ hz).2 _ (combine hu hw _ ha (by omega)) eb


def early (A : Finset ℕ) (N r d : ℕ) : Finset ℕ :=
  A.filter fun a => a+2*(r*d) < N

lemma count_early (ha : ∀ a ∈ A, a < N) (hr : 4*(r*d) ≤ A.card) :
    A.card ≤ 2*(early A N r d).card := by
  have hsub : A ⊆ early A N r d ∪ Ico (N-2*(r*d)) N := by
    intro a h
    rw [mem_union, early, mem_filter, mem_Ico]
    have := ha a h
    by_cases hl : a+2*(r*d) < N
    · exact Or.inl ⟨h,hl⟩
    exact Or.inr (by omega)
  have hh := (card_le_card hsub).trans (card_union_le _ _)
  rw [Nat.card_Ico] at hh
  omega

def encode (h : ℕ → ℕ) (v : (ℕ × ℕ) × ℕ) : ℕ × ℕ :=
  let y := v.1.1 + v.1.2
  (y, v.1.2 + h (seq h y v.2))

lemma step_count (ha : ∀ a ∈ A, a < N)
    (hp : ∀ b ∈ H, Preserves A N b) (hd : ∀ b ∈ H, b ≤ d)
    (hm : Missing A H h) (hr : 4*(r*d) ≤ A.card) (i : ℕ) (hi : i < r) :
    (A.card*r) * (sums H i).card ≤ 2*N * (sums H (i+1)).card := by
  have hy {a s : ℕ} (he : a ∈ early A N r d) (hs : s ∈ sums H i) :
      a+s ∈ A ∧ a+s+r*d < N := by
    obtain ⟨h0,h1⟩ := mem_filter.mp he
    obtain ⟨hs0,hs1⟩ := sums_ok hp hd i _ hs
    have := Nat.mul_le_mul_right d hi.le
    exact ⟨hs0 _ h0 (by omega), by omega⟩
  have hcount :
      ((early A N r d ×ˢ sums H i) ×ˢ range r).card ≤
        (range N ×ˢ sums H (i+1)).card := by
    apply card_le_card_of_injOn (encode h)
    · rintro ⟨⟨a,s⟩,j⟩ hx
      obtain ⟨has,hj⟩ := mem_product.mp hx
      obtain ⟨he,hs⟩ := mem_product.mp has
      have hj' : j < r := mem_range.mp hj
      obtain ⟨hy0,hy1⟩ := hy (a := a) (s := s) he hs
      have := Nat.mul_le_mul_right d hj'.le
      have hh := (hm _ (seq_ok hp hd hm hy0 j (by omega)).1).1
      exact mem_product.mpr ⟨mem_range.mpr (by dsimp [encode]; omega),
        mem_image.mpr ⟨(s, _), mem_product.mpr ⟨hs,hh⟩, rfl⟩⟩
    · rintro ⟨⟨a,s⟩,l⟩ hx ⟨⟨b,u⟩,j⟩ hz eq
      obtain ⟨has,hl⟩ := mem_product.mp hx
      obtain ⟨he,hs⟩ := mem_product.mp has
      obtain ⟨hbu,hj⟩ := mem_product.mp hz
      obtain ⟨hb,hu⟩ := mem_product.mp hbu
      obtain ⟨hy0,hy1⟩ := hy (a := a) (s := s) he hs
      obtain ⟨hz0,hz1⟩ := hy hb hu
      simp only [encode, Prod.mk.injEq] at eq
      rcases lt_trichotomy l j with lt | rfl | gt
      · exact False.elim (separated hp hd hm hy0 hy1 (mem_filter.mp he).1
          (show a+s = _ from rfl) (sums_ok hp hd i u hu).1 lt (mem_range.mp hj)
          (by simpa only [eq.1] using eq.2))
      · have hsu : s = u := by
          have heq := eq.2
          rw [eq.1] at heq
          exact Nat.add_right_cancel heq
        have hab : a = b := by omega
        rw [hsu, hab]
      · exact False.elim (separated hp hd hm hz0 hz1 (mem_filter.mp hb).1
          (show b+u = _ from rfl) (sums_ok hp hd i s hs).1 gt (mem_range.mp hl)
          (by simpa only [eq.1] using eq.2.symm))
  simp only [card_product, card_range] at hcount
  calc
    _ ≤ (2*(early A N r d).card*r) * (sums H i).card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (count_early ha hr))
    _ = 2*((early A N r d).card * (sums H i).card * r) := by ac_rfl
    _ ≤ 2*(N*(sums H (i+1)).card) := Nat.mul_le_mul_left _ hcount
    _ = _ := (Nat.mul_assoc _ _ _).symm


/-- Inequality (5) of synchronization.md with denominators cleared. -/
theorem sync_bound (hN : 0 < N) (ha : ∀ a ∈ A, a < N)
    (hp : ∀ b ∈ H, Preserves A N b) (hd : ∀ b ∈ H, b ≤ d)
    (hmiss : ∀ a ∈ A, ∃ u ∈ H, ∀ b ∈ A, b + u ≠ a)
    (hr : 4*(r*d) ≤ A.card) : (A.card*r)^r ≤ (2*N)^r * N := by
  classical
  let f := fun a => if hx : a ∈ A then (hmiss a hx).choose else 0
  have hm : Missing A H f := by
    intro a hx
    simp only [f, dite_eq_left hx]
    exact (hmiss a hx).choose_spec
  have hc : A.card ≤ N := (card_le_card
    (show A ⊆ range N from fun a h => mem_range.mpr (ha _ h))).trans (by simp)
  have hb (i : ℕ) (hi : i ≤ r) : (A.card*r)^i ≤ (2*N)^i * (sums H i).card := by
    induction i with
    | zero => simp [sums]
    | succ i ih =>
      rw [pow_succ, pow_succ]
      calc
        _ ≤ ((2*N)^i * (sums H i).card) * (A.card*r) :=
          Nat.mul_le_mul_right _ (ih (by omega))
        _ = (2*N)^i * ((A.card*r) * (sums H i).card) := by ac_rfl
        _ ≤ (2*N)^i * (2*N * (sums H (i+1)).card) :=
          Nat.mul_le_mul_left _ (step_count ha hp hd hm hr i hi)
        _ = _ := (Nat.mul_assoc _ _ _).symm
  have hsub : sums H r ⊆ range N := by
    intro t ht
    have := (sums_ok hp hd r t ht).2
    exact mem_range.mpr (by omega)
  exact (hb r le_rfl).trans
    (Nat.mul_le_mul_left _ ((card_le_card hsub).trans (by simp)))

#print axioms sync_bound
end SigmaSync
