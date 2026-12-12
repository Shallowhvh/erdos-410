import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Union

/-!
Parity argument of fourth.md. A disjoint leading monomial per equation
allows arbitrary sums of terms depending on fewer variables.
No hypotheses about prime distributions are formalized here.
-/

namespace SigmaBits

open Finset

abbrev Bit := ZMod 2

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    [DecidableEq ι] [DecidableEq κ]

def flip {α : Type} [DecidableEq α] (j : α) (x : α → Bit) (k : α) : Bit :=
  if k = j then x k + 1 else x k

lemma cancel (b : Bit) : b + b = 0 := by
  have h : ∀ b : Bit, b + b = 0 := by decide
  exact h b

lemma flip_sum {α : Type} [Fintype α] [DecidableEq α]
    (j : α) (f : (α → Bit) → Bit) (hf : ∀ x, f (flip j x) = f x) :
    ∑ x, f x = 0 := by
  refine sum_involution (fun x _ => flip j x) ?_ ?_ (fun _ _ => mem_univ _) ?_
  · intro x _
    rw [hf, cancel]
  · intro x _ _ h
    have hh := congrFun h j
    simp [flip] at hh
  · intro x _
    funext k
    by_cases h : k = j
    · simp [h, flip, add_assoc, cancel]
    · simp [h, flip]

def supportSet (s : ι → τ → Finset (ι × κ))
    (i : ι) : Option τ → Finset (ι × κ)
  | none => univ.image (fun k => (i,k))
  | some a => s i a

def term (t : ι → τ → ((ι × κ) → Bit) → Bit)
    (x : (ι × κ) → Bit) (i : ι) : Option τ → Bit
  | none => ∏ k, x (i,k)
  | some a => t i a x

lemma leading :
    ∑ x : (ι × κ) → Bit, (∏ i, ∏ k, x (i,k)) = 1 := by
  rw [sum_eq_single (fun _ => 1)]
  · simp
  · intro x _ hx
    have hz : ∃ v, x v = 0 := by
      by_contra hn
      apply hx
      funext v
      have ht : ∀ z : Bit, z ≠ 0 → z = 1 := by decide
      exact ht _ (fun h => hn ⟨v,h⟩)
    obtain ⟨⟨i,k⟩,hi⟩ := hz
    exact prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ k) hi)
  · simp

omit [Fintype τ] in
lemma unused (s : ι → τ → Finset (ι × κ))
    (hs : ∀ i a, (s i a).card < Fintype.card κ)
    (c : ι → Option τ) (hc : c ≠ fun _ => none) :
    ∃ v, ∀ i, v ∉ supportSet s i (c i) := by
  have hlt : (univ.biUnion (fun i => supportSet s i (c i))).card <
      (univ : Finset (ι × κ)).card := by
    apply lt_of_le_of_lt card_biUnion_le
    calc
      ∑ i, (supportSet s i (c i)).card < ∑ _i : ι, Fintype.card κ := by
        apply sum_lt_sum
        · intro i _
          cases c i with
          | none => simpa [supportSet] using
              (card_image_le (s := (univ : Finset κ)) (f := fun k => (i,k)))
          | some a => exact (hs i a).le
        · have h : ∃ i, c i ≠ none := by
            by_contra hn
            exact hc (funext (fun i => by_contra (fun he => hn ⟨i,he⟩)))
          obtain ⟨i,hi⟩ := h
          refine ⟨i,mem_univ i,?_⟩
          cases he : c i with
          | none => exact (hi he).elim
          | some a => exact hs i a
      _ = _ := by simp [Fintype.card_prod]
  by_contra hn
  have eq : univ.biUnion (fun i => supportSet s i (c i)) = univ := by
    apply eq_univ_of_forall
    intro v
    by_contra h
    exact hn ⟨v, fun i hi => h (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)⟩
  rw [eq] at hlt
  exact (lt_irrefl _ hlt)

theorem block_sum (s : ι → τ → Finset (ι × κ))
    (t : ι → τ → ((ι × κ) → Bit) → Bit)
    (hs : ∀ i a, (s i a).card < Fintype.card κ)
    (ht : ∀ i a x y, (∀ j ∈ s i a, x j = y j) → t i a x = t i a y) :
    ∑ x : (ι × κ) → Bit, ∏ i, ((∏ k, x (i,k)) + ∑ a, t i a x) = 1 := by
  classical
  have eq (x : (ι × κ) → Bit) (i : ι) :
      (∏ k, x (i,k)) + ∑ a, t i a x = ∑ a, term t x i a := by
    rw [Fintype.sum_option]
    rfl
  simp_rw [eq, Fintype.prod_sum]
  rw [sum_comm, sum_eq_single (fun _ : ι => (none : Option τ))]
  · exact leading
  · intro c _ hc
    obtain ⟨v,hv⟩ := unused s hs c hc
    apply flip_sum v
    intro x
    apply prod_congr rfl
    intro i _
    have h := hv i
    cases he : c i with
    | none =>
        rw [he] at h
        apply prod_congr rfl
        intro k _
        have hne : (i,k) ≠ v := by
          intro hg
          exact h (mem_image.mpr ⟨k,mem_univ _,hg⟩)
        simp [flip, hne]
    | some a =>
        rw [he] at h
        apply ht i a
        intro j hj
        have hne : j ≠ v := fun eqj => h (eqj ▸ hj)
        simp [flip, hne]
  · simp

theorem block_nonzero (s : ι → τ → Finset (ι × κ))
    (t : ι → τ → ((ι × κ) → Bit) → Bit)
    (hs : ∀ i a, (s i a).card < Fintype.card κ)
    (ht : ∀ i a x y, (∀ j ∈ s i a, x j = y j) → t i a x = t i a y) :
    ∃ x : (ι × κ) → Bit, ∀ i, ((∏ k, x (i,k)) + ∑ a, t i a x) = 1 := by
  classical
  by_contra hn
  have hzero : ∀ x : (ι × κ) → Bit, (∏ i, ((∏ k, x (i,k)) + ∑ a, t i a x)) = 0 := by
    intro x
    by_contra h
    apply hn
    refine ⟨x, fun i => ?_⟩
    have ht' : ∀ z : Bit, z ≠ 0 → z = 1 := by decide
    apply ht'
    intro hz
    exact h (prod_eq_zero (mem_univ i) hz)
  have h := block_sum s t hs ht
  simp_rw [hzero] at h
  simp at h

#print axioms block_sum
#print axioms block_nonzero

end SigmaBits
