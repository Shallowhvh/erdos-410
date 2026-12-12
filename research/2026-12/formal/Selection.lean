import Mathlib.Topology.NoetherianSpace
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
open Set Topology TopologicalSpace

/-!
# Selecting a return with dense image

In a Noetherian space, sufficiently many finite trajectories force a return
which maps a closed set densely to itself. The equalities defining the
selected segment hold on that entire set. An arbitrary extra condition
(such as strict positivity) holds on one observed traversal only.
-/

namespace SigmaSelection

variable {X : Type*}

structure Run (X : Type*) where
  length : ℕ
  atTime : ℕ → X

noncomputable def hits (r : Run X) (S : Set X) : Finset ℕ := by
  classical
  exact (Finset.range r.length).filter fun i => r.atTime i ∈ S

@[simp] lemma mem_hits {r : Run X} {S : Set X} {i : ℕ} :
    i ∈ hits r S ↔ i < r.length ∧ r.atTime i ∈ S := by
  classical
  simp [hits]

def Often (R : Set (Run X)) (S : Set X) (A : ℕ) : Prop :=
  ∀ N, ∃ r ∈ R, N ≤ r.length ∧ r.length ≤ A * (hits r S).card

def Frequent (R : Set (Run X)) (S : Set X) : Prop :=
  ∃ A, 0 < A ∧ Often R S A

variable {R : Set (Run X)} {S T U : Set X} {A : ℕ}

lemma often_split (h : Often R U A) (hsub : U ⊆ S ∪ T) :
    Often R S (2*A) ∨ Often R T (2*A) := by
  by_contra! hfail
  obtain ⟨hs, ht⟩ := hfail
  unfold Often at hs ht
  push Not at hs ht
  obtain ⟨n, hs⟩ := hs
  obtain ⟨m, ht⟩ := ht
  obtain ⟨r, hr, hl, hc⟩ := h (max n m)
  have hh : hits r U ⊆ hits r S ∪ hits r T := by
    intro i hi
    obtain ⟨hlt, hu⟩ := mem_hits.mp hi
    exact Finset.mem_union.mpr ((hsub hu).imp (fun x => mem_hits.mpr ⟨hlt,x⟩)
      fun x => mem_hits.mpr ⟨hlt,x⟩)
  have hle := (Finset.card_le_card hh).trans (Finset.card_union_le _ _)
  have hn := hs r hr ((le_max_left n m).trans hl)
  have hm := ht r hr ((le_max_right n m).trans hl)
  have hu := hc.trans (Nat.mul_le_mul_left A hle)
  linarith

lemma infrequent_empty (R : Set (Run X)) : ¬ Frequent R ∅ := by
  rintro ⟨A, _, h⟩
  obtain ⟨r, _, h₁, h₂⟩ := h 1
  have : hits r ∅ = ∅ := by ext; simp
  rw [this] at h₂
  simp at h₂
  omega

lemma infrequent_union (hs : ¬ Frequent R S) (ht : ¬ Frequent R T) :
    ¬ Frequent R (S ∪ T) := by
  rintro ⟨A, ha, h⟩
  rcases often_split h (Set.Subset.refl _) with h' | h'
  · exact hs ⟨_, by omega, h'⟩
  · exact ht ⟨_, by omega, h'⟩

lemma infrequent_family {ι : Type*} {I : Set ι} (hI : I.Finite)
    (Z : ι → Set X) (hz : ∀ i, ¬ Frequent R (Z i)) :
    ¬ Frequent R (⋃ i ∈ I, Z i) := by
  induction I, hI using Set.Finite.induction_on with
  | empty => simpa using infrequent_empty R
  | @insert i I _ _ ih =>
      rw [Set.biUnion_insert]
      exact infrequent_union (hz i) ih

lemma close_hits (ha : 0 < A) (h : Often R S (2*A)) :
    ∃ r ∈ R, ∃ i ∈ hits r S, ∃ j ∈ hits r S, i < j ∧ j ≤ i + 4*A := by
  obtain ⟨r, hr, hlen, hcnt⟩ := h (4*A+1)
  let H := 4*A
  have hp : 0 < H := by dsimp [H]; omega
  have hcard : (Finset.range (r.length / H + 1)).card < (hits r S).card := by
    rw [Finset.card_range]
    by_contra! hle
    have h₁ := hcnt.trans (Nat.mul_le_mul_left _ hle)
    have h₂ := Nat.mul_div_le r.length H
    have h₃ : H * (r.length / H + 1) ≤ r.length + H := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    have he : H = 4*A := rfl
    rw [show 2*A = H / 2 by omega] at h₁
    have h₂' := Nat.mul_le_mul_right (r.length / H + 1) (show 2*(H/2) ≤ H by omega)
    rw [Nat.mul_assoc] at h₂'
    omega
  have hmap : MapsTo (fun i => i / H) (↑(hits r S) : Set ℕ)
      (↑(Finset.range (r.length / H + 1)) : Set ℕ) := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_hits.mp hi).1.le))
  obtain ⟨i, hi, j, hj, hne, he⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmap
  change i / H = j / H at he
  have h₁ := Nat.div_add_mod i H
  have h₂ := Nat.div_add_mod j H
  rw [he] at h₁
  have h₃ := Nat.mod_lt i hp
  have h₄ := Nat.mod_lt j hp
  have he' : H = 4*A := rfl
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact ⟨r, hr, i, hi, j, hj, hij, by omega⟩
  · exact ⟨r, hr, j, hj, i, hi, hji, by omega⟩


variable [TopologicalSpace X]

/-- A candidate segment map. The set observed may encode any additional
condition whatsoever, independent of the algebraic equalities. -/
structure Segment (X : Type*) [TopologicalSpace X] where
  move : X → X
  cont : Continuous move
  guard : Set X
  closed : IsClosed guard
  observed : Set X

def Covers (R : Set (Run X)) (H : ℕ) (I : Set (Segment X)) : Prop :=
  ∀ r ∈ R, ∀ i j, i < j → j < r.length → j ≤ i + H →
    ∃ s ∈ I, r.atTime i ∈ s.guard ∧ r.atTime i ∈ s.observed ∧
      s.move (r.atTime i) = r.atTime j

lemma minimal_set [NoetherianSpace X] (h : Frequent R univ) :
    ∃ Y : Set X, IsClosed Y ∧ Frequent R Y ∧
      ∀ C : Set X, IsClosed C → C ⊆ Y → Frequent R C → Y ⊆ C := by
  let B : Set (Closeds X) := {S | Frequent R (S : Set X)}
  have hb : B.Nonempty := ⟨⟨univ, isClosed_univ⟩, h⟩
  obtain ⟨Y, hY, hmin⟩ := wellFounded_lt.has_min B hb
  refine ⟨Y, Y.isClosed, hY, ?_⟩
  intro C hc hsub hfr
  let U : Closeds X := ⟨C, hc⟩
  have hle : U ≤ Y := hsub
  by_contra hh
  exact hmin U hfr (lt_of_le_not_ge hle hh)

/-- For each proposed return, either it works on all of Y with dense image,
or its departures or arrivals must belong to an infrequent set. -/
lemma exception (hc : IsClosed S)
    (hmin : ∀ C : Set X, IsClosed C → C ⊆ S → Frequent R C → S ⊆ C)
    (s : Segment X) :
    ∃ Z : Set X, ¬ Frequent R Z ∧ ∀ x ∈ S, x ∈ s.guard → s.move x ∈ S →
      x ∉ Z → s.move x ∉ Z → S ⊆ s.guard ∧ closure (s.move '' S) = S := by
  let C := S ∩ s.guard ∩ s.move ⁻¹' S
  have hc' : IsClosed C := (hc.inter s.closed).inter (hc.preimage s.cont)
  by_cases h : Frequent R C
  · have hs := hmin C hc' (fun _ hx => hx.1.1) h
    have him : closure (s.move '' S) ⊆ S := hc.closure_subset_iff.mpr
      (image_subset_iff.mpr (fun _ hx => (hs hx).2))
    by_cases h' : Frequent R (closure (s.move '' S))
    · refine ⟨∅, infrequent_empty _, fun _ _ _ _ _ _ => ⟨fun _ hx => (hs hx).1.2, ?_⟩⟩
      exact Set.Subset.antisymm him (hmin _ isClosed_closure him h')
    · exact ⟨_, h', fun x hS _ _ _ hn =>
        False.elim (hn (subset_closure (mem_image_of_mem s.move hS)))⟩
  · exact ⟨_, h, fun _ hS hg hf hn _ => False.elim (hn ⟨⟨hS, hg⟩, hf⟩)⟩

/-- Noetherian selection with dense image and an actual witnessed return. -/
theorem select [NoetherianSpace X]
    (runs : ∀ N, ∃ r ∈ R, N ≤ r.length)
    (J : ℕ → Set (Segment X))
    (fin : ∀ H, (J H).Finite)
    (cover : ∀ H, Covers R H (J H)) :
    ∃ (S : Set X) (H : ℕ) (s : Segment X), IsClosed S ∧ s ∈ J H ∧
      S ⊆ s.guard ∧ closure (s.move '' S) = S ∧
      ∃ r ∈ R, ∃ i j, i < j ∧ j < r.length ∧ r.atTime i ∈ S ∧
        r.atTime i ∈ s.observed ∧ s.move (r.atTime i) = r.atTime j := by
  classical
  have hr : Frequent R univ := by
    refine ⟨1, by decide, fun N => ?_⟩
    obtain ⟨r, hr, hn⟩ := runs N
    exact ⟨r, hr, hn, by simp [hits]⟩
  obtain ⟨Y, hc, ⟨A, hA, hfreq⟩, hmin⟩ := minimal_set hr
  choose Z hz hgood using exception hc hmin
  let bad := ⋃ i ∈ J (4*A), Z i
  have hbad : ¬ Frequent R bad := infrequent_family (fin _) Z hz
  have hsub : Y ⊆ (Y \ bad) ∪ bad := by
    intro x hx
    by_cases hb : x ∈ bad
    · exact Or.inr hb
    · exact Or.inl ⟨hx, hb⟩
  have hdiff := (often_split hfreq hsub).resolve_right (fun h => hbad ⟨_, by omega, h⟩)
  obtain ⟨r, hR, i, hi, j, hj, hlt, hle⟩ := close_hits hA hdiff
  obtain ⟨_, hyi, hzi⟩ := mem_hits.mp hi
  obtain ⟨hjr, hyj, hzj⟩ := mem_hits.mp hj
  obtain ⟨s, hs, hg, ho, he⟩ := cover _ r hR i j hlt hjr hle
  have hi' : r.atTime i ∉ Z s := fun hh => hzi (Set.mem_biUnion hs hh)
  have hj' : s.move (r.atTime i) ∉ Z s := he.symm ▸
    (show r.atTime j ∉ Z s from fun hh => hzj (Set.mem_biUnion hs hh))
  obtain ⟨hguard, hdense⟩ := hgood s _ hyi hg (he.symm ▸ hyj) hi' hj'
  exact ⟨Y, _, s, hc, hs, hguard, hdense, r, hR, i, j, hlt, hjr, hyi, ho, he⟩

#print axioms select


/-- Identity at every point after a fixed delay implies identity at the start.
We use a closed equality set since the Zariski topology need not be Hausdorff. -/
lemma pullback {f : X → X} (hf : Continuous f)
    (hd : closure (f '' S) = S) {D : Set X} (hc : IsClosed D)
    {N : ℕ} (hh : ∀ x ∈ S, f^[N] x ∈ D) : S ⊆ D := by
  have he : ∀ n : ℕ, closure (f^[n] '' S) = S := by
    intro n
    induction n with
    | zero =>
        have hs : IsClosed S := hd ▸ (isClosed_closure : IsClosed (closure (f '' S)))
        simp
    | succ n ih =>
        rw [Function.iterate_succ', Set.image_comp, ← closure_image_closure hf, ih, hd]
  have hsub : f^[N] '' S ⊆ D := image_subset_iff.mpr hh
  exact he N ▸ hc.closure_subset_iff.mpr hsub

/-- If a witnessed traversal strictly changes a quantity, eventual constancy
of every traversal with dense image excludes arbitrarily long paths. -/
theorem bounded [NoetherianSpace X] (J : ℕ → Set (Segment X))
    (fin : ∀ H, (J H).Finite)
    (cover : ∀ H, Covers R H (J H))
    (rigid : ∀ H, ∀ s ∈ J H, ∀ S : Set X, IsClosed S → S ⊆ s.guard →
      closure (s.move '' S) = S →
      ∃ (D : Set X) (N : ℕ), IsClosed D ∧ Disjoint D s.observed ∧
        ∀ x ∈ S, s.move^[N] x ∈ D) :
    ∃ N, ∀ r ∈ R, r.length < N := by
  by_contra! h
  obtain ⟨S,H,s,hc,hs,hg,hd,r,_,i,_,_,_,hx,ho,_⟩ := select h J fin cover
  obtain ⟨D,_,hf,hdis,he⟩ := rigid H s hs S hc hg hd
  exact Set.disjoint_left.mp hdis (pullback s.cont hd hf he hx) ho

#print axioms bounded

end SigmaSelection
