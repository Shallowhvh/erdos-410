import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Projection step of the spectral argument in series.md.
Block averages in a common label space are projections. The construction
of the labels and the lift to monomials are separate written arguments.
-/

namespace SigmaProjection

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

inductive Chain (x : V) : V → Prop where
  | start : Chain x x
  | step {y : V} (h : Chain x y) (U : Submodule ℂ V)
      [U.HasOrthogonalProjection] : Chain x (U.starProjection y)

lemma rigid {x y : V} (h : Chain x y) : ‖y‖ ≤ ‖x‖ ∧ (‖x‖ ≤ ‖y‖ → y = x) := by
  induction h with
  | start => exact ⟨le_rfl, fun _ => rfl⟩
  | @step y h U hU ih =>
    have hy := U.norm_starProjection_apply_le y
    refine ⟨hy.trans ih.1, fun hxy => ?_⟩
    have hmem := (U.mem_iff_norm_starProjection y).mpr (le_antisymm hy (ih.1.trans hxy))
    exact (U.starProjection_eq_self_iff.mpr hmem).trans (ih.2 (hxy.trans hy))

theorem closed_word {x : V} {c : ℂ} (hx : x ≠ 0) (h : Chain x (c • x)) :
    ‖c‖ < 1 ∨ c = 1 := by
  rcases lt_or_ge ‖c‖ 1 with hc|hc
  · exact Or.inl hc
  have hm : ‖x‖ ≤ ‖c • x‖ := by
    rw [norm_smul]
    exact le_mul_of_one_le_left (norm_nonneg _) hc
  have he : c • x = (1 : ℂ) • x := (rigid h).2 hm |>.trans (one_smul ℂ x).symm
  exact Or.inr (smul_left_injective ℂ hx he)

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

def blockSpace (g : I → J) : Submodule ℂ (EuclideanSpace ℂ I) where
  carrier := {u | ∃ w : J → ℂ, ∀ i, u i = w (g i)}
  add_mem' := by
    rintro x y ⟨v,hv⟩ ⟨w,hw⟩
    exact ⟨v+w, fun i => by simp only [PiLp.add_apply, Pi.add_apply, hv, hw]⟩
  zero_mem' := ⟨0, fun i => by simp⟩
  smul_mem' := by
    rintro c x ⟨v,hv⟩
    exact ⟨c • v, fun i => by simp only [PiLp.smul_apply, Pi.smul_apply, hv]⟩

/-- The new vector is constant on each block and has the old sum there. -/
theorem block_projection (g : I → J) (x y : EuclideanSpace ℂ I)
    (hy : ∃ v : J → ℂ, ∀ i, y i = v (g i))
    (hs : ∀ j, ∑ i with g i = j, x i = ∑ i with g i = j, y i) :
    (blockSpace g).starProjection x = y := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hy ?_
  rintro z ⟨v,hv⟩
  rw [PiLp.inner_apply, ← Finset.sum_fiberwise _ g]
  apply Finset.sum_eq_zero
  intro j _
  calc
    _ = ∑ i with g i = j, v j * (starRingEnd ℂ) (x i - y i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [RCLike.inner_apply, PiLp.sub_apply, hv, (Finset.mem_filter.mp hi).2]
    _ = 0 := by rw [← Finset.mul_sum, ← map_sum, Finset.sum_sub_distrib, hs j,
      sub_self, map_zero, mul_zero]

/-- When the block sizes are eᵢdᵢ and their overlaps are cᵢⱼhⱼ,
the averaging equation in series.md implies an actual projection step.
The normalization is absorbed in the input v and output w. -/
theorem allocation {K : Type*} [Fintype K] [DecidableEq K]
    {x y : EuclideanSpace ℂ I} (old : I → J) (new : I → K)
    (v : J → ℂ) (w : K → ℂ)
    (e d : K → ℕ) (c : K → J → ℕ) (h : J → ℕ)
    (hx : ∀ a, x a = v (old a)) (hy : ∀ a, y a = w (new a))
    (sizes : ∀ i, (Finset.univ.filter fun a => new a = i).card = e i * d i)
    (overlaps : ∀ i j, ((Finset.univ.filter fun a => new a = i).filter
      fun a => old a = j).card = c i j * h j)
    (avg : ∀ i, (e i * d i) • w i = ∑ j, (c i j * h j) • v j) :
    (blockSpace new).starProjection x = y := by
  refine block_projection new x y ⟨w,hy⟩ ?_
  intro i
  rw [← Finset.sum_fiberwise _ old]
  calc
    _ = ∑ j, (c i j * h j) • v j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← overlaps i j, ← Finset.sum_const]
        apply Finset.sum_congr rfl
        intro a ha
        rw [hx, (Finset.mem_filter.mp ha).2]
    _ = (e i * d i) • w i := (avg i).symm
    _ = _ := by
        rw [← sizes i, ← Finset.sum_const]
        apply Finset.sum_congr rfl
        intro a ha
        rw [hy, (Finset.mem_filter.mp ha).2]

#print axioms allocation
#print axioms block_projection
#print axioms closed_word
end SigmaProjection
