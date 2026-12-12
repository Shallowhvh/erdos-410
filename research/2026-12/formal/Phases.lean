import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max

/-!
# Conditional projections of the phase group

The abstract finite group argument in Section 4 of pairing.md.
We use additive notation. The coordinate groups can differ.
The trace dichotomy and the exclusion of matched pairs are external
inputs. The existence of the subgroup from the degree argument is also
external.
-/

namespace SigmaPhases

variable {G ι : Type*} [AddGroup G] {A : ι → Type*}
  [∀ i, AddGroup (A i)] (p : ∀ i, G →+ A i)

def fixes (S : Finset ι) (x : G) : Prop :=
  ∀ j ∈ S, p j x = 0

def Frozen (S : Finset ι) (i : ι) : Prop :=
  ∀ x, fixes p S x → p i x = 0

def Full (S : Finset ι) (i : ι) : Prop :=
  ∀ a, ∃ x, fixes p S x ∧ p i x = a

def stabilizer (S : Finset ι) : AddSubgroup G where
  carrier := {x | fixes p S x}
  zero_mem' := by intro j _; exact map_zero _
  add_mem' := by
    intro x y hx hy j hj
    rw [map_add, hx j hj, hy j hj, add_zero]
  neg_mem' := by
    intro x hx j hj
    rw [map_neg, hx j hj, neg_zero]

lemma matched {B C : Type*} [AddGroup B] [AddGroup C] (f : G →+ B) (g : G →+ C)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ x, f x = 0 ↔ g x = 0) :
    ∃ e : B ≃+ C, ∀ x, e (f x) = g x := by
  have hker : f.ker ≤ g.ker := fun x hx => (h x).mp hx
  let φ := f.liftOfSurjective hf ⟨g, hker⟩
  have hφ : ∀ x, φ (f x) = g x := by
    intro x
    exact f.liftOfRightInverse_comp_apply _ _ ⟨g, hker⟩ x
  have hbij : Function.Bijective φ := by
    constructor
    · intro a b hab
      obtain ⟨x, rfl⟩ := hf a
      obtain ⟨y, rfl⟩ := hf b
      rw [hφ, hφ] at hab
      exact sub_eq_zero.mp ((map_sub f x y).symm.trans
        ((h _).mpr ((map_sub g x y).trans (sub_eq_zero.mpr hab))))
    · intro c
      obtain ⟨x, rfl⟩ := hg c
      exact ⟨f x, hφ x⟩
  exact ⟨AddEquiv.ofBijective φ hbij, hφ⟩

/-- If fixing all the other coordinates freezes an active coordinate,
there is a projection on two coordinates, after fixing some of the
others, which is the entire graph of an isomorphism. -/
theorem pair_of_dependence [Fintype ι] [DecidableEq ι] (i : ι)
    (dich : ∀ S j, Frozen p S j ∨ Full p S j)
    (dep : Frozen p (Finset.univ.erase i) i) (act : ∃ x, p i x ≠ 0) :
    ∃ (j : ι) (S : Finset ι) (e : A j ≃+ A i), j ≠ i ∧ j ∉ S ∧ i ∉ S ∧
      Full p S j ∧ ∀ x, fixes p S x → e (p j x) = p i x := by
  classical
  let U := Finset.univ.erase i
  let D := U.powerset.filter fun J => Frozen p J i
  have hD : D.Nonempty := ⟨U, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), dep⟩⟩
  obtain ⟨J, hJ, hmin⟩ := Finset.exists_min_image D Finset.card hD
  obtain ⟨hsub, hjf⟩ := Finset.mem_filter.mp hJ
  have sub : J ⊆ U := Finset.mem_powerset.mp hsub
  have hne : J.Nonempty := by
    by_contra hn
    obtain ⟨x, hx⟩ := act
    exact hx (hjf x fun j hj => (hn ⟨j,hj⟩).elim)
  obtain ⟨j, hj⟩ := hne
  let S := J.erase j
  have hiJ : i ∉ J := fun h => Finset.notMem_erase _ _ (sub h)
  have hji : j ≠ i := by rintro rfl; exact hiJ hj
  have hnf : ¬ Frozen p S i := by
    intro hf
    have hSD : S ∈ D := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans sub), hf⟩
    exact (Finset.card_erase_lt_of_mem hj).not_ge (hmin S hSD)
  have hfa : Full p S i := (dich S i).resolve_left hnf
  have hji0 : ∀ x, fixes p S x → p j x = 0 → p i x = 0 := by
    intro x hx hjx
    apply hjf x
    intro k hk
    rcases eq_or_ne k j with rfl | hkj
    · exact hjx
    · exact hx k (Finset.mem_erase.mpr ⟨hkj,hk⟩)
  have hfb : Full p S j := by
    apply (dich S j).resolve_left
    intro hf
    exact hnf fun x hx => hji0 x hx (hf x hx)
  have hij0 : Frozen p (insert i S) j := by
    apply (dich (insert i S) j).resolve_right
    intro hb
    apply hnf
    intro x hx
    obtain ⟨y, hy, hyj⟩ := hb (p j x)
    have hsy : fixes p S y := fun k hk => hy k (Finset.mem_insert_of_mem hk)
    have hxy : fixes p S (x-y) := by
      intro k hk
      rw [map_sub, hx k hk, hsy k hk, sub_zero]
    have h := hji0 (x-y) hxy (by rw [map_sub, hyj, sub_self])
    rwa [map_sub, hy i (Finset.mem_insert_self _ _), sub_zero] at h
  let K := stabilizer p S
  let f := (p j).comp K.subtype
  let g := (p i).comp K.subtype
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨x,hx,he⟩ := hfb a
    exact ⟨⟨x,hx⟩,he⟩
  have hg : Function.Surjective g := by
    intro a
    obtain ⟨x,hx,he⟩ := hfa a
    exact ⟨⟨x,hx⟩,he⟩
  have hker : ∀ x, f x = 0 ↔ g x = 0 := by
    intro x
    refine ⟨hji0 x x.property, ?_⟩
    intro h
    apply hij0 x
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact h
    · exact x.property k hk
  obtain ⟨e,he⟩ := matched f g hf hg hker
  exact ⟨j, S, e, hji, Finset.notMem_erase _ _, fun h =>
    hiJ (Finset.mem_of_mem_erase h), hfb, fun x hx => he ⟨x,hx⟩⟩


/-- For a coordinate with no possible matched pair, the sum condition
eliminates all nonzero phases. In the application the β maps take each
phase to its sign after raising it to half of the row exponent. -/
theorem forced_zero [Fintype ι] (i : ι) {B : Type*} [AddCommGroup B]
    (β : ∀ j, A j →+ B)
    (sign : ∀ x, ∑ j, β j (p j x) = 0)
    (nontriv : ∃ a, β i a ≠ 0)
    (dich : ∀ S j, Frozen p S j ∨ Full p S j)
    (exclude : ∀ j S (e : A j ≃+ A i), j ≠ i → j ∉ S → i ∉ S →
      Full p S j → (∀ x, fixes p S x → e (p j x) = p i x) → False) :
    ∀ x, p i x = 0 := by
  classical
  have dep : Frozen p (Finset.univ.erase i) i := by
    apply (dich _ i).resolve_right
    intro full
    obtain ⟨a, ha⟩ := nontriv
    obtain ⟨x, hx, he⟩ := full a
    have h : ∑ j, β j (p j x) = β i (p i x) := by
      apply Finset.sum_eq_single
      · intro j hj hji
        rw [hx j (Finset.mem_erase.mpr ⟨hji,hj⟩), map_zero]
      · simp
    exact ha (by rw [← he, ← h, sign])
  intro x
  by_contra hx
  obtain ⟨j,S,e,hji,hj,hi,hf,he⟩ := pair_of_dependence p i dich dep ⟨x,hx⟩
  exact exclude j S e hji hj hi hf he

#print axioms pair_of_dependence
#print axioms forced_zero

end SigmaPhases
