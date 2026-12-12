import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! Polynomial end of the repeated-word argument in linear-paths.md §2.
After isolating the nonconstant coordinates, an edge has as source
product the product of geometric sums at the destination. The final
product after a traversal cannot be a unit translation of the first.
-/

open Polynomial
namespace SigmaPolynomial

variable {p q r s : ℝ[X]}

lemma degree_two (hp : 0 < p.natDegree) (h : ∀ x : ℝ, p.eval x ≠ 0) :
    2 ≤ p.natDegree := by
  by_contra hn
  have hd : p.natDegree = 1 := by omega
  have hz : p.coeff 1 ≠ 0 := by
    rw [← hd]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp)
  apply h (-(p.coeff 0) / p.coeff 1)
  conv_lhs => arg 2; rw [eq_X_add_C_of_natDegree_le_one hd.le]
  rw [eval_add, eval_mul, eval_X, eval_C, eval_C, mul_div_cancel₀ _ hz, neg_add_cancel]

/-- The top two coefficients agree, and the common degree is at least two. -/
structure Agree (p q : ℝ[X]) : Prop where
  deg : p.natDegree = q.natDegree
  gap : (p-q).natDegree + 2 ≤ q.natDegree

lemma Agree.trans (a : Agree p q) (b : Agree q r) : Agree p r := by
  refine ⟨a.deg.trans b.deg, ?_⟩
  rw [show p-r = (p-q)+(q-r) by abel]
  have := natDegree_add_le (p-q) (q-r)
  have h := a.gap
  rw [b.deg] at h
  have := b.gap
  omega

lemma Agree.nz (a : Agree p q) : p ≠ 0 ∧ q ≠ 0 := by
  have h := a.gap
  have := a.deg
  exact ⟨ne_zero_of_natDegree_gt (n:=0) (by omega), ne_zero_of_natDegree_gt (n:=0) (by omega)⟩

lemma Agree.mul (a : Agree p q) (b : Agree r s) : Agree (p*r) (q*s) := by
  constructor
  · rw [natDegree_mul a.nz.1 b.nz.1, natDegree_mul a.nz.2 b.nz.2, a.deg, b.deg]
  rw [show p*r-q*s = (p-q)*r+q*(r-s) by ring, natDegree_mul a.nz.2 b.nz.2]
  have h := natDegree_add_le ((p-q)*r) (q*(r-s))
  have h₁ := natDegree_mul_le (p:=p-q) (q:=r)
  have h₂ := natDegree_mul_le (p:=q) (q:=r-s)
  have ha := a.gap
  have hb := b.gap
  have := b.deg
  omega

lemma geometric (hp : 2 ≤ p.natDegree) (e : ℕ) (he : 0 < e) :
    Agree (∑ i ∈ Finset.range (e+1), p^i) (p^e) := by
  have hd : (∑ i ∈ Finset.range e, p^i).natDegree ≤ (e-1)*p.natDegree := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    rw [natDegree_pow]
    have := Finset.mem_range.mp hi
    exact Nat.mul_le_mul_right _ (by omega)
  have h : (∑ i ∈ Finset.range e, p^i).natDegree + 2 ≤ (p^e).natDegree := by
    rw [natDegree_pow]
    have ht : (e-1)*p.natDegree + p.natDegree = e*p.natDegree := by
      rw [← Nat.succ_mul, show (e-1).succ = e by omega]
    omega
  rw [Finset.sum_range_succ, add_comm]
  exact ⟨natDegree_add_eq_left_of_natDegree_lt (by omega), by rw [add_sub_cancel_left]; exact h⟩

inductive Edge : ℝ[X] → ℝ[X] → Prop
  | single (p : ℝ[X]) (hp : 0 < p.natDegree) (h : ∀ x : ℝ, p.eval x ≠ 0)
      (e : ℕ) (he : 0 < e) : Edge (∑ i ∈ Finset.range (e+1), p^i) (p^e)
  | mul {p q r s : ℝ[X]} : Edge p q → Edge r s → Edge (p*r) (q*s)

lemma Edge.agree (e : Edge p q) : Agree p q := by
  induction e with
  | single p hp h e he => exact geometric (degree_two hp h) e he
  | mul _ _ ih ik => exact ih.mul ik

lemma shift (h : Agree p (taylor 1 p)) : False := by
  have hgap := h.gap
  rw [natDegree_taylor] at hgap
  let k := p.natDegree - 1
  have hk : k + 1 = p.natDegree := by unfold k; omega
  have hc : (p - taylor 1 p).coeff k = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  rw [coeff_sub, taylor_coeff] at hc
  have hlow : (hasseDeriv k p).natDegree ≤ 1 := by
    have := natDegree_hasseDeriv_le p k
    omega
  rw [eq_X_add_C_of_natDegree_le_one hlow, eval_add, eval_mul, eval_C, eval_X,
      eval_C, mul_one, hasseDeriv_coeff, hasseDeriv_coeff, Nat.zero_add,
      Nat.choose_self, Nat.cast_one, one_mul, Nat.add_comm 1 k,
      Nat.choose_succ_self_right] at hc
  have ha : (↑(k+1 : ℕ) : ℝ) * p.coeff (k+1) = 0 := by
    exact add_right_cancel (show _ + p.coeff k = 0 + p.coeff k by
      rw [zero_add]; exact (sub_eq_zero.mp hc).symm)
  have hb : (↑(k+1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [hk] at ha hb
  exact (mul_ne_zero hb (leadingCoeff_ne_zero.mpr
    (ne_zero_of_natDegree_gt (p:=p) (n:=0) (by omega)))) ha

theorem no_traversal (w : Relation.TransGen Edge p (taylor 1 p)) : False := by
  apply shift (p:=p)
  generalize taylor 1 p = q at *
  induction w with
  | single h => exact h.agree
  | tail _ h ih => exact ih.trans h.agree

#print axioms no_traversal
end SigmaPolynomial
