import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Two-step obstruction to a change of a quadratic inverse

This is the arithmetic part of Section 1 in rough.md, once one has
shown the rationality of the indicated image in the preceding row.
-/

open Finset Polynomial

namespace SigmaParity

def F {R : Type*} [Semiring R] (x : R) (d : ℕ) := ∑ i ∈ range (d+1), x^i

theorem cubic_forces_three {p q : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hd : p ∣ F q 2) : 3 ∣ F p 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hs : ∑ i ∈ range 3, (q : ZMod p)^i = 0 := by
    have h := (ZMod.natCast_eq_zero_iff _ p).mpr hd
    simpa [F] using h
  have h3 : (q : ZMod p)^3 = 1 := by
    apply sub_eq_zero.mp
    rw [← geom_sum_mul, hs, zero_mul]
  have hn : (q : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 3 ≠ 0)] at h3
    exact zero_ne_one h3
  have hn1 : (q : ZMod p) ≠ 1 := by
    intro h
    rw [h] at hs
    have h' : ((3 : ℕ) : ZMod p) = 0 := by simpa using hs
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff 3 p).mp h'))
  have hd3 : 3 ∣ p - 1 := by
    rw [← orderOf_eq_prime h3 hn1, orderOf_dvd_iff_pow_eq_one]
    exact ZMod.pow_card_sub_one_eq_one hn
  have hp1 : (p : ZMod 3) = 1 := by
    have h := (ZMod.natCast_eq_zero_iff (p-1) 3).mpr hd3
    rw [Nat.cast_sub hp.one_le, Nat.cast_one] at h
    exact sub_eq_zero.mp h
  apply (ZMod.natCast_eq_zero_iff _ 3).mp
  simpa [F, hp1] using ((ZMod.natCast_eq_zero_iff 3 3).mpr (dvd_refl 3))

lemma geom_odd (x : ℤ) (n : ℕ) : ¬ (2 : ℤ) ∣ F x (2*n) := by
  intro h
  have h0 : ((F x (2*n) : ℤ) : ZMod 2) = 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr
    simpa using h
  unfold F at h0
  rw [Int.cast_sum] at h0
  simp only [Int.cast_pow] at h0
  have cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases cases x with h | h
  · rw [h, geom_sum_succ] at h0
    simp at h0
  · rw [h] at h0
    have hz : (2 : ZMod 2) = 0 := by decide
    simp [hz] at h0

lemma rational_is_int {x : ℚ} {n : ℕ} (hn : n > 0)
    {m : ℤ} (h : F x n = (m : ℚ)) : ∃ y : ℤ, (y : ℚ) = x := by
  have hdeg : degree ((C m : ℤ[X]) * (X - 1) + 1) < ↑(n+1) := by
    have hle : degree ((C m : ℤ[X]) * (X - 1) + 1) ≤ 1 := by
      apply degree_add_le_of_degree_le
      · apply (degree_mul_le _ _).trans
        apply (add_le_add degree_C_le (degree_sub_le _ _)).trans
        simp; exact le_rfl
      · simp
    apply hle.trans_lt
    exact_mod_cast (by omega : 1 < n+1)
  have hint : IsIntegral ℤ x := by
    refine ⟨X^(n+1) - (C m * (X-1) + 1), monic_X_pow_sub hdeg, ?_⟩
    have hg := geom_sum_mul x (n+1)
    change F x n * (x-1) = _ at hg
    rw [h] at hg
    simp only [eval₂_sub, eval₂_add, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C, eval₂_one]
    change x^(n+1) - ((m : ℚ) * (x-1) + 1) = 0
    rw [hg]
    ring
  exact (isIntegrallyClosed_iff ℚ).mp inferInstance hint

/-- The conjugated right hand side cannot contain the other
quadratic root of an odd input. -/
theorem no_flip {p : ℕ} (hp : Odd p) {n : ℕ} (hn : 0 < n)
    {x : ℚ} {m : ℤ} (hm : (-(p : ℤ)-1) ∣ m)
    (he : F x (2*n) = (m : ℚ)) : False := by
  obtain ⟨z,hz⟩ := rational_is_int (by omega) he
  have h : F z (2*n) = m := by
    have hc : ((F z (2*n) : ℤ) : ℚ) = (m : ℚ) := by simpa [F,hz] using he
    exact_mod_cast hc
  apply geom_odd z n
  rw [h]
  apply dvd_trans _ hm
  obtain ⟨k,hk⟩ := hp
  refine ⟨-(k : ℤ)-1, ?_⟩
  rw [hk]
  push_cast
  ring

#print axioms cubic_forces_three
#print axioms no_flip

end SigmaParity
