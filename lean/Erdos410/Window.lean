import Mathlib

/-!
# Erdős 410, exponent 14: structure of a slow window

REPORT.md §2. If `a_{i+11} < A(1 + 1/Y)` with `A = a_i` and `Y ≥ 2`, then `a_i, …, a_{i+10}`
have all prime factors `> Y` (hence are odd) and `a_i, …, a_{i+9}` are perfect squares.
-/

namespace Erdos410

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

/-- Parity of a geometric sum with odd ratio. -/
lemma geom_sum_mod_two {p : ℕ} (hp : p % 2 = 1) (k : ℕ) :
    (∑ j ∈ range k, p ^ j) % 2 = k % 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp, one_pow]
    omega

/-- An odd number with odd divisor sum is a perfect square. -/
theorem isSquare_of_odd_sigma {m : ℕ} (hm : Odd m) (hs : Odd (σ 1 m)) : IsSquare m := by
  have h0 : m ≠ 0 := by rintro rfl; simp at hm
  rw [Nat.isSquare_iff_even_factorization]
  intro p hp
  by_cases hpm : p ∈ m.factorization.support
  · have hpodd : Odd p := by
      have hpd : p ∣ m := Nat.dvd_of_factorization_pos (Finsupp.mem_support_iff.mp hpm)
      exact hp.odd_of_ne_two (by rintro rfl; exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr hpd))
    have hmul := IsMultiplicative.multiplicative_factorization (σ 1) isMultiplicative_sigma h0
    have hdvd : σ 1 (p ^ m.factorization p) ∣ σ 1 m := by
      rw [hmul]; exact Finset.dvd_prod_of_mem _ hpm
    have hodd : Odd (σ 1 (p ^ m.factorization p)) := Odd.of_dvd_nat hs hdvd
    rw [sigma_one_apply_prime_pow hp, Nat.odd_iff,
      geom_sum_mod_two (Nat.odd_iff.mp hpodd)] at hodd
    rw [Nat.even_iff]; omega
  · rw [Finsupp.notMem_support_iff.mp hpm]; exact ⟨0, rfl⟩

lemma le_sigma {m : ℕ} (hm : m ≠ 0) : m ≤ σ 1 m := by
  rw [sigma_one_apply]
  exact single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self m hm)

/-- `σ(m) ≥ m + m/p` when `p ∣ m`, `p ≥ 2`. -/
lemma sigma_ge_of_dvd {m p : ℕ} (hm : m ≠ 0) (hp : 2 ≤ p) (hpm : p ∣ m) :
    m + m / p ≤ σ 1 m := by
  rw [sigma_one_apply]
  have hlt : m / p < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by omega)
  have hsub : ({m, m / p} : Finset ℕ) ⊆ m.divisors := by
    intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.mem_divisors_self _ hm
    · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hpm, hm⟩
  calc m + m / p = ∑ d ∈ ({m, m / p} : Finset ℕ), d := by
        rw [sum_pair (by omega)]
    _ ≤ ∑ d ∈ m.divisors, d := sum_le_sum_of_subset hsub

/-- The orbit `a k = σ^[k] n`. -/
def orbit (n k : ℕ) : ℕ := (σ 1)^[k] n

lemma orbit_succ (n k : ℕ) : orbit n (k + 1) = σ 1 (orbit n k) := by
  simp [orbit, Function.iterate_succ_apply']

lemma orbit_pos {n : ℕ} (hn : 1 ≤ n) : ∀ k, 1 ≤ orbit n k := by
  intro k; induction k with
  | zero => simpa [orbit] using hn
  | succ k ih => rw [orbit_succ]; exact ih.trans (le_sigma (by omega))

lemma orbit_mono {n : ℕ} (hn : 1 ≤ n) : Monotone (orbit n) :=
  monotone_nat_of_le_succ fun k => by
    rw [orbit_succ]; exact le_sigma (by have := orbit_pos hn k; omega)

/-- **Slow-window lemma** (REPORT.md §2). -/
theorem slow_window {n : ℕ} (hn : 2 ≤ n) (i : ℕ) (Y : ℝ) (hY : 2 ≤ Y)
    (hslow : (orbit n (i + 11) : ℝ) < orbit n i * (1 + 1 / Y)) :
    (∀ j ≤ 10, ∀ p : ℕ, p.Prime → p ∣ orbit n (i + j) → Y < p) ∧
    (∀ j ≤ 10, Odd (orbit n (i + j))) ∧
    (∀ j ≤ 9, IsSquare (orbit n (i + j))) := by
  have hmono := orbit_mono (n := n) (by omega)
  have hrough : ∀ j ≤ 10, ∀ p : ℕ, p.Prime → p ∣ orbit n (i + j) → Y < p := by
    intro j hj p hp hpd
    by_contra hpY
    push Not at hpY
    set m := orbit n (i + j)
    have hm0 : m ≠ 0 := by have := orbit_pos (n := n) (by omega) (i + j); omega
    have h1 := sigma_ge_of_dvd hm0 hp.two_le hpd
    rw [← orbit_succ] at h1
    have h2 : orbit n (i + j + 1) ≤ orbit n (i + 11) := hmono (by omega)
    have hAm : (orbit n i : ℝ) ≤ m := by exact_mod_cast hmono (by omega)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hcast : ((m / p : ℕ) : ℝ) = (m : ℝ) / p := Nat.cast_div hpd (by positivity)
    have h1r : (m : ℝ) + m / p ≤ orbit n (i + j + 1) := by rw [← hcast]; exact_mod_cast h1
    have h2r : (orbit n (i + j + 1) : ℝ) ≤ orbit n (i + 11) := by exact_mod_cast h2
    have hA0 : (0 : ℝ) ≤ orbit n i := by positivity
    have hinv : 1 / Y ≤ 1 / (p : ℝ) := one_div_le_one_div_of_le hp0 hpY
    have : (orbit n i : ℝ) * (1 + 1 / Y) ≤ m + m / p := by
      have e : (m : ℝ) + m / p = m * (1 + 1 / p) := by field_simp
      rw [e]
      calc (orbit n i : ℝ) * (1 + 1 / Y) ≤ orbit n i * (1 + 1 / p) :=
            mul_le_mul_of_nonneg_left (by linarith) hA0
        _ ≤ m * (1 + 1 / p) := mul_le_mul_of_nonneg_right hAm (by positivity)
    linarith
  have hodd : ∀ j ≤ 10, Odd (orbit n (i + j)) := by
    intro j hj
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro h2
    have := hrough j hj 2 Nat.prime_two h2
    push_cast at this; linarith
  refine ⟨hrough, hodd, fun j hj => ?_⟩
  apply isSquare_of_odd_sigma (hodd j (by omega))
  rw [← orbit_succ]
  exact hodd (j + 1) (by omega)

end Erdos410
