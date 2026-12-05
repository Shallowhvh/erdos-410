import Mathlib

/-!
# Erdős 410, exponent 14: from block growth to `a_k > (k/1848)^14`

REPORT.md §7, last paragraph. Purely analytic: any monotone sequence with `a 0 ≥ 2` that grows
by the factor `1 + 1/Y` every 11 steps, `Y = max 11 (2 A^{1/14})`, satisfies the bound.
-/

namespace Erdos410

open Real

/-- The cutoff `Y = max(11, 2 A^{1/14})`. -/
noncomputable def cutoff (A : ℝ) : ℝ := max 11 (2 * A ^ ((14 : ℝ)⁻¹))

lemma pow_succ_le_aux (w : ℝ) (hw : 0 ≤ w) :
    ∀ n : ℕ, (1 + w) ^ (n + 1) ≤ 1 + (n + 1) * w * (1 + w) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (1 : ℝ) ≤ (1 + w) ^ (n + 1) := one_le_pow₀ (by linarith)
    have h2 : 0 ≤ (1 + w) ^ n := by positivity
    calc (1 + w) ^ (n + 1 + 1) = (1 + w) * (1 + w) ^ (n + 1) := by ring
      _ ≤ (1 + w) * (1 + (n + 1) * w * (1 + w) ^ n) := by
          exact mul_le_mul_of_nonneg_left ih (by linarith)
      _ = 1 + w + (n + 1) * w * (1 + w) ^ (n + 1) := by ring
      _ ≤ 1 + (↑(n + 1) + 1) * w * (1 + w) ^ (n + 1) := by
          push_cast; nlinarith [mul_le_mul_of_nonneg_left h1 hw]

/-- `(1 + 11z/168)^14 ≤ 1 + z` for `0 ≤ z ≤ 1/11`. -/
lemma key_ineq (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 11) :
    (1 + 11 * z / 168) ^ 14 ≤ 1 + z := by
  set w := 11 * z / 168 with hwdef
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 / 168 := by rw [hwdef]; linarith
  have h := pow_succ_le_aux w hw0 13
  have h13 : (1 + w) ^ 13 ≤ (169 / 168 : ℝ) ^ 13 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 13
  have hnum : (14 : ℝ) * (169 / 168) ^ 13 ≤ 168 / 11 := by norm_num
  have : (13 + 1 : ℝ) * w * (1 + w) ^ 13 ≤ 168 / 11 * w := by
    have := mul_le_mul_of_nonneg_left h13 hw0
    nlinarith
  have hz : 168 / 11 * w = z := by rw [hwdef]; ring
  push_cast at h
  linarith

/-- One block: `a_{i+11}^{1/14} ≥ a_i^{1/14} + 1/168`. -/
lemma block_step (A B : ℝ) (hA : 1 ≤ A) (hB : A * (1 + 1 / cutoff A) ≤ B) :
    A ^ ((14 : ℝ)⁻¹) + 1 / 168 ≤ B ^ ((14 : ℝ)⁻¹) := by
  set x := A ^ ((14 : ℝ)⁻¹) with hxdef
  have hx1 : 1 ≤ x := Real.one_le_rpow hA (by norm_num)
  have hx14 : x ^ (14 : ℕ) = A := by
    rw [hxdef]; exact_mod_cast Real.rpow_inv_natCast_pow (by linarith) (by norm_num)
  set Y := cutoff A with hY
  have hY11 : 11 ≤ Y := le_max_left _ _
  have hY2 : 2 * x ≤ Y := le_max_right _ _
  have hYx : Y ≤ 11 * x := max_le (by linarith) (by linarith)
  have hYpos : 0 < Y := by linarith
  set z := 1 / Y with hz
  have hz0 : 0 ≤ z := by positivity
  have hz1 : z ≤ 1 / 11 := by rw [hz]; exact one_div_le_one_div_of_le (by norm_num) hY11
  have hkey := key_ineq z hz0 hz1
  -- (x (1 + 11z/168))^14 ≤ A (1+z) ≤ B
  have hpow : (x * (1 + 11 * z / 168)) ^ (14 : ℕ) ≤ B := by
    rw [mul_pow, hx14]
    calc A * (1 + 11 * z / 168) ^ 14 ≤ A * (1 + z) :=
          mul_le_mul_of_nonneg_left hkey (by linarith)
      _ ≤ B := hB
  have hB0 : 0 ≤ B := by
    have : 0 ≤ (x * (1 + 11 * z / 168)) ^ (14 : ℕ) := by positivity
    linarith
  set b := B ^ ((14 : ℝ)⁻¹) with hbdef
  have hb14 : b ^ (14 : ℕ) = B := by
    rw [hbdef]; exact_mod_cast Real.rpow_inv_natCast_pow hB0 (by norm_num)
  have hb0 : 0 ≤ b := Real.rpow_nonneg hB0 _
  have hle : x * (1 + 11 * z / 168) ≤ b := by
    have h' : (x * (1 + 11 * z / 168)) ^ (14 : ℕ) ≤ b ^ (14 : ℕ) := by rw [hb14]; exact hpow
    exact (pow_le_pow_iff_left₀ (by positivity) hb0 (by norm_num)).1 h'
  -- x * 11 z / 168 = 11x/(168 Y) ≥ 1/168
  have hgain : 1 / 168 ≤ x * (11 * z / 168) := by
    rw [hz]
    rw [show x * (11 * (1 / Y) / 168) = (11 * x / Y) / 168 by ring]
    have : 1 ≤ 11 * x / Y := by rw [le_div_iff₀ hYpos]; linarith
    linarith
  nlinarith

/-- **Analytic reduction.** Block growth every 11 steps implies the k^14 bound. -/
theorem bound_of_blocks (a : ℕ → ℕ) (hmono : Monotone a) (h0 : 2 ≤ a 0)
    (hblock : ∀ i, (a i : ℝ) * (1 + 1 / cutoff (a i)) ≤ a (i + 11)) :
    ∀ k : ℕ, 1 ≤ k → ((k : ℝ) / 1848) ^ (14 : ℕ) < a k := by
  set g : ℕ → ℝ := fun i => (a i : ℝ) ^ ((14 : ℝ)⁻¹) with hg
  have ha1 : ∀ i, (1 : ℝ) ≤ a i := fun i => by
    have := hmono (Nat.zero_le i); exact_mod_cast (by omega : 1 ≤ a i)
  have hgmono : Monotone g := fun i j hij => by
    simp only [hg]
    exact Real.rpow_le_rpow (by linarith [ha1 i]) (by exact_mod_cast hmono hij) (by norm_num)
  have hg0 : 1 < g 0 := by
    simp only [hg]
    exact Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < a 0)) (by norm_num)
  have hstep : ∀ m : ℕ, g 0 + m / 168 ≤ g (11 * m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have := block_step (a (11 * m)) (a (11 * m + 11)) (ha1 _) (hblock _)
      have e : 11 * (m + 1) = 11 * m + 11 := by ring
      simp only [hg] at ih ⊢; rw [e]; push_cast; linarith
  intro k _
  set m := k / 11
  have hkm : 11 * m ≤ k := Nat.mul_div_le k 11
  have hk : (k : ℝ) < 11 * (m + 1) := by
    have : k < 11 * (m + 1) := by omega
    exact_mod_cast this
  have hgk : g 0 + m / 168 ≤ g k := (hstep m).trans (hgmono hkm)
  have hlt : (k : ℝ) / 1848 < g k := by
    have : (k : ℝ) / 1848 < 1 + m / 168 := by
      have hm0 : (0 : ℝ) ≤ m := by positivity
      rw [div_lt_iff₀ (by norm_num)]; nlinarith
    linarith
  have hgk14 : g k ^ (14 : ℕ) = a k := by
    simp only [hg]; exact_mod_cast Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
  rw [← hgk14]
  exact pow_lt_pow_left₀ hlt (by positivity) (by norm_num)

end Erdos410
