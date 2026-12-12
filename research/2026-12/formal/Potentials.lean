import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-!
A rigidity theorem for prime-weight arguments on full divisor sums.
Compare potentials.md. There is no hypothesis on growth, the signs of
the weights, or the attainment of extrema over primes.
-/

namespace SigmaPotential

def AdditiveWeight (W : ℕ → ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → W (a * b) = W a + W b

noncomputable def slope (W : ℕ → ℝ) (p : ℕ) : ℝ := W p / Real.log (p : ℝ)

variable {W : ℕ → ℝ} {m n p q : ℕ}

lemma log_add (hm : 0 < m) (hn : 0 < n) :
    Real.log ((m * n : ℕ) : ℝ) = Real.log (m : ℝ) + Real.log (n : ℝ) := by
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

lemma AdditiveWeight.one (hW : AdditiveWeight W) : W 1 = 0 := by
  have h := hW 1 1 (by decide) (by decide)
  rw [one_mul] at h
  linarith

lemma AdditiveWeight.pow (hW : AdditiveWeight W) (hp : 0 < p) (e : ℕ) :
    W (p ^ e) = e * W p := by
  induction e with
  | zero => simp [hW.one]
  | succ e ih =>
    rw [pow_succ, hW _ _ (pow_pos hp _) hp, ih, Nat.cast_succ]
    ring

lemma log_pos (hp : p.Prime) : 0 < Real.log (p : ℝ) :=
  Real.log_pos (by exact_mod_cast hp.one_lt)

lemma weight (W : ℕ → ℝ) (hp : p.Prime) :
    W p = slope W p * Real.log p := by
  exact (div_mul_cancel₀ _ (log_pos hp).ne').symm

lemma AdditiveWeight.lower (hW : AdditiveWeight W) {s : ℝ}
    (hm : 0 < m) (h : ∀ q : ℕ, q.Prime → q ∣ m → s ≤ slope W q) :
    s * Real.log m ≤ W m := by
  induction m using Nat.recOnMul with
  | zero => omega
  | one => simp [hW.one]
  | prime p hp =>
    rw [weight W hp]
    exact mul_le_mul_of_nonneg_right (h p hp (dvd_refl _)) (log_pos hp).le
  | mul a b ha hb =>
    have h₁ := Nat.pos_of_mul_pos_right hm
    have h₂ := Nat.pos_of_mul_pos_left hm
    rw [hW _ _ h₁ h₂, log_add h₁ h₂, mul_add]
    exact add_le_add
      (ha h₁ fun q hq hd => h q hq (hd.trans (dvd_mul_right a b)))
      (hb h₂ fun q hq hd => h q hq (hd.trans (dvd_mul_left b a)))

lemma geom (hp : p.Prime) (e : ℕ) :
    σ 1 (p ^ e) * (p - 1) + 1 = p ^ (e+1) := by
  rw [sigma_one_apply_prime_pow hp]
  simpa only [Nat.sub_add_cancel hp.one_lt.le] using geom_sum_mul_add (p - 1) (e+1)

lemma sigma_prime (hp : p.Prime) : σ 1 p = p + 1 := by
  simpa [sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i := 1) hp

lemma pp_bounds (hp : p.Prime) (e : ℕ) :
    p ^ e ≤ σ 1 (p ^ e) ∧ σ 1 (p ^ e) ≤ 2 * p ^ e := by
  constructor
  · rw [sigma_one_apply_prime_pow hp]
    exact single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_self e))
  · have h := geom hp e
    rw [pow_succ] at h
    have hp2 := hp.two_le
    apply (mul_le_mul_iff_left₀ (by omega : 0 < p - 1)).mp
    calc
      _ ≤ p ^ e * p := by omega
      _ ≤ p ^ e * (2 * (p-1)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring

/-- Lifting target prime powers in one step, with arbitrarily large inputs. -/
lemma hit (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (a N : ℕ) :
    ∃ e : ℕ, N < p ^ e ∧ q ^ a ∣ σ 1 (p ^ e) := by
  let D := q ^ a * (p - 1)
  have hp2 := hp.two_le
  have hD : 0 < D := Nat.mul_pos (pow_pos hq.pos _) (by omega)
  have hc : p.Coprime D :=
    ((Nat.coprime_primes hp hq).mpr hne).pow_right a |>.mul_right
      ((Nat.coprime_self_sub_right hp.one_lt.le).mpr (Nat.coprime_one_right p))
  have h : N + 1 ≤ D.totient * (N + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr hD)
  let e := D.totient * (N + 1) - 1
  refine ⟨e, ?_, ?_⟩
  · exact Nat.lt_two_pow_self.trans_le ((Nat.pow_le_pow_left hp2 N).trans
      (Nat.pow_le_pow_right hp.pos (by unfold e; omega)))
  · have he : e + 1 = D.totient * (N+1) := by unfold e; omega
    have hm := (Nat.ModEq.pow_totient hc).pow (N + 1)
    rw [← pow_mul, ← he, one_pow] at hm
    have hd := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos)).mp hm.symm
    rw [← geom hp, Nat.add_sub_cancel] at hd
    exact (Nat.mul_dvd_mul_iff_right (by omega : 0 < p-1)).mp hd


def Upper (W : ℕ → ℝ) (N : ℕ) (C : ℝ) : Prop :=
  ∀ m : ℕ, N < m → W (σ 1 m) - W m ≤ C

variable {N : ℕ} {C : ℝ}

lemma min_case (hW : AdditiveWeight W) (hU : Upper W N C)
    (hp : p.Prime) (hl : ∀ q : ℕ, q.Prime → slope W p ≤ slope W q)
    (hq : q.Prime) : slope W q = slope W p := by
  by_contra hne
  have hlt : slope W p < slope W q := lt_of_le_of_ne (hl q hq) (Ne.symm hne)
  let s := slope W p
  let D := fun n : ℕ => W n - s * Real.log n
  have hD : AdditiveWeight D := by
    intro a b ha hb
    unfold D
    rw [hW _ _ ha hb, log_add ha hb]
    ring
  have hqD : 0 < D q := by
    unfold D
    rw [weight W hq]
    exact sub_pos.mpr (mul_lt_mul_of_pos_right hlt (log_pos hq))
  have hpD : D p = 0 := sub_eq_zero.mpr (weight W hp)
  obtain ⟨a, ha⟩ := exists_nat_gt ((C + |s| * Real.log 2) / D q)
  have hne' : p ≠ q := by rintro rfl; exact hne rfl
  obtain ⟨e, he, hd⟩ := hit hp hq hne' a N
  let n := σ 1 (p ^ e)
  have hpe := pow_pos hp.pos e
  have hn : 0 < n := (pp_bounds hp e).1.trans_lt' hpe
  have haD : (a : ℝ) * D q ≤ D n := by
    obtain ⟨b, hb⟩ := hd
    change n = q ^ a * b at hb
    have hb0 := Nat.pos_of_mul_pos_left (hb ▸ hn : 0 < q ^ a * b)
    rw [hb, hD _ _ (pow_pos hq.pos _) hb0, hD.pow hq.pos]
    have hbD : 0 ≤ D b :=
      sub_nonneg.mpr (hW.lower hb0 (fun r hr _ => hl r hr))
    exact le_add_of_nonneg_right hbD
  have hs : -(|s| * Real.log 2) ≤
      s * (Real.log (n : ℝ) - Real.log (↑(p ^ e : ℕ) : ℝ)) := by
    obtain ⟨hu, hv⟩ := pp_bounds hp e
    have hx : 0 < ((p ^ e : ℕ) : ℝ) := by exact_mod_cast hpe
    have hy : 0 < (n : ℝ) := by exact_mod_cast hn
    have hu' := Real.log_le_log hx (Nat.cast_le.mpr hu)
    have hv' := Real.log_le_log hy (Nat.cast_le.mpr hv)
    rw [log_add (by decide : 0 < 2) hpe, Nat.cast_ofNat] at hv'
    rw [← neg_mul]
    exact (mul_le_mul_of_nonpos_left (sub_le_iff_le_add.mpr hv') (neg_nonpos.mpr
      (abs_nonneg s))).trans (mul_le_mul_of_nonneg_right (neg_abs_le s) (sub_nonneg.mpr hu'))
  have hDp : D (p ^ e) = 0 := by rw [hD.pow hp.pos, hpD, mul_zero]
  have hup : W n - W (p ^ e) ≤ C := hU _ he
  have ht := (div_lt_iff₀ hqD).mp ha
  change (a : ℝ) * D q ≤ W n - s * Real.log n at haD
  change W (p ^ e) - s * Real.log ((p ^ e : ℕ) : ℝ) = 0 at hDp
  linarith


/-- In the absence of a smallest slope there are arbitrary late record lows. -/
lemma record (no_min : ∀ p : ℕ, p.Prime → ∃ q : ℕ, q.Prime ∧ slope W q < slope W p)
    (B : ℕ) : ∃ p : ℕ, B < p ∧ p.Prime ∧
      ∀ r : ℕ, r.Prime → r < p → slope W p < slope W r := by
  classical
  let S := (range (B + 3)).filter Nat.Prime
  have hS : S.Nonempty := ⟨2, mem_filter.mpr
    ⟨mem_range.mpr (by omega), Nat.prime_two⟩⟩
  obtain ⟨r, hr, hmin⟩ := S.exists_min_image (slope W) hS
  have h := no_min r (mem_filter.mp hr).2
  obtain ⟨hp, hlt⟩ := Nat.find_spec h
  refine ⟨Nat.find h, ?_, hp, ?_⟩
  · by_contra! hB
    exact hlt.not_ge (hmin _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩))
  · intro q hq he
    exact hlt.trans_le (le_of_not_gt (fun he' => Nat.find_min h he ⟨hq, he'⟩))

lemma log_step (hp : p.Prime) :
    0 ≤ Real.log ((p+1 : ℕ) : ℝ) - Real.log p ∧
    Real.log ((p+1 : ℕ) : ℝ) - Real.log p ≤ 1 / p := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  constructor
  · exact sub_nonneg.mpr (Real.log_le_log hp' (by simp))
  · rw [Nat.cast_add, Nat.cast_one, ← Real.log_div (by positivity) hp'.ne']
    apply (Real.log_le_sub_one_of_pos (by positivity)).trans
    rw [add_div, div_self hp'.ne']
    linarith

lemma on_record (hW : AdditiveWeight W) (hp : p.Prime) (hp2 : 2 < p)
    (hrec : ∀ r : ℕ, r.Prime → r < p → slope W p < slope W r)
    {s δ : ℝ} (ht : slope W p ≤ s) (hc : W 2 - s * Real.log 2 = δ + δ)
    (hb : |s| / δ < p) (hδ : 0 < δ) : δ ≤ W (σ 1 p) - W p := by
  have hd : 2 ∣ p + 1 := even_iff_two_dvd.mp (Nat.even_add_one.mpr
    (Nat.not_even_iff_odd.mpr (hp.odd_of_ne_two (by omega))))
  obtain ⟨b, hb'⟩ := hd
  have hb0 : 0 < b := by omega
  have hbp : b < p := by omega
  have h₁ : slope W p * Real.log b ≤ W b := hW.lower hb0
    fun r hr hrb => (hrec r hr ((Nat.le_of_dvd hb0 hrb).trans_lt hbp)).le
  have hl := log_add (by decide : 0 < 2) hb0
  rw [← hb', Nat.cast_ofNat] at hl
  have h₂ := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr
    (Real.log_le_log (by exact_mod_cast hb0 : 0 < (b : ℝ)) (Nat.cast_le.mpr hbp.le)))
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have h₃ : s * (Real.log ((p+1 : ℕ) : ℝ) - Real.log p) ≥ -δ := by
    obtain ⟨ha, hq⟩ := log_step hp
    have h₄ : |s| / p < δ := (div_lt_iff₀ hp').mpr (by
      rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hb)
    have h₅ := (mul_le_mul_of_nonpos_left hq (neg_nonpos.mpr (abs_nonneg s))).trans
      (mul_le_mul_of_nonneg_right (neg_abs_le s) ha)
    rw [neg_mul, ← mul_div_assoc, mul_one] at h₅
    linarith
  rw [sigma_prime hp, hb', hW _ _ (by decide) hb0, weight W hp]
  linarith [congrArg (s * ·) hl]


lemma exists_min (hW : AdditiveWeight W) (hU : Upper W N C) :
    ∃ p : ℕ, p.Prime ∧ ∀ q : ℕ, q.Prime → slope W p ≤ slope W q := by
  by_contra! h
  obtain ⟨r, hr, h₂⟩ := h 2 Nat.prime_two
  let s := slope W r
  let δ := (W 2 - s * Real.log 2) / 2
  have hδ : 0 < δ := by
    have t := mul_lt_mul_of_pos_right h₂ (log_pos Nat.prime_two)
    rw [← weight W Nat.prime_two, Nat.cast_ofNat] at t
    exact half_pos (sub_pos.mpr t)
  obtain ⟨A, hA⟩ := exists_nat_gt (|s| / δ)
  have acc (k : ℕ) : ∃ n : ℕ, N < n ∧ k * δ ≤ W (σ 1 n) - W n := by
    have add (n : ℕ) (hn : 0 < n) :
        ∃ m : ℕ, N < m ∧ W (σ 1 n) - W n + δ ≤ W (σ 1 m) - W m := by
      obtain ⟨p, hp, hpr, hrec⟩ := record h (n + N + A + r + 2)
      have hp' : |s| / δ < p := hA.trans (by exact_mod_cast (by omega : A < p))
      have hg := on_record hW hpr (by omega) hrec
        (show slope W p ≤ s from (hrec r hr (by omega)).le)
        (by unfold δ; ring : W 2 - s * Real.log 2 = δ + δ) hp' hδ
      have hc : p.Coprime n :=
        hpr.coprime_iff_not_dvd.mpr (fun hd => (by omega : n < p).not_ge (Nat.le_of_dvd hn hd))
      refine ⟨p*n, lt_of_lt_of_le (by omega : N < p) (Nat.le_mul_of_pos_right _ hn), ?_⟩
      rw [isMultiplicative_sigma.map_mul_of_coprime hc,
        hW _ _ (sigma_pos 1 p hpr.ne_zero) (sigma_pos 1 n hn.ne'), hW _ _ hpr.pos hn]
      linarith
    induction k with
    | zero =>
      obtain ⟨m, hm, hgain⟩ := add 1 (by decide)
      have he : σ 1 1 = 1 := isMultiplicative_sigma.map_one
      rw [he] at hgain
      refine ⟨m, hm, ?_⟩
      rw [Nat.cast_zero, zero_mul]
      linarith
    | succ k ih =>
      obtain ⟨n, hn, hg⟩ := ih
      obtain ⟨m, hm, hgain⟩ := add n (by omega)
      refine ⟨m, hm, ?_⟩
      rw [Nat.cast_succ]
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (C / δ)
  obtain ⟨m, hm, hgain⟩ := acc k
  exact ((div_lt_iff₀ hδ).mp hk).not_ge (hgain.trans (hU m hm))

/-- A one-sided upper bound on increments forces a log multiple. -/
theorem upper_rigidity (hW : AdditiveWeight W) (hU : Upper W N C) :
    ∃ s : ℝ, ∀ n : ℕ, 0 < n → W n = s * Real.log n := by
  obtain ⟨p, hp, hmin⟩ := exists_min hW hU
  refine ⟨slope W p, ?_⟩
  intro n hn
  induction n using Nat.recOnMul with
  | zero => omega
  | one => simp [hW.one]
  | prime q hq =>
    rw [weight W hq, min_case hW hU hp hmin hq]
  | mul a b ha hb =>
    have h₁ := Nat.pos_of_mul_pos_right hn
    have h₂ := Nat.pos_of_mul_pos_left hn
    rw [hW _ _ h₁ h₂, log_add h₁ h₂, mul_add, ha h₁, hb h₂]

/-- The same conclusion under a lower bound. -/
theorem lower_rigidity (hW : AdditiveWeight W)
    (h : ∀ m : ℕ, N < m → C ≤ W (σ 1 m) - W m) :
    ∃ s : ℝ, ∀ n : ℕ, 0 < n → W n = s * Real.log n := by
  have hW' : AdditiveWeight (fun n => -W n) := by
    intro a b ha hb
    simp only [hW _ _ ha hb, neg_add]
  have hU : Upper (fun n => -W n) N (-C) := by
    intro m hm
    linarith [h m hm]
  obtain ⟨s, hs⟩ := upper_rigidity hW' hU
  exact ⟨-s, fun n hn => by rw [neg_mul]; linarith [hs n hn]⟩


lemma factorial_gain (m : ℕ) :
    (harmonic m : ℝ) * m.factorial ≤ (σ 1 m.factorial : ℝ) := by
  have sub : Icc 1 m ⊆ m.factorial.divisors := by
    intro d hd
    obtain ⟨hl, hu⟩ := mem_Icc.mp hd
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial hl hu, (Nat.factorial_pos _).ne'⟩
  rw [harmonic_eq_sum_Icc, Rat.cast_sum, sum_mul, sigma_eq_sum_div, Nat.cast_sum]
  refine (le_of_eq (sum_congr (s₂ := Icc 1 m)
    (g := fun i => (((m.factorial / i) ^ 1 : ℕ) : ℝ)) rfl ?_)).trans
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.cast_nonneg _))
  intro i hi
  obtain ⟨hl, hu⟩ := mem_Icc.mp hi
  have hi0 : (0 : ℝ) < i := by exact_mod_cast (show 0 < i from hl)
  rw [pow_one, Nat.cast_div (Nat.dvd_factorial hl hu) hi0.ne', Rat.cast_inv, Rat.cast_natCast,
    inv_mul_eq_div]

theorem classify (hW : AdditiveWeight W) (hU : Upper W N C) :
    ∃ s : ℝ, s ≤ 0 ∧ ∀ n : ℕ, 0 < n → W n = s * Real.log n := by
  obtain ⟨s, hs⟩ := upper_rigidity hW hU
  refine ⟨s, ?_, hs⟩
  by_contra! hs0
  obtain ⟨A, hA⟩ := exists_nat_gt (Real.exp (Real.exp (C / s)))
  let m := A + N + 1
  have hm : N < m.factorial := (show N < m by unfold m; omega).trans_le (Nat.self_le_factorial m)
  have hn : 0 < (↑m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have h₁ : Real.exp (C / s) < (harmonic m : ℝ) := by
    refine lt_of_lt_of_le ?_ (log_add_one_le_harmonic m)
    apply (Real.lt_log_iff_exp_lt (by positivity)).mpr
    exact hA.trans (by exact_mod_cast (show A < m+1 by unfold m; omega))
  have hnp := sigma_pos 1 _ (Nat.factorial_pos m).ne'
  have hn' : 0 < (↑(σ 1 m.factorial) : ℝ) := by exact_mod_cast hnp
  have h₂ : C / s < Real.log ((σ 1 m.factorial : ℝ) / (m.factorial : ℝ)) := by
    apply (Real.lt_log_iff_exp_lt (div_pos hn' hn)).mpr
    exact (lt_div_iff₀ hn).mpr ((mul_lt_mul_of_pos_right h₁ hn).trans_le (factorial_gain m))
  rw [Real.log_div hn'.ne' hn.ne'] at h₂
  have hb := hU m.factorial hm
  rw [hs _ hnp, hs _ (Nat.factorial_pos _)] at hb
  linarith [(div_lt_iff₀ hs0).mp h₂]

/-- An additive weight cannot give a uniform positive gain even with no size bound. -/
theorem no_positive (hW : AdditiveWeight W) (hC : 0 < C)
    (h : ∀ m : ℕ, N < m → C ≤ W (σ 1 m) - W m) : False := by
  obtain ⟨s, hs⟩ := lower_rigidity hW h
  obtain ⟨A, hA⟩ := exists_nat_gt (|s| / C)
  obtain ⟨p, hB, hp⟩ := Nat.exists_infinite_primes (A+N+1)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h₁ : |s| / p < C := (div_lt_iff₀ hp').mpr (by
    rw [mul_comm]
    exact (div_lt_iff₀ hC).mp (hA.trans (by exact_mod_cast (show A < p by omega))))
  obtain ⟨hu, hv⟩ := log_step hp
  have h₂ := (mul_le_mul_of_nonneg_right (le_abs_self s) hu).trans
    (mul_le_mul_of_nonneg_left hv (abs_nonneg s))
  rw [← mul_div_assoc, mul_one] at h₂
  have h₃ := h p (by omega)
  rw [sigma_prime hp, hs (p+1) (by omega), hs _ hp.pos] at h₃
  linarith

#print axioms hit
#print axioms upper_rigidity
#print axioms lower_rigidity
#print axioms classify
#print axioms no_positive
end SigmaPotential
