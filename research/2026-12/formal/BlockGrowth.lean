import Erdos410.Window

/-!
Checks the conversion from a bounded window containing a small prime
to a uniform superpolynomial lower bound. The window hypothesis is a
written theorem in rough.md. The proof here does not assume the repo's
NoSlowWindow hypothesis or any power of fixed degree.
-/

open Erdos410 Filter

namespace SigmaBlocks

/-- A weaker form of the local theorem in rough.md, with integer cutoffs. -/
def WindowInput : Prop :=
  ∀ d : ℕ, 0 < d → ∃ L Y₀ : ℕ, 0 < L ∧
    ∀ Y : ℕ, Y₀ ≤ Y → ∀ n : ℕ, 2 ≤ n → ∀ i : ℕ, orbit n (i + L) ≤ Y^d →
    ∃ j < L, ∃ p : ℕ, p.Prime ∧ p ∣ orbit n (i+j) ∧ p ≤ Y

lemma gain {n i L Y : ℕ} (hn : 2 ≤ n)
    (hit : ∃ j < L, ∃ p : ℕ, p.Prime ∧ p ∣ orbit n (i+j) ∧ p ≤ Y) :
    (orbit n i : ℝ) * (1 + 1 / Y) ≤ orbit n (i+L) := by
  obtain ⟨j,hj,p,hp,hd,hy⟩ := hit
  have mono := orbit_mono (n := n) (by omega)
  have hm := orbit_pos (n := n) (by omega) (i+j)
  have hlo : (orbit n i : ℝ) ≤ orbit n (i+j) := by exact_mod_cast mono (by omega)
  have hhi : (orbit n (i+j+1) : ℝ) ≤ orbit n (i+L) := by
    exact_mod_cast mono (by omega)
  have hs := sigma_ge_of_dvd (m := orbit n (i+j)) (by omega) hp.two_le hd
  rw [← orbit_succ] at hs
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hdiv : (↑(orbit n (i+j) / p) : ℝ) = (orbit n (i+j) : ℝ) / p :=
    Nat.cast_div hd (by positivity)
  have hs' : (orbit n (i+j) : ℝ) + orbit n (i+j) / (p : ℝ) ≤ orbit n (i+j+1) := by
    rw [← hdiv]
    exact_mod_cast hs
  have hi : 1 / (Y : ℝ) ≤ 1 / (p : ℝ) :=
    one_div_le_one_div_of_le hp' (by exact_mod_cast hy)
  calc
    _ ≤ (orbit n (i+j) : ℝ) * (1 + 1 / (p : ℝ)) := by gcongr
    _ = (orbit n (i+j) : ℝ) + orbit n (i+j) / (p : ℝ) := by ring
    _ ≤ _ := hs'.trans hhi

lemma exponential_eventually (d : ℕ) :
    ∃ K : ℕ, ∀ Y ≥ K, (Y : ℕ)^d < 2^Y := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt d (show (1:ℝ)<2 by norm_num)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (h.eventually_lt_const (by norm_num : (0 : ℝ)<1))
  refine ⟨K,fun Y hy => ?_⟩
  have ht : (Y : ℝ)^d / 2^Y < 1 := hK Y hy
  rw [div_lt_iff₀ (by positivity), one_mul] at ht
  exact_mod_cast ht

theorem uniform_power (w : WindowInput) (B : ℕ) (hB : 0 < B) :
    ∃ K : ℕ, ∀ n : ℕ, 2 ≤ n → ∀ k : ℕ, K ≤ k → k^B < orbit n k := by
  obtain ⟨L,Y₀,hL,hw⟩ := w (3*B) (by omega)
  obtain ⟨A,hA⟩ := exponential_eventually (3*B)
  let T := A + Y₀ + 4*L
  refine ⟨T^2 * L, ?_⟩
  intro n hn k hk
  let Y := Nat.sqrt (k / L)
  have hT : T ≤ Y := Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le hL).mpr hk)
  have hY : 0 < Y := by unfold T at hT; omega
  have hY₀ : Y₀ ≤ Y := by unfold T at hT; omega
  have hYA : A ≤ Y := by unfold T at hT; omega
  have hyL : 4*L ≤ Y := by unfold T at hT; omega
  have hfit : Y^2 * L ≤ k := (Nat.le_div_iff_mul_le hL).mp (Nat.sqrt_le' _)
  have hupper : k < Y^3 := calc
    k < (Y+1)^2 * L := (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_sqrt' _)
    _ ≤ (2*Y)^2 * L := by gcongr; omega
    _ = Y^2 * (4*L) := by ring
    _ ≤ Y^2 * Y := Nat.mul_le_mul_left _ hyL
    _ = Y^3 := by ring
  by_contra! hsmall
  have hybound : orbit n k ≤ Y^(3*B) := by
    rw [pow_mul]
    exact hsmall.trans (Nat.pow_le_pow_left hupper.le B)
  have mono := orbit_mono (n := n) (by omega)
  have blocks : ∀ j : ℕ, j ≤ Y^2 →
      (1 + 1 / (Y : ℝ))^j ≤ (orbit n (j*L) : ℝ) := by
    intro j
    induction j with
    | zero =>
        intro _
        simp only [pow_zero, zero_mul]
        exact_mod_cast orbit_pos (n := n) (by omega) 0
    | succ j ih =>
        intro hj
        have hf : j*L + L ≤ k := by
          rw [← Nat.succ_mul]
          exact (Nat.mul_le_mul_right _ hj).trans hfit
        have hh := hw Y hY₀ n hn (j*L) ((mono hf).trans hybound)
        rw [Nat.succ_mul, pow_succ]
        exact (mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)).trans (gain hn hh)
  have hy' : (0 : ℝ) < Y := by exact_mod_cast hY
  have bern : (2 : ℝ) ≤ (1+1/(Y : ℝ))^Y := by
    have h := one_add_mul_le_pow (a := 1 / (Y : ℝ)) (by linarith [one_div_pos.mpr hy']) Y
    rw [mul_one_div, div_self hy'.ne'] at h
    norm_num at h
    simpa only [one_div] using h
  have hbig : (2 : ℝ)^Y ≤ orbit n k := calc
    _ ≤ ((1 + 1 / (Y : ℝ))^Y)^Y := by gcongr
    _ = (1 + 1 / (Y : ℝ))^(Y^2) := by rw [← pow_mul, sq]
    _ ≤ _ := (blocks _ le_rfl).trans (by exact_mod_cast mono hfit)
  exact (Nat.not_lt_of_ge ((show 2^Y ≤ orbit n k by exact_mod_cast hbig).trans hybound))
    (hA Y hYA)

theorem uniform_real_power (w : WindowInput) (B : ℝ) (hB : 0 < B) :
    ∃ K : ℕ, ∀ n : ℕ, 2 ≤ n → ∀ k : ℕ, K ≤ k → (k : ℝ)^B < orbit n k := by
  obtain ⟨d, hd⟩ := exists_nat_gt B
  have hd' : 0 < d := by exact_mod_cast hB.trans hd
  obtain ⟨K, hK⟩ := uniform_power w d hd'
  refine ⟨K+1, ?_⟩
  intro n hn k hk
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  refine (Real.rpow_le_rpow_of_exponent_le hk' hd.le).trans_lt ?_
  rw [Real.rpow_natCast]
  exact_mod_cast hK n hn k (by omega)

#print axioms uniform_power
#print axioms uniform_real_power
end SigmaBlocks
