import Erdos410.Window

/-! Exact averages and a record formulation of the negation of #410. -/

open Erdos410 Finset Real

namespace SigmaRecords

noncomputable def size (n t : ℕ) : ℝ := log (orbit n t)

noncomputable def gain (n t : ℕ) : ℝ :=
  log ((ArithmeticFunction.sigma 1 (orbit n t) : ℝ) / orbit n t)

def Rapid (n : ℕ) : Prop :=
  ∀ B : ℝ, 1 < B → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → B^k < (orbit n k : ℝ)

def Slow (n : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, ∃ k : ℕ, K < k ∧
      ∀ j < k, ∑ t ∈ Ico j k, gain n t < C * (k - (j : ℝ))

variable {n : ℕ}

lemma pos_real (hn : 2 ≤ n) (k : ℕ) : (0 : ℝ) < orbit n k := by
  have h := orbit_pos (n := n) (by omega) k
  exact_mod_cast (show 0 < orbit n k by omega)

lemma gain_eq (hn : 2 ≤ n) (t : ℕ) : gain n t = size n (t+1) - size n t := by
  unfold gain size
  rw [← orbit_succ, log_div (pos_real hn _).ne' (pos_real hn _).ne']

lemma total (hn : 2 ≤ n) {j k : ℕ} (h : j ≤ k) :
    ∑ t ∈ Ico j k, gain n t = size n k - size n j := by
  simp_rw [gain_eq hn]
  exact sum_Ico_sub _ h

lemma average (hn : 2 ≤ n) (k : ℕ) :
    size n k / k = log n / k + (1 / (k : ℝ)) * ∑ t ∈ range k, gain n t := by
  simp_rw [gain_eq hn]
  rw [sum_range_sub, show size n 0 = log n by simp [size,orbit]]
  ring

lemma rapid_iff_log (hn : 2 ≤ n) : Rapid n ↔
    ∀ b : ℝ, 0 < b → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → b * k < size n k := by
  constructor
  · intro h b hb
    obtain ⟨K,hK⟩ := h (exp b) (one_lt_exp_iff.mpr hb)
    refine ⟨K, fun k hk => ?_⟩
    have ht := log_lt_log (by positivity) (hK k hk)
    rw [log_pow, log_exp, mul_comm] at ht
    exact ht
  · intro h B hB
    obtain ⟨K,hK⟩ := h (log B) (log_pos hB)
    have hpos : 0 < B := by linarith
    refine ⟨K, fun k hk => ?_⟩
    apply (log_lt_log_iff (by positivity) (pos_real hn k)).mp
    rw [log_pow, mul_comm]
    exact hK k hk

theorem failure_iff_slow (hn : 2 ≤ n) : ¬Rapid n ↔ Slow n := by
  classical
  rw [rapid_iff_log hn]
  constructor
  · intro h
    push Not at h
    obtain ⟨b,hb,h⟩ := h
    let C := b+1
    have hC : 0 < C := by unfold C; linarith
    refine ⟨C,hC,?_⟩
    intro K
    obtain ⟨A,hA⟩ := exists_nat_gt (C*K)
    obtain ⟨m,ham,hm⟩ := h A
    let f := fun t : ℕ => size n t - C*t
    have hf : f m < -(C*K) := by
      have hl : (A:ℝ) ≤ m := by exact_mod_cast ham
      dsimp [f, C] at *
      linarith
    have ht : ∃ t : ℕ, f t < -(C*K) := ⟨m,hf⟩
    let k := Nat.find ht
    have hk : f k < -(C*K) := Nat.find_spec ht
    have hl : K < k := by
      by_contra! hle
      have hle' : (k:ℝ) ≤ K := by exact_mod_cast hle
      have h0 : 0 ≤ size n k := log_nonneg (by
        exact_mod_cast orbit_pos (n := n) (by omega) k)
      have hi := mul_le_mul_of_nonneg_left hle' hC.le
      unfold f at hk
      linarith
    refine ⟨k,hl,?_⟩
    intro j hj
    have hj' : -(C*K) ≤ f j := not_lt.mp (Nat.find_min ht hj)
    rw [total hn hj.le]
    unfold f at hk hj'
    linarith
  · rintro ⟨C,hC,h⟩ hrapid
    obtain ⟨K,hK⟩ := hrapid (C+1) (by linarith)
    obtain ⟨A,hA⟩ := exists_nat_gt (size n 0)
    obtain ⟨k,hk,h⟩ := h (K+A)
    have hs := h 0 (by omega)
    rw [total hn (Nat.zero_le _), Nat.cast_zero, sub_zero] at hs
    have hg := hK k (by omega)
    have hl : (A:ℝ) ≤ k := by exact_mod_cast (show A ≤ k by omega)
    linarith

/-- A block criterion. All gaps are included in the charge per block. -/
def Blocks (n : ℕ) : Prop :=
  ∀ b : ℝ, 0 < b → ∃ (t : ℕ → ℕ) (c δ : ℝ), StrictMono t ∧ 0 < δ ∧
     (∀ i, b * t (i+1) + δ * t i ≤ c * t i) ∧
     (∀ i, c * (t (i+1) - (t i : ℝ)) ≤ ∑ j ∈ Ico (t i) (t (i+1)), gain n j)

theorem rapid_of_blocks (hn : 2 ≤ n) (h : Blocks n) : Rapid n := by
  rw [rapid_iff_log hn]
  intro b hb
  obtain ⟨t,c,δ,ht,hδ,hg,hs⟩ := h b hb
  have partialSum (i : ℕ) : c * t i - c * t 0 + size n (t 0) ≤ size n (t i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hstep := hs i
      rw [total hn (ht.monotone (Nat.le_succ i))] at hstep
      linarith
  obtain ⟨I,hI⟩ := exists_nat_gt ((c * t 0 - size n (t 0)) / δ)
  refine ⟨t I, ?_⟩
  intro k hk
  have ht' : ∃ j, k < t j :=
    ⟨k+1, (Nat.lt_succ_self k).trans_le (ht.id_le (k+1))⟩
  let m := Nat.find ht'
  have hm : k < t m := Nat.find_spec ht'
  have hIm : I < m := ht.lt_iff_lt.mp (hk.trans_lt hm)
  let i := m-1
  have hi : t i ≤ k := not_lt.mp (Nat.find_min ht' (show i < m by unfold i; omega))
  have hii : (I : ℝ) ≤ t i := by
    exact_mod_cast (show I ≤ i by unfold i; omega).trans (ht.id_le i)
  have hk' : (k : ℝ) < t (i+1) := by
    rw [show i+1 = m by unfold i; omega]
    exact_mod_cast hm
  have ha : size n (t i) ≤ size n k :=
    log_le_log (pos_real hn _) (by exact_mod_cast orbit_mono (n := n) (by omega) hi)
  have hδi := (div_lt_iff₀ hδ).mp (hI.trans_le hii)
  have hbb := mul_lt_mul_of_pos_left hk' hb
  linarith [partialSum i, hg i]

#print axioms average
#print axioms failure_iff_slow
#print axioms rapid_of_blocks
end SigmaRecords
