import Smallcap
import Mathlib.FieldTheory.Finite.Basic

/-!
First appearances in an orbit of the full divisor sum. If every prime
that occurs has a fixed exponent of at least two, all these primes are
bounded by the starting value. Even without an upper bound on these
exponents, this is impossible since there are only finitely many primes
through that value and each has a fixed exponent.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace FirstPrime

def past (a : ℕ → ℕ) (t : ℕ) : Finset ℕ :=
  (range t).biUnion fun i => (a i).primeFactors

def fresh (a : ℕ → ℕ) (t : ℕ) : Finset ℕ :=
  (a t).primeFactors \ past a t

def mass (a : ℕ → ℕ) (t : ℕ) : ℕ :=
  ∏ p ∈ fresh a t, p ^ (a t).factorization p

def out (a : ℕ → ℕ) (t p : ℕ) : ℕ :=
  σ 1 (p ^ (a t).factorization p)

def fixedPowers (a : ℕ → ℕ) : Prop :=
  ∀ t i p : ℕ, p ∈ (a t).primeFactors → p ∈ (a i).primeFactors →
    (a t).factorization p = (a i).factorization p

variable {a : ℕ → ℕ} {p t : ℕ}

lemma old_iff : p ∈ past a t ↔ ∃ i < t, p ∈ (a i).primeFactors := by
  simp only [past, mem_biUnion, mem_range]

lemma past_succ (a : ℕ → ℕ) (t : ℕ) : past a (t+1) = past a t ∪ fresh a t := by
  ext p
  rw [mem_union, fresh, mem_sdiff, old_iff, old_iff]
  constructor
  · rintro ⟨i,hi,hp⟩
    by_cases hh : ∃ j < t, p ∈ (a j).primeFactors
    · exact Or.inl hh
    have : i = t := by
      by_contra h'
      exact hh ⟨i,by omega,hp⟩
    subst i
    exact Or.inr ⟨hp,hh⟩
  · rintro (⟨i,hi,hp⟩ | ⟨hp,_⟩)
    · exact ⟨i,by omega,hp⟩
    · exact ⟨t,by omega,hp⟩

lemma full_out (ha : ∀ j, a j ≠ 0) (hs : ∀ j, a (j+1) = σ 1 (a j))
    (t : ℕ) : (∏ p ∈ (a t).primeFactors, out a t p) = a (t+1) :=
  (Smallcap.sigma_prod (ha t)).symm.trans (hs t).symm

lemma divides (ha : ∀ j, a j ≠ 0) (hs : ∀ j, a (j+1) = σ 1 (a j))
    (hc : fixedPowers a) (t : ℕ) :
    mass a (t+1) ∣ ∏ p ∈ fresh a t, out a t p := by
  let R := (a t).primeFactors \ fresh a t
  have hm : mass a (t+1) ∣ a (t+1) := by
    have he : (∏ p ∈ (a (t+1)).primeFactors, p ^ (a (t+1)).factorization p) =
        a (t+1) := Nat.prod_factorization_pow_eq_self (ha _)
    exact (prod_dvd_prod_of_subset _ _ _ sdiff_subset).trans (dvd_of_eq he)
  have he : (∏ p ∈ R, out a t p) * (∏ p ∈ fresh a t, out a t p) = a (t+1) :=
    (prod_sdiff (show fresh a t ⊆ (a t).primeFactors from sdiff_subset)).trans
      (full_out ha hs t)
  apply Nat.Coprime.dvd_of_dvd_mul_left _ (hm.trans (dvd_of_eq he.symm))
  apply Nat.coprime_prod_left_iff.mpr
  intro q hq
  obtain ⟨hq,hq'⟩ := mem_sdiff.mp hq
  apply Nat.Coprime.pow_left
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
  have hp'' : p ∈ past a t := by
    by_contra h
    exact hp' (mem_sdiff.mpr ⟨hp,h⟩)
  obtain ⟨i, hi, hip⟩ := old_iff.mp hp''
  have hqpr := Nat.prime_of_mem_primeFactors hq
  apply hqpr.coprime_iff_not_dvd.mpr
  intro hd
  have heq : out a t p = out a i p := by rw [out, out, hc t i p hp hip]
  rw [heq] at hd
  have hd' : q ∣ a (i+1) := hd.trans
    ((dvd_prod_of_mem (out a i) hip).trans (dvd_of_eq (full_out ha hs i)))
  exact hq' (old_iff.mpr ⟨i+1, by omega, Nat.mem_primeFactors.mpr ⟨hqpr, hd', ha _⟩⟩)

lemma mass_step (ha : ∀ j, a j ≠ 0) (hs : ∀ j, a (j+1) = σ 1 (a j))
    (hc : fixedPowers a) (t : ℕ) :
    mass a (t+1) * (∏ p ∈ fresh a t, (p-1)) ≤
      mass a t * ∏ p ∈ fresh a t, p := by
  have hv : 0 < ∏ p ∈ fresh a t, out a t p := by
    apply prod_pos
    intro p hp
    exact sigma_pos _ _ (pow_ne_zero _ (Nat.pos_of_mem_primeFactors (mem_sdiff.mp hp).1).ne')
  apply (Nat.mul_le_mul_right _ (Nat.le_of_dvd hv (divides ha hs hc t))).trans
  rw [← prod_mul_distrib, mass, ← prod_mul_distrib]
  apply prod_le_prod
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
  have he : out a t p * (p-1) + 1 = p ^ ((a t).factorization p + 1) := by
    rw [out, sigma_one_apply_prime_pow hpr]
    simpa only [Nat.sub_add_cancel hpr.one_lt.le] using
      geom_sum_mul_add (p-1) ((a t).factorization p + 1)
  rw [pow_succ] at he
  omega


lemma telescope (M : ℕ) (hM : 0 < M) (U : Finset ℕ) (hU : ∀ p ∈ U, 2 ≤ p ∧ p ≤ M) :
    (∏ p ∈ U, p) ≤ M * ∏ p ∈ U, (p-1) := by
  induction M generalizing U with
  | zero => omega
  | succ M ih =>
    by_cases hz : M = 0
    · have he : U = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by
        have := hU p hp
        omega
      simp [he, hz]
    have hm : M > 0 := by omega
    by_cases hn : M+1 ∈ U
    · have he := ih hm (U.erase (M+1)) (by
        intro p hp
        obtain ⟨hh,hp⟩ := mem_erase.mp hp
        have := hU p hp
        omega)
      rw [← prod_erase_mul _ _ hn, ← prod_erase_mul _ (fun x => x-1) hn]
      rw [Nat.succ_sub_one, mul_comm _ (M+1), mul_comm _ M]
      exact Nat.mul_le_mul_left _ he
    · have he := ih hm U (by
        intro p hp
        have : p ≠ M+1 := fun h => hn (h ▸ hp)
        have := hU p hp
        omega)
      exact he.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

lemma mass_bound (ha : ∀ j, a j ≠ 0) (hs : ∀ j, a (j+1) = σ 1 (a j))
    (hc : fixedPowers a) (t : ℕ) :
    mass a t * (∏ p ∈ past a t, (p-1)) ≤ a 0 * ∏ p ∈ past a t, p := by
  induction t with
  | zero =>
    have hp : past a 0 = ∅ := by simp [past]
    simp only [mass, fresh, hp, sdiff_empty, prod_empty, mul_one]
    exact le_of_eq (Nat.prod_factorization_pow_eq_self (ha _))
  | succ t ih =>
    have hd : Disjoint (past a t) (fresh a t) :=
      disjoint_left.mpr fun _ hp hf => (mem_sdiff.mp hf).2 hp
    rw [past_succ, prod_union hd, prod_union hd]
    calc
      _ = (mass a (t+1) * ∏ p ∈ fresh a t, (p-1)) * ∏ p ∈ past a t, (p-1) := by ac_rfl
      _ ≤ (mass a t * ∏ p ∈ fresh a t, p) * ∏ p ∈ past a t, (p-1) :=
        Nat.mul_le_mul_right _ (mass_step ha hs hc t)
      _ = (mass a t * ∏ p ∈ past a t, (p-1)) * ∏ p ∈ fresh a t, p := by ac_rfl
      _ ≤ (a 0 * ∏ p ∈ past a t, p) * ∏ p ∈ fresh a t, p :=
        Nat.mul_le_mul_right _ ih
      _ = _ := mul_assoc _ _ _

lemma old_primes_le (ha : ∀ j, a j ≠ 0) (hs : ∀ j, a (j+1) = σ 1 (a j))
    (hc : fixedPowers a) (he : ∀ j p, p ∈ (a j).primeFactors → 2 ≤ (a j).factorization p)
    (t : ℕ) : ∀ p ∈ past a t, 2 ≤ p ∧ p ≤ a 0 := by
  induction t with
  | zero => simp [past]
  | succ t ih =>
    have hmass : mass a t ≤ a 0 * a 0 := by
      have hd : 0 < ∏ p ∈ past a t, (p-1) :=
        prod_pos fun p hp => by have := ih p hp; omega
      apply (Nat.mul_le_mul_right_iff hd).mp
      rw [Nat.mul_assoc (a 0) (a 0)]
      exact (mass_bound ha hs hc t).trans
        (Nat.mul_le_mul_left _ (telescope _ (Nat.pos_of_ne_zero (ha 0)) _ ih))
    intro p hp
    rw [past_succ] at hp
    rcases mem_union.mp hp with hp | hp
    · exact ih p hp
    have hpr := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
    have hmasspos : 0 < mass a t :=
      prod_pos fun q hq => pow_pos (Nat.pos_of_mem_primeFactors (mem_sdiff.mp hq).1) _
    have hl : p^2 ≤ mass a t := Nat.le_of_dvd hmasspos
      ((pow_dvd_pow p (he t p (mem_sdiff.mp hp).1)).trans (dvd_prod_of_mem _ hp))
    refine ⟨hpr.two_le, ?_⟩
    by_contra! hh
    have hlt := Nat.mul_lt_mul_of_lt_of_lt hh hh
    rw [sq] at hl
    omega


lemma increasing (h0 : 2 ≤ a 0) (hs : ∀ j, a (j+1) = σ 1 (a j))
    (t : ℕ) : 2 + t ≤ a t := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    have he : 1 < a t := by omega
    have hle : 1 ≤ ∑ x ∈ (a t).properDivisors, x :=
      single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
        (Nat.one_mem_properDivisors_iff_one_lt.mpr he)
    rw [hs, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega

/-- An infinite full divisor-sum orbit cannot use a fixed exponent ≥ 2 for each prime. -/
theorem impossible (h0 : 2 ≤ a 0) (hs : ∀ j, a (j+1) = σ 1 (a j))
    (hc : fixedPowers a) (he : ∀ j p, p ∈ (a j).primeFactors → 2 ≤ (a j).factorization p) :
    False := by
  classical
  have ha : ∀ j, a j ≠ 0 := fun j => by have := increasing h0 hs j; omega
  let e (p : ℕ) := if h : ∃ t, p ∈ (a t).primeFactors then
    (a h.choose).factorization p else 0
  have heq {t p : ℕ} (hp : p ∈ (a t).primeFactors) : (a t).factorization p = e p := by
    have hm : ∃ i, p ∈ (a i).primeFactors := ⟨t,hp⟩
    rw [show e p = _ from dite_eq_left hm]
    exact hc t hm.choose p hp hm.choose_spec
  let M := ∏ p ∈ Icc 2 (a 0), p ^ e p
  have hM : 0 < M := prod_pos fun p hp => pow_pos (by have := mem_Icc.mp hp; omega) _
  have hsub : (a M).primeFactors ⊆ Icc 2 (a 0) := fun p hp => mem_Icc.mpr
    (old_primes_le ha hs hc he (M+1) p (old_iff.mpr ⟨M,Nat.lt_succ_self _, hp⟩))
  have hd : a M ∣ M := by
    calc
      a M = ∏ p ∈ (a M).primeFactors, p ^ (a M).factorization p :=
        (Nat.prod_factorization_pow_eq_self (ha _)).symm
      _ = ∏ p ∈ (a M).primeFactors, p ^ e p :=
        prod_congr rfl fun _ hp => congrArg (_ ^ ·) (heq hp)
      _ ∣ M := prod_dvd_prod_of_subset _ _ _ hsub
  have := Nat.le_of_dvd hM hd
  have := increasing h0 hs M
  omega

lemma geometric_mod {p q : ℕ} (hp : p.Prime) (hq : p ≡ 1 [MOD q]) (e : ℕ) :
    σ 1 (p^e) ≡ e+1 [MOD q] := by
  rw [← Smallcap.geo_eq _ hp]
  induction e with
  | zero => exact Nat.ModEq.refl 1
  | succ e ih =>
    rw [Smallcap.geo]
    simpa only [one_pow] using ih.add (hq.pow (e+1))

lemma order_restriction {p q e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hl : (e+1).Prime) (hne : q ≠ e+1) (hd : q ∣ σ 1 (p^e)) :
    q ≡ 1 [MOD e+1] := by
  have : Fact (q.Prime) := ⟨hq⟩
  have : Fact ((e+1).Prime) := ⟨hl⟩
  have hn : (p : ZMod q) ≠ 1 := by
    intro h
    have hmod : p ≡ 1 [MOD q] :=
      (ZMod.natCast_eq_natCast_iff p 1 q).mp (by simpa using h)
    exact hne ((Nat.prime_dvd_prime_iff_eq hq hl).mp
      (((geometric_mod hp hmod e).dvd_iff (dvd_refl q)).mp hd))
  have he : σ 1 (p^e) * (p-1) + 1 = p ^ (e + 1) := by
    rw [sigma_one_apply_prime_pow hp]
    simpa only [Nat.sub_add_cancel hp.one_lt.le] using geom_sum_mul_add (p-1) (e + 1)
  have hz : (↑(σ 1 (p^e)) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hpow : (p : ZMod q)^(e+1) = 1 := by
    rw [← Nat.cast_pow, ← he, Nat.cast_add, Nat.cast_mul, hz, zero_mul, zero_add, Nat.cast_one]
  have hne' : (p : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow (Nat.succ_ne_zero _)] at hpow
    exact zero_ne_one hpow
  apply Nat.ModEq.symm
  apply (Nat.modEq_iff_dvd' hq.one_lt.le).mpr
  rw [← orderOf_eq_prime hpow hn]
  exact ZMod.orderOf_dvd_card_sub_one hne'


def avoids (a : ℕ → ℕ) : Prop :=
  ∀ j p : ℕ, p = 2 ∨ p = 3 ∨ p = 5 → ¬ p ∣ a j

def cap (a : ℕ → ℕ) : Prop :=
  ∀ j p : ℕ, (a j).factorization p ≤ 5

lemma no_residue (ha : ∀ j, a j ≠ 0) (hs : ∀ j, a (j+1) = σ 1 (a j))
    (hv : avoids a) {t p l : ℕ} (hp : p ∈ (a t).primeFactors)
    (hl : l = 2 ∨ l = 3 ∨ l = 5) (hr : p ≡ 1 [MOD l]) :
    ¬ l ∣ (a t).factorization p + 1 := by
  intro hd
  have hcong := geometric_mod (Nat.prime_of_mem_primeFactors hp) hr ((a t).factorization p)
  have hdiv : l ∣ out a t p := (hcong.dvd_iff (dvd_refl l)).mpr hd
  exact hv (t+1) l hl (hdiv.trans
    ((dvd_prod_of_mem (out a t) hp).trans (dvd_of_eq (full_out ha hs t))))

lemma choices (ha : ∀ j, a j ≠ 0) (hs : ∀ j, a (j+1) = σ 1 (a j))
    (hv : avoids a) (hc : cap a) {t p : ℕ} (hp : p ∈ (a t).primeFactors) :
    (a t).factorization p = 2 ∨ (a t).factorization p = 4 := by
  have hp' : ¬ 2 ∣ p :=
    fun h => hv t 2 (Or.inl rfl) (h.trans (Nat.dvd_of_mem_primeFactors hp))
  have hr : p ≡ 1 [MOD 2] := by
    change p % 2 = 1 % 2
    omega
  have := no_residue ha hs hv hp (Or.inl rfl) hr
  have := hc t p
  have := (Smallcap.pos_iff _ _).mpr hp
  omega

lemma source_residue (ha : ∀ j, a j ≠ 0) (hs : ∀ j, a (j+1) = σ 1 (a j))
    (hv : avoids a) (hc : cap a) {t q : ℕ} (hq : q ∈ (a (t+1)).primeFactors) :
    q ≡ 1 [MOD 3] ∨ q ≡ 1 [MOD 5] := by
  have hpr := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  rw [← full_out ha hs t] at hd
  obtain ⟨p,hp,h⟩ := (hpr.prime.dvd_finsetProd_iff (out a t)).mp hd
  have hne {l : ℕ} (hl : l = 2 ∨ l = 3 ∨ l = 5) : q ≠ l := by
    rintro rfl
    exact hv _ _ hl (Nat.dvd_of_mem_primeFactors hq)
  have hp' := Nat.prime_of_mem_primeFactors hp
  unfold out at h
  rcases choices ha hs hv hc hp with h2 | h4
  · rw [h2] at h
    exact Or.inl (order_restriction hp' hpr (by decide) (hne (Or.inr (Or.inl rfl))) h)
  · rw [h4] at h
    exact Or.inr (order_restriction hp' hpr (by decide) (hne (Or.inr (Or.inr rfl))) h)

theorem no_avoiding_orbit (h0 : 2 ≤ a 0) (hs : ∀ j, a (j+1) = σ 1 (a j))
    (hv : avoids a) (hc : cap a) : False := by
  have ha : ∀ j, a j ≠ 0 := fun j => by have := increasing h0 hs j; omega
  apply impossible (a := fun t => a (t+1))
    (by have := increasing h0 hs 1; dsimp; omega) (fun t => hs (t+1))
  · intro t i p hp hp'
    change (a (t+1)).factorization p = (a (i+1)).factorization p
    have := choices ha hs hv hc hp
    have := choices ha hs hv hc hp'
    rcases source_residue ha hs hv hc hp with h3 | h5
    · have := no_residue ha hs hv hp (Or.inr (Or.inl rfl)) h3
      have := no_residue ha hs hv hp' (Or.inr (Or.inl rfl)) h3
      omega
    · have := no_residue ha hs hv hp (Or.inr (Or.inr rfl)) h5
      have := no_residue ha hs hv hp' (Or.inr (Or.inr rfl)) h5
      omega
  · intro t p hp
    have := choices ha hs hv hc hp
    omega

end FirstPrime
