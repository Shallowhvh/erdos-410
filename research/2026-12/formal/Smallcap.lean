import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators

/-!
The finite potential argument in smallcap.md. All terms of the orbit
are treated as positive natural numbers. There are no restrictions on
the untracked prime powers.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace Smallcap

structure Row where
  p : ℕ
  a : ℕ
  sources : List (ℕ × ℕ)
  deriving DecidableEq

def Row.extra (q : Row) : ℕ := (q.sources.map Prod.snd).sum

def Row.weight (q : Row) (e : ℕ) : ℕ :=
  if e = 0 then 0 else q.a * e + q.extra

def Row.fee (q : Row) (x : ℕ) : ℕ :=
  (q.sources.map fun z => if z.1 = x then z.2 else 0).sum

def Row.receive (q : Row) (x c : ℕ) : ℕ :=
  if c = 0 then 0 else q.a * c + q.fee x

def value (P : Finset Row) (m : ℕ) : ℕ :=
  ∑ p ∈ P, p.weight (m.factorization p.p)

def limitValue (P : Finset Row) : ℕ :=
  ∑ p ∈ P, p.weight 5

def Capped (P : Finset Row) (m : ℕ) : Prop :=
  ∀ q ∈ P, m.factorization q.p ≤ 5

def Active (P : Finset Row) (m : ℕ) : Prop :=
  ∃ q ∈ P, 0 < m.factorization q.p

def val (m : ℕ) (p q : Row) : ℕ :=
  (σ 1 (p.p ^ m.factorization p.p)).factorization q.p

def Good (P : Finset Row) : Prop :=
  ∀ p ∈ P, ∀ e : ℕ, 1 ≤ e → e ≤ 5 →
    (∀ q ∈ P, (σ 1 (p.p ^ e)).factorization q.p ≤ 5) →
    p.weight e + 2 ≤ ∑ q ∈ P, q.receive p.p ((σ 1 (p.p ^ e)).factorization q.p)

variable {m : ℕ} {P : Finset Row}

lemma pos_iff (p n : ℕ) : 0 < n.factorization p ↔ p ∈ n.primeFactors := by
  rw [Nat.pos_iff_ne_zero, ne_eq, Nat.factorization_eq_zero_iff, Nat.mem_primeFactors]
  simp only [not_or, not_not]

lemma sigma_prod (hm : m ≠ 0) :
    σ 1 m = ∏ p ∈ m.primeFactors, σ 1 (p ^ m.factorization p) :=
  IsMultiplicative.multiplicative_factorization _ isMultiplicative_sigma hm

lemma sigma_val (hm : m ≠ 0) (q : ℕ) :
    (σ 1 m).factorization q =
      ∑ p ∈ m.primeFactors, (σ 1 (p ^ m.factorization p)).factorization q := by
  rw [sigma_prod hm]
  apply Nat.factorization_prod_apply
  exact fun p hp => (sigma_pos _ _ (pow_ne_zero _ (Nat.pos_of_mem_primeFactors hp).ne')).ne'

def used (P : Finset Row) (m : ℕ) := P.filter fun p => 0 < m.factorization p.p

lemma sum_val (hm : m ≠ 0) (hi : Set.InjOn Row.p (↑P)) (q : Row) :
    ∑ p ∈ used P m, val m p q ≤ (σ 1 m).factorization q.p := by
  rw [sigma_val hm]
  have hs : (used P m).image Row.p ⊆ m.primeFactors := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact (pos_iff _ _).mp (mem_filter.mp hp).2
  apply le_trans _ (sum_le_sum_of_subset (f := fun r => (σ 1 (r ^ m.factorization r)).factorization q.p) hs)
  rw [sum_image (hi.mono (show (↑(used P m) : Set Row) ⊆ ↑P from
    fun _ h => (mem_filter.mp h).1))]
  exact le_rfl

lemma fees {U : Finset Row} (hi : Set.InjOn Row.p (↑U)) (q : Row) :
    ∑ p ∈ U, q.fee p.p ≤ q.extra := by
  unfold Row.fee Row.extra
  induction q.sources with
  | nil => simp
  | cons z zs ih =>
    simp only [List.map_cons, List.sum_cons, sum_add_distrib]
    apply Nat.add_le_add _ ih
    have he : ∑ p ∈ U, (if z.1 = p.p then z.2 else 0) =
        ∑ x ∈ U.image Row.p, (if z.1 = x then z.2 else 0) :=
      (sum_image (f := fun x => if z.1 = x then z.2 else 0) hi).symm
    rw [he, sum_ite_eq]
    split <;> omega

lemma received (hm : m ≠ 0) (hi : Set.InjOn Row.p (↑P)) (q : Row) :
    ∑ p ∈ used P m, q.receive p.p (val m p q) ≤
      q.weight ((σ 1 m).factorization q.p) := by
  have hs := sum_val hm hi q
  unfold Row.weight
  split
  next hz =>
    have he : ∀ p ∈ used P m, val m p q = 0 := by
      intro p hp
      have := (single_le_sum (f := fun r => val m r q) (fun _ _ => Nat.zero_le _) hp).trans hs
      omega
    exact le_of_eq (sum_eq_zero fun p hp => by simp [Row.receive, he p hp])
  next =>
    refine le_trans (b := ∑ p ∈ used P m, (q.a * val m p q + q.fee p.p))
      (sum_le_sum fun p _ => ?_) ?_
    · unfold Row.receive
      split <;> omega
    rw [sum_add_distrib, ← mul_sum]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hs)
      (fees (hi.mono fun _ h => (mem_filter.mp h).1) q)

lemma step (hg : Good P) (hi : Set.InjOn Row.p (↑P)) (hm : m ≠ 0)
    (ha : Active P m) (h : Capped P m) (hn : Capped P (σ 1 m)) :
    value P m + 2 ≤ value P (σ 1 m) := by
  have hl (p : Row) (hp : p ∈ used P m) :
      p.weight (m.factorization p.p) + 2 ≤ ∑ q ∈ P, q.receive p.p (val m p q) := by
    obtain ⟨hP, he⟩ := mem_filter.mp hp
    apply hg p hP _ he (h p hP)
    intro q hq
    exact (single_le_sum (f := fun r => val m r q) (fun _ _ => Nat.zero_le _) hp).trans
      ((sum_val hm hi q).trans (hn q hq))
  have hne : (used P m).Nonempty := by
    obtain ⟨p, hp,he⟩ := ha
    exact ⟨p, mem_filter.mpr ⟨hp, he⟩⟩
  have hv : value P m = ∑ p ∈ used P m, p.weight (m.factorization p.p) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro p hp he
    have hzero : m.factorization p.p = 0 := by
      by_contra hne'
      exact he (mem_filter.mpr ⟨hp, Nat.pos_of_ne_zero hne'⟩)
    simp [Row.weight, hzero]
  have hl' := sum_le_sum hl
  rw [sum_add_distrib, ← hv, sum_const, smul_eq_mul, sum_comm] at hl'
  have hh := hl'.trans (sum_le_sum (s := P) fun q _ => received hm hi q)
  have hh' := card_pos.mpr hne
  change value P m + (used P m).card * 2 ≤ value P (σ 1 m) at hh
  omega


lemma active_of_pos (hp : 0 < value P m) : Active P m := by
  by_contra h
  have : value P m = 0 := by
    apply sum_eq_zero
    intro p hP
    have hz : m.factorization p.p = 0 :=
      Nat.eq_zero_of_not_pos fun hc => h ⟨p, hP, hc⟩
    simp [Row.weight, hz]
  omega

lemma bounded (hc : Capped P m) : value P m ≤ limitValue P := by
  apply sum_le_sum
  intro p hp
  have := hc p hp
  simp only [Row.weight, OfNat.ofNat_ne_zero, ite_false]
  split
  · exact Nat.zero_le _
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ this) _

/-- A local bound independent of all primes outside P. -/
theorem deadline (hg : Good P) (hi : Set.InjOn Row.p (↑P))
    {a : ℕ → ℕ} (ha : ∀ j, a j ≠ 0) (hs : ∀ j, a (j+1) = σ 1 (a j))
    {j : ℕ} (ht : Active P (a j)) {N : ℕ} (hN : limitValue P < 2*N) :
    ∃ i ≤ N, ∃ p ∈ P, 6 ≤ (a (j+i)).factorization p.p := by
  by_contra he
  have hc (i : ℕ) (h : i ≤ N) : Capped P (a (j+i)) := by
    intro q hq
    have hlt : ¬ 6 ≤ (a (j+i)).factorization q.p := fun h' => he ⟨i, h, q, hq, h'⟩
    omega
  have hh (i : ℕ) (h : i ≤ N) : 2*i ≤ value P (a (j+i)) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h' : i ≤ N := by omega
      specialize ih h'
      have e : a (j+(i+1)) = σ 1 (a (j+i)) := hs (j+i)
      have act : Active P (a (j+i)) := by
        by_cases hz : i = 0
        · rw [hz, Nat.add_zero]
          exact ht
        exact active_of_pos (by omega)
      have hnext := hc (i+1) h
      rw [e] at hnext ⊢
      have hf := step hg hi (ha _) act (hc i h') hnext
      omega
  have hle := (hh N le_rfl).trans (bounded (hc N le_rfl))
  exact hN.not_ge hle

/-! A small executable check with no large-natural-number factorization. -/

def geo (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => geo p e + p^(e+1)

lemma geo_eq (p : ℕ) (hp : p.Prime) (e : ℕ) : geo p e = σ 1 (p^e) := by
  rw [sigma_one_apply_prime_pow hp]
  induction e with
  | zero => simp [geo]
  | succ e ih => rw [geo, sum_range_succ, ih]

def credit (p n : ℕ) (q : Row) : ℕ :=
  if n % q.p ≠ 0 then 0 else
  if n % (q.p ^ 6) = 0 then 1000000000 else
  let c := if n % (q.p ^ 5) = 0 then 5 else
    if n % (q.p ^ 4) = 0 then 4 else
    if n % (q.p ^ 3) = 0 then 3 else
    if n % (q.p ^ 2) = 0 then 2 else 1
  q.a * c + q.fee p

lemma credit_eq {p n : ℕ} {q : Row} (hq : q.p.Prime) (hn : n ≠ 0)
    (hc : n.factorization q.p ≤ 5) :
    credit p n q = q.receive p (n.factorization q.p) := by
  have hx (k : ℕ) : n % (q.p ^ k) = 0 ↔ k ≤ n.factorization q.p :=
    (Nat.dvd_iff_mod_eq_zero.symm).trans (hq.pow_dvd_iff_le_factorization hn)
  have h1 := hx 1
  rw [pow_one] at h1
  simp only [credit, Row.receive, ne_eq, h1, hx]
  split_ifs <;> first | omega | (congr 2; omega)


def rowCheck (L : List Row) (p : Row) : Bool :=
  [1,2,3,4,5].all fun e =>
    decide (p.weight e + 2 ≤ (L.map (credit p.p (geo p.p e))).sum)

theorem checked (L : List Row) (hn : (L.map Row.p).Nodup)
    (hp : ∀ p ∈ L, p.p.Prime) (h : L.all (rowCheck L) = true) :
    Good L.toFinset := by
  intro p hP e he he' ho
  have hm : p ∈ L := List.mem_toFinset.mp hP
  have hx : e ∈ ([1,2,3,4,5] : List ℕ) := by simp; omega
  have hb := List.all_eq_true.mp (List.all_eq_true.mp h p hm) e hx
  simp only [decide_eq_true_eq, geo_eq _ (hp p hm)] at hb
  rw [← List.sum_toFinset _ (List.Nodup.of_map _ hn)] at hb
  refine hb.trans (le_of_eq (sum_congr rfl ?_))
  intro q hq
  exact credit_eq (hp q (List.mem_toFinset.mp hq))
    (sigma_pos _ _ (pow_ne_zero _ (hp p hm).ne_zero)).ne' (ho q hq)

theorem checked_deadline (L : List Row) (hn : (L.map Row.p).Nodup)
    (hp : ∀ p ∈ L, p.p.Prime) (h : L.all (rowCheck L) = true)
    (hv : (L.map (fun p => p.weight 5)).sum ≤ 321615)
    {a : ℕ → ℕ} (ha : ∀ j, a j ≠ 0) (hs : ∀ j, a (j+1) = σ 1 (a j))
    {j : ℕ} {p : ℕ} (hP : p ∈ L.map Row.p) (ht : p ∣ a j) :
    ∃ i ≤ 160808, ∃ q : ℕ, q.Prime ∧ q^6 ∣ a (j+i) := by
  have hi : Set.InjOn Row.p (↑L.toFinset) := by
    intro x hx y hy
    exact (List.nodup_map_iff_inj_on (List.Nodup.of_map _ hn)).mp hn x
      (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy)
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hP
  have hd : limitValue L.toFinset < 2*160808 := by
    rw [limitValue, List.sum_toFinset _ (List.Nodup.of_map _ hn)]
    omega
  have hh : Active L.toFinset (a j) :=
    ⟨r, List.mem_toFinset.mpr hr, (hp r hr).dvd_iff_one_le_factorization (ha j) |>.mp ht⟩
  obtain ⟨i,hi',q,hq,hv'⟩ := deadline (checked L hn hp h) hi ha hs hh hd
  have hq' := hp q (List.mem_toFinset.mp hq)
  exact ⟨i,hi',q.p,hq', (hq'.pow_dvd_iff_le_factorization (ha _)).mpr hv'⟩

end Smallcap
