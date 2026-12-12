import Smallcap
import Synchronization

/-!
From forced return delays to the finite synchronization inequality.
The premise for a prime p and delay b(p) is an implication at all
occurrences of v. In a graph this follows along a chosen path from
v to p. Several paths may have the same length.
-/
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace SigmaSync

def visits (a : ℕ → ℕ) (N v : ℕ) : Finset ℕ :=
  (range N).filter fun i => v ∣ a i

lemma hit {a : ℕ → ℕ} {N v i : ℕ} :
    i ∈ visits a N v ↔ i < N ∧ v ∣ a i := by
  simp [visits]

def Contributes (m p v c : ℕ) : Prop :=
  p ∈ m.primeFactors ∧ c ≤ (σ 1 (p ^ m.factorization p)).factorization v

lemma combine_inputs {m v : ℕ} {P : Finset ℕ} {c : ℕ → ℕ}
    (hm : m ≠ 0) (hp : ∀ p ∈ P, Contributes m p v (c p)) :
    ∑ p ∈ P, c p ≤ (σ 1 m).factorization v := by
  rw [Smallcap.sigma_val hm]
  refine (sum_le_sum fun p h => (hp p h).2).trans ?_
  exact sum_le_sum_of_subset (fun p h => (hp p h).1)

theorem sigma_return_bound {a : ℕ → ℕ} {N v d r : ℕ} {P : Finset ℕ}
    {c b : ℕ → ℕ} (hN : 0 < N)
    (ha : ∀ i < N, a i ≠ 0)
    (hs : ∀ i, i+1 < N → a (i+1) = σ 1 (a i))
    (hv : v.Prime) (hp : P.Nonempty)
    (hc : ∀ p ∈ P, 0 < c p) (hd : ∀ p ∈ P, b p + 1 ≤ d)
    (hpath : ∀ p ∈ P, ∀ i, i+b p+1 < N → v ∣ a i →
      Contributes (a (i+b p)) p v (c p))
    (hover : ∀ i < N, (a i).factorization v < ∑ p ∈ P, c p)
    (hr : 4*(r*d) ≤ (visits a N v).card) :
    ((visits a N v).card*r)^r ≤ (2*N)^r * N := by
  apply sync_bound (H := P.image fun p => b p+1) hN (fun _ h => (hit.mp h).1) _ _ _ hr
  · intro h hh i hi hlt
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hh
    rw [← Nat.add_assoc] at hlt ⊢
    have hst := hpath p hp i hlt (hit.mp hi).2
    have hle := (hst.2.trans (single_le_sum
      (f := fun q => (σ 1 (q ^ (a (i+b p)).factorization q)).factorization v)
      (fun _ _ => Nat.zero_le _) hst.1))
    rw [← Smallcap.sigma_val (ha (i+b p) (by omega)), ← hs _ hlt] at hle
    exact hit.mpr ⟨hlt, (hv.dvd_iff_one_le_factorization (ha _ hlt)).mpr
      (le_trans (hc p hp) hle)⟩
  · intro h hh
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hh
    exact hd p hp
  · intro y hy
    have hn := (hit.mp hy).1
    by_contra h
    have hall (p : ℕ) (hp : p ∈ P) : ∃ i ∈ visits a N v, i + (b p+1) = y := by
      by_contra h'
      exact h ⟨b p+1, mem_image.mpr ⟨p,hp,rfl⟩, fun i hi he => h' ⟨i,hi,he⟩⟩
    obtain ⟨q,hq⟩ := hp
    obtain ⟨_,_,he⟩ := hall q hq
    have hpos : 0 < y := by omega
    have hpred : y-1+1 = y := by omega
    have hin (p : ℕ) (hp : p ∈ P) : Contributes (a (y-1)) p v (c p) := by
      obtain ⟨i,hi,heq⟩ := hall p hp
      rw [show y-1 = i+b p by omega]
      exact hpath p hp i (by omega) (hit.mp hi).2
    have hm := combine_inputs (ha (y-1) (by omega)) hin
    rw [← hs _ (by omega), hpred] at hm
    exact (hover y hn).not_ge hm

#print axioms sigma_return_bound
end SigmaSync
