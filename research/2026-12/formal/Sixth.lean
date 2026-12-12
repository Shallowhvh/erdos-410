import Deterministic
import SmallcapData

/-!
Every full divisor-sum orbit starting at n ≥ 2 is divisible by a prime sixth
power at arbitrarily large indices. The prime can vary with the index.
-/

open ArithmeticFunction FirstPrime
open scoped ArithmeticFunction.sigma

theorem infinitely_many_sixth_powers (a : ℕ → ℕ) (h0 : 2 ≤ a 0)
    (hs : ∀ j, a (j+1) = σ 1 (a j)) (N : ℕ) :
    ∃ t ≥ N, ∃ p : ℕ, p.Prime ∧ p^6 ∣ a t := by
  by_contra h
  let b (j : ℕ) := a (N+j)
  have hb : 2 ≤ b 0 := by
    have := increasing h0 hs N
    dsimp [b]
    omega
  have ht : ∀ j, b (j+1) = σ 1 (b j) := fun j => hs (N+j)
  have ha : ∀ j, b j ≠ 0 := fun j => by have := increasing hb ht j; omega
  have he {j p : ℕ} (hp : p.Prime) (hd : p^6 ∣ b j) : False :=
    h ⟨N+j, Nat.le_add_right _ _, p, hp, hd⟩
  apply no_avoiding_orbit hb ht
  · intro j p hp hd
    obtain ⟨i, _, q, hq, hd'⟩ := Smallcap.localSixth ha ht hp hd
    exact he hq hd'
  · intro j p
    by_contra! hl
    have hpr := Nat.prime_of_mem_primeFactors
      ((Smallcap.pos_iff p (b j)).mp (by omega))
    exact he hpr ((hpr.pow_dvd_iff_le_factorization (ha j)).mpr hl)

#print axioms infinitely_many_sixth_powers
