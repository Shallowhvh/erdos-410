import Smallcap
import Mathlib.Tactic.Primality.Lucas

/-!
Reflection for the certificate in smallcap.json. Lucas checks are performed
with the mathlib kernel-checkable test (including modular powers).
-/

open Mathlib.Tactic.Primality
namespace Smallcap

abbrev Entry := ℕ × ℕ × List (ℕ × ℕ)

def listed (T : List Entry) (x : ℕ) : Bool :=
  x == 2 || T.any fun z => z.1 == x

def validate : List Entry → Bool
  | [] => true
  | (p,g,fs)::T =>
    lucasCheck p g fs && (fs.all fun u => listed T u.1) && validate T

theorem listed_prime {T : List Entry} (hz : validate T = true) :
    ∀ x, listed T x = true → Nat.Prime x := by
  induction T with
  | nil =>
    intro x hx
    simp [listed] at hx
    exact hx.symm ▸ Nat.prime_two
  | cons z T ih =>
    obtain ⟨p, g, fs⟩ := z
    simp only [validate, Bool.and_eq_true, List.all_eq_true] at hz
    have hp : p.Prime := prime_of_lucasCheck
      (fun f hf => ih hz.2 f.1 (hz.1.2 f hf)) hz.1.1
    intro x hx
    simp only [listed, List.any_cons, Bool.or_eq_true, beq_iff_eq] at hx
    rcases hx with rfl | rfl | h
    · exact Nat.prime_two
    · exact hp
    · exact ih hz.2 x (by simp [listed, h])

theorem rows_prime {T : List Entry} {L : List Row} (hz : validate T = true)
    (h : (L.all fun p => listed T p.p) = true) :
    ∀ p ∈ L, p.p.Prime :=
  fun p hp => listed_prime hz _ (List.all_eq_true.mp h p hp)

end Smallcap

namespace Smallcap

/-- The indices are hints only. Selection is provably a sublist, even for
arbitrary lists of gaps, including requests that go past the end. -/
def pick : List ℕ → List Row → List Row
  | [], _ => []
  | i :: is, L =>
    match L.drop i with
    | [] => []
    | p::ps => p :: pick is ps

lemma pick_sub (I : List ℕ) (L : List Row) : (pick I L).Sublist L := by
  induction I generalizing L with
  | nil => exact List.nil_sublist _
  | cons i is ih =>
    have h := List.drop_sublist i L
    rw [pick]
    cases e : L.drop i with
    | nil => exact List.nil_sublist _
    | cons p ps =>
      rw [e] at h
      exact ((ih ps).cons_cons p).trans h

def testRows (L : List Row) : List Row → List (List ℕ) → Bool
  | [], _ => true
  | _::_, [] => false
  | p::ps, I::Is => rowCheck (pick I L) p && testRows L ps Is

theorem includeRows {L ps : List Row} {Is : List (List ℕ)}
    (h : testRows L ps Is = true) : ps.all (rowCheck L) = true := by
  induction ps generalizing Is with
  | nil => rfl
  | cons p ps ih =>
    cases Is with
    | nil => simp [testRows] at h
    | cons I Is =>
      rw [testRows, Bool.and_eq_true] at h
      rw [List.all_cons, Bool.and_eq_true]
      refine ⟨?_, ih h.2⟩
      unfold rowCheck at *
      apply List.all_eq_true.mpr
      intro e he
      have hx := List.all_eq_true.mp h.1 e he
      simp only [decide_eq_true_eq] at hx ⊢
      exact hx.trans (((pick_sub I L).map _).sum_le_sum fun _ _ => Nat.zero_le _)

end Smallcap
