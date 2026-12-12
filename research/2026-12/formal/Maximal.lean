import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One-sided maximal inequality used in exceptional-runs.md. -/

namespace SigmaMax
open Finset

noncomputable def bad (x : ℕ → ℝ) (F : ℝ) (a b : ℕ) : Finset ℕ := by
  classical
  exact (Ico a b).filter fun j => ∃ l, j < l ∧ l ≤ b ∧ F * (l - (j : ℝ)) < x l - x j

theorem bound (x : ℕ → ℝ) (hx : Monotone x) (F : ℝ) (hF : 0 ≤ F)
    (a b : ℕ) (hab : a ≤ b) :
    F * (bad x F a b).card ≤ x b - x a := by
  classical
  by_cases h : a < b
  · have step (l : ℕ) (hl : a < l) (hlb : l ≤ b) :
        F * (bad x F l b).card ≤ x b - x l :=
      bound x hx F hF l b hlb
    by_cases ha : a ∈ bad x F a b
    · obtain ⟨l,hal,hlb,hh⟩ := (mem_filter.mp ha).2
      have sub : bad x F a b ⊆ Ico a l ∪ bad x F l b := by
        intro i hi
        obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
        obtain ⟨h₃,h₄⟩ := mem_Ico.mp h₁
        rcases lt_or_ge i l with hil|hil
        · exact mem_union_left _ (mem_Ico.mpr ⟨h₃,hil⟩)
        exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨hil,h₄⟩,h₂⟩)
      have hc := (card_le_card sub).trans (card_union_le _ _)
      rw [Nat.card_Ico] at hc
      have hc' : ((bad x F a b).card : ℝ) ≤ ↑(l-a : ℕ) + (bad x F l b).card :=
        by exact_mod_cast hc
      rw [Nat.cast_sub hal.le] at hc'
      have := mul_le_mul_of_nonneg_left hc' hF
      rw [mul_add] at this
      linarith [step l hal hlb]
    · have sub : bad x F a b ⊆ bad x F (a+1) b := by
        intro i hi
        have : i ≠ a := fun he => ha (he ▸ hi)
        obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
        obtain ⟨h₃,h₄⟩ := mem_Ico.mp h₁
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,h₄⟩,h₂⟩
      have hc : ((bad x F a b).card : ℝ) ≤ (bad x F (a+1) b).card :=
        by exact_mod_cast card_le_card sub
      exact (mul_le_mul_of_nonneg_left hc hF).trans
        ((step (a+1) (by omega) h).trans (sub_le_sub_left (hx (Nat.le_succ a)) _))
  · obtain rfl : a = b := by omega
    simp [bad]
termination_by b-a
decreasing_by omega

#print axioms bound
end SigmaMax
