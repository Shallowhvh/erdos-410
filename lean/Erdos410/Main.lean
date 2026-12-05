import Erdos410.Graph
import Erdos410.Growth
import Erdos410.Window

/-!
# Erdős 410, exponent 14: assembled statement

Proved here, with no `sorry`:
* `bound_of_blocks`   – block growth ⇒ `a_k > (k/1848)^14`        (REPORT.md §7, end)
* `slow_window`       – a slow window consists of rough odd squares (REPORT.md §2)
* `walks_eight_empty` – the profile graph has no 8-edge walk        (REPORT.md §7, checker)

Still open in Lean: `NoSlowWindow`, i.e. the arithmetic content of REPORT.md §3–§6
(local table rules A–G, the path restrictions, and Nagell–Ljunggren, which enters as a
cited theorem). Given the output of `slow_window`, it suffices to show that the roots
`s_0, …, s_8` realise a walk in `next` avoiding `blocked`, contradicting `walks_eight_empty`.
-/

namespace Erdos410

/-- No slow window: every 11 steps the orbit grows by the factor `1 + 1/Y`. -/
def NoSlowWindow : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ i : ℕ,
    (orbit n i : ℝ) * (1 + 1 / cutoff (orbit n i)) ≤ orbit n (i + 11)

/-- The main theorem, conditional on the arithmetic obstruction `NoSlowWindow`. -/
theorem main_of_noSlowWindow (h : NoSlowWindow) (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk : 1 ≤ k) :
    ((k : ℝ) / 1848) ^ (14 : ℕ) < (ArithmeticFunction.sigma 1)^[k] n :=
  bound_of_blocks (orbit n) (orbit_mono (by omega)) (by simpa [orbit] using hn) (h n hn) k hk

/-- In any slow window the cutoff is at least 2, so `slow_window` applies. -/
lemma two_le_cutoff (A : ℝ) : 2 ≤ cutoff A := le_trans (by norm_num) (le_max_left _ _)

end Erdos410
