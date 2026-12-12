"""Render the finite Lean checks from the plain JSON certificate, without a solver."""
from collections import Counter, defaultdict
import json
from pathlib import Path


def emit():
    data = json.loads(Path(__file__).with_name("smallcap.json").read_text())
    incoming = defaultdict(list)
    for p, a, bonus in data["weights"]:
        for q, f in bonus:
            incoming[q].append((p, f))

    print("""import SmallcapVerify

/-! Generated with export_smallcap.py from smallcap.json. -/
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
namespace Smallcap

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def certs : List Entry := [""")
    print(",\n".join(f"  ({p}, {g}, {sorted(Counter(fs).items())})"
                     for p, g, fs in reversed(data["primes"])))
    print("]\n\ndef rows : List Row := [")
    print(",\n".join(f"  ⟨{p}, {a}, {incoming[p]}⟩" for p, a, _ in data["weights"]))
    print("""]

theorem lucas : validate certs = true := by decide +kernel

theorem tablePrime : ∀ r ∈ rows, r.p.Prime :=
  rows_prime lucas (by decide +kernel)

theorem unique : (rows.map Row.p).Nodup :=
  (show (rows.map Row.p).IsChain (· < ·) from by decide +kernel).pairwise.nodup

theorem tableBound : (rows.map (fun p => p.weight 5)).sum ≤ 321615 := by decide +kernel

def targets : List (List ℕ) := [""")
    def positions(p):
        numbers = [sum(p**i for i in range(e+1)) for e in range(1, 6)]
        last = -1
        for i, (q, _, _) in enumerate(data["weights"]):
            if any(n % q == 0 for n in numbers):
                yield i - last - 1
                last = i
    print(",\n".join("  " + str(list(positions(p))) for p, _, _ in data["weights"]))
    print("""]

theorem tableValid : rows.all (rowCheck rows) = true :=
  includeRows (Is := targets) (by decide +kernel)

theorem localSixth {a : ℕ → ℕ} (ha : ∀ j, a j ≠ 0)
    (hs : ∀ j, a (j+1) = σ 1 (a j))
    {j p : ℕ} (hP : p = 2 ∨ p = 3 ∨ p = 5) (ht : p ∣ a j) :
    ∃ i ≤ 160808, ∃ q : ℕ, q.Prime ∧ q^6 ∣ a (j+i) := by
  apply checked_deadline rows unique tablePrime tableValid tableBound ha hs _ ht
  rcases hP with rfl | rfl | rfl <;> decide +kernel

#print axioms localSixth
end Smallcap""")


if __name__ == "__main__":
    emit()
