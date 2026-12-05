import Mathlib.Data.List.Basic

/-!
# Erdős 410, exponent 14: the profile-graph exhaustion

Kernel-checked version of `check_graph.py` (hand table, mode `14`): the 23-profile graph of
REPORT.md §4, with the forbidden walks of §5–§6, admits no walk with eight edges.
-/

namespace Erdos410

/-- The 23 exponent profiles of roots with `Ω ≤ 6` and at least two distinct primes. -/
inductive Prof
  | p11 | p21 | p111 | p31 | p22 | p211 | p1111 | p41 | p32 | p311 | p221 | p2111
  | p11111 | p51 | p42 | p411 | p33 | p321 | p3111 | p222 | p2211 | p21111 | p111111
  deriving DecidableEq, Repr

open Prof

def Prof.all : List Prof :=
  [p11, p21, p111, p31, p22, p211, p1111, p41, p32, p311, p221, p2111,
   p11111, p51, p42, p411, p33, p321, p3111, p222, p2211, p21111, p111111]

/-- Permitted targets: REPORT.md §4 table (`P=22, H=33, T=222, C=31, D=221, E=2211, Q=32`). -/
def next : Prof → List Prof
  | p11 => [p22, p33]
  | p21 => [p33]
  | p111 => [p22, p33]
  | p31 => [p22, p221, p222, p2211]
  | p22 => [p11, p31, p33, p1111, p411, p3111, p111111]
  | p211 => [p33]
  | p1111 => []
  | p41 => [p22]
  | p32 => Prof.all.filter (fun q => q ∉ [p22, p32, p33, p222])
  | p311 => [p22, p221, p222, p2211]
  | p221 => [p33]
  | p2111 => [p33]
  | p11111 => []
  | p51 => [p22, p221, p33, p222, p2211]
  | p42 => [p2211]
  | p411 => []
  | p33 => [p22, p2111, p1111, p411, p2211, p111111]
  | p321 => [p2211]
  | p3111 => []
  | p222 => [p31, p1111, p411, p3111, p111111]
  | p2211 => []
  | p21111 => []
  | p111111 => []

/-- Forbidden consecutive root sequences (REPORT.md §5–§6, exponent-14 mode). -/
def blocked : List (List Prof) :=
  [[p22, p11, p22], [p22, p33, p22], [p33, p2111, p33],
   [p31, p22, p31], [p31, p22, p33], [p31, p22, p11, p33],
   [p33, p22, p31], [p33, p22, p33], [p33, p22, p11, p33],
   [p31, p222, p31]]

/-- Walks are stored reversed (most recent root first), so suffix tests are prefix tests. -/
def ok (w : List Prof) : Bool :=
  blocked.all fun b => !(b.reverse.isPrefixOf w)

def extend (ws : List (List Prof)) : List (List Prof) :=
  ws.flatMap fun w =>
    match w with
    | [] => []
    | x :: _ => ((next x).map (· :: w)).filter ok

def walks : ℕ → List (List Prof)
  | 0 => Prof.all.map ([·])
  | n + 1 => extend (walks n)

/-- Layer sizes agree with the Python checker: `[23, 61, 142, 236, 243, 192, 102, 35, 0]`. -/
theorem walks_seven_length : (walks 7).length = 35 := by decide +kernel

/-- **No eight-edge walk.** -/
theorem walks_eight_empty : walks 8 = [] := by decide +kernel

end Erdos410
