module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace Green44

/-- Index type for the 1,000 sieving primes in Green's Open Problem 44. -/
abbrev Idx := Fin 1000

/-- A tuple of 1,000 primes `q` is admissible at scale `N` if all entries are prime, strictly
increasing, and bounded by `q 999 < N^(9/10)` (written division-free as `(q 999)^10 < N^9`). -/
def admissible (N : ℕ) (q : Idx → ℕ) : Prop :=
  (∀ i, (q i).Prime) ∧ StrictMono q ∧ (q 999) ^ 10 < N ^ 9

/-- Close-prime cluster condition with quadratic drift parameter `c`: `q` is admissible at `N`,
starts above `(1/2) * N^(9/10)`, and satisfies `c * (1 + (q 999 - q 0) * (N / q 0) * (N / q 0 + 1)) ≤ N`. -/
def closePrimes (N c : ℕ) (q : Idx → ℕ) : Prop :=
  admissible N q ∧
  N ^ 9 ≤ (2 * q 0) ^ 10 ∧
  c * (1 + (q 999 - q 0) * (N / q 0) * (N / q 0 + 1)) ≤ N

/-- Eventual (`N ≥ N₀`) version of Green's Open Problem 44. -/
def eventualGreen44 : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ (q : Idx → ℕ) (A : (i : Idx) → Finset (ZMod (q i))),
      admissible N q →
      (∀ i, (A i).card = q i / 2) →
      10 * ((Finset.Icc 1 N).filter (fun x => ∀ i, (x : ZMod (q i)) ∉ A i)).card ≤ N

end Green44
