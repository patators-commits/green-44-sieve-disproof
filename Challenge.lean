module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# Refutation and Half-Density Interval-Band Lower Bounds for Green's Open Problem 44

Standalone human-auditable statement surface resolving in the negative the exact Lean formulation
of Ben Green's Open Problem 44 in `FormalConjectures/GreensOpenProblems/44.lean` (closely related
to Erdős Problem 1202):

1. `not_green_44`: exact logical negation of `green_44` in `FormalConjectures`.
2. `explicit_witness_100000`: exhibits 1,000 primes `20011 ≤ p_0 < ... < p_999 = 31607 < 100000^(9/10)`
   with upper-half forbidden residue sets `|A_i| = p_i / 2` whose exact survivor set in
   `[1, 100000]` is `[1, 10005]` (`10 * 10005 = 100050 > 100000`).
3. `half_density_lower_bound`: general unconditional quadratic-loss interval-band lower bound
   `N / 2 ≤ |survivors| + (P - m) * (N / m) * (N / m + 1) / 2` for arbitrary finite families of
   moduli `m ≤ q_i ≤ P` removing upper-half residues `x % q_i ≥ (q_i + 1) / 2`.
4. `not_eventual_green_44`: proves that even the eventual (`N ≥ N₀`) version of `green_44` fails
   whenever 1,000 primes cluster in short intervals satisfying `closePrimes N 2 q`.
-/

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

/-- **Unconditional Refutation of `green_44`**: exact logical negation of the theorem statement
`Green44.green_44` in `FormalConjectures/GreensOpenProblems/44.lean`. -/
theorem not_green_44 :
    ¬ (∀ (N : ℕ) (p : Fin 1000 → ℕ) (A : (i : Fin 1000) → Finset (ZMod (p i))),
      let remaining := (Finset.Icc 1 N).filter (fun x => ∀ i, (x : ZMod (p i)) ∉ A i)
      (∀ i, (p i).Prime) →
      StrictMono p →
      (p 999) ^ 10 < N ^ 9 →
      (∀ i, (A i).card = (p i) / 2) →
      10 * remaining.card ≤ N) := by
  sorry

/-- **Explicit Scale-`100000` Counterexample Witness**: exhibits 1,000 strictly increasing primes
`q` with `(q 999)^10 < 100000^9` and forbidden sets `|A i| = q i / 2` whose exact set of survivors
in `[1, 100000]` is `[1, 10005]` (cardinality `10005 > 100000 / 10`). -/
theorem explicit_witness_100000 :
    ∃ (q : Fin 1000 → ℕ) (A : (i : Fin 1000) → Finset (ZMod (q i))),
      (∀ i, (q i).Prime) ∧
      StrictMono q ∧
      (q 999) ^ 10 < 100000 ^ 9 ∧
      (∀ i, (A i).card = (q i) / 2) ∧
      (Finset.Icc 1 100000).filter (fun x => ∀ i, (x : ZMod (q i)) ∉ A i) =
        Finset.Icc 1 10005 := by
  sorry

/-- **Unconditional Half-Density Interval-Band Lower Bound**: for any finite family of moduli
`0 < m ≤ q i ≤ P`, the number of integers in `[1, N]` with residue strictly below `(q i + 1) / 2`
for every `i` is at least `N / 2 - (P - m) * (N / m) * (N / m + 1) / 2`. -/
theorem half_density_lower_bound :
    ∀ {ι : Type} [Fintype ι] (N m P : ℕ) (q : ι → ℕ),
      0 < m → m ≤ P → (∀ i, m ≤ q i) → (∀ i, q i ≤ P) →
      N / 2 ≤ ((Finset.Icc 1 N).filter (fun x => ∀ i, x % q i < (q i + 1) / 2)).card +
        (P - m) * (N / m) * (N / m + 1) / 2 := by
  sorry

/-- **Conditional Asymptotic Refutation of Eventual Green #44**: if for all sufficiently large `N`
there exist 1,000 primes satisfying the short-interval clustering condition `closePrimes N 2 q`,
then even the eventual (`N ≥ N₀`) version `eventualGreen44` is false. -/
theorem not_eventual_green_44 :
    (∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ q : Idx → ℕ, closePrimes N 2 q) →
    ¬ eventualGreen44 := by
  sorry

end Green44
