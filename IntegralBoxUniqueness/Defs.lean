module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace IntegralBoxUniqueness

/-- A finite domain containing every positive integer edge tuple of volume `n`. -/
abbrev SideTuple (n k : ℕ) := Fin k → Fin (n + 1)

/-- Half the surface area of an integral box: the sum of the products of all but one edge. -/
def halfSurfaceArea {n k : ℕ} (d : SideTuple n k) : ℕ :=
  ∑ i : Fin k, ∏ j ∈ Finset.univ.erase i, (d j : ℕ)

/-- Admissible edge tuples have positive entries, nondecreasing order (`Monotone`), and product `n`. -/
def IsAdmissible {n k : ℕ} (d : SideTuple n k) : Prop :=
  (∀ i, 0 < (d i : ℕ)) ∧ Monotone d ∧ (∏ i, (d i : ℕ)) = n

/-- An admissible tuple minimizes half the surface area among all admissible tuples of volume `n`. -/
def IsMinimizer {n k : ℕ} (d : SideTuple n k) : Prop :=
  IsAdmissible d ∧
    ∀ e : SideTuple n k, IsAdmissible e → halfSurfaceArea d ≤ halfSurfaceArea e

/-- Explicit 9-prime three-dimensional counterexample volume
`N = 4027 * 6397 * 8101 * 93861839 * 154582871 * 197475821 * 1829498161 * 2905031119 * 3678506239`. -/
def witnessVolume : ℕ :=
  11690019394840846825300779926512055862171664484282937731685187031

/-- Exact minimum half-surface area `H` over all admissible 3-tuples of volume `witnessVolume`. -/
def witnessMinHalfSurface : ℕ :=
  15455429592062221110864430748931038206158711

end IntegralBoxUniqueness
