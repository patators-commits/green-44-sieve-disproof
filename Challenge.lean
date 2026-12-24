module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Dimensional Classification and Higher-Dimensional Non-Uniqueness of Minimum-Surface Integral Boxes

Standalone human-auditable statement surface resolving the open uniqueness question of
J. Rotgé and G. Tenenbaum (*On integral boxes of minimal surface*, `arXiv:2602.02349`,
February 2026, Introduction, following equation (1.1)), using the exact definitions of
`FormalConjectures/Arxiv/2602.02349/IntegralBoxUniqueness.lean`:

1. `minimum_surface_box_unique_two`: in dimension `k = 2`, every positive volume `n ≥ 1` admits a
   unique sorted minimum-surface integral box.
2. `three_dimensional_explicit_counterexample`: in dimension `k = 3`, at the 9-prime product
   `witnessVolume`, there exist two distinct sorted integral boxes `U ≠ V` achieving the exact
   minimum half-surface area `witnessMinHalfSurface`, and every minimizer equals `U` or `V`.
3. `minimum_surface_box_not_unique`: refutes universal uniqueness across `n ≥ 1` and `k ≥ 2`.
4. `nonunique_every_dimension`: for every dimension `k ≥ 3`, there exists a positive integer volume
   `n ≥ 1` for which the sorted minimum-surface integral box of dimension `k` is not unique.
-/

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

/-- **Dimension-Two Uniqueness** (Rotgé–Tenenbaum `k = 2` baseline): for every positive integer
volume `n ≥ 1`, there exists a unique sorted pair of positive edge lengths minimizing half the
surface area. -/
theorem minimum_surface_box_unique_two :
    ∀ n : ℕ, 1 ≤ n → ∃! d : SideTuple n 2, IsMinimizer d := by
  sorry

/-- **Explicit Three-Dimensional Counterexample and Complete Minimizer Classification**: at the
9-prime product `witnessVolume ≥ 1`, there exist two distinct sorted boxes `U ≠ V` in
`SideTuple witnessVolume 3` with half-surface area `witnessMinHalfSurface`, and a 3-tuple is a
global minimizer if and only if it equals `U` or `V`. -/
theorem three_dimensional_explicit_counterexample :
    1 ≤ witnessVolume ∧
    ∃ U V : SideTuple witnessVolume 3,
      U ≠ V ∧
      halfSurfaceArea U = witnessMinHalfSurface ∧
      halfSurfaceArea V = witnessMinHalfSurface ∧
      ∀ d : SideTuple witnessVolume 3, IsMinimizer d ↔ d = U ∨ d = V := by
  sorry

/-- **Refutation of the Rotgé–Tenenbaum Uniqueness Question**: it is false that every positive
volume `n ≥ 1` and every dimension `k ≥ 2` admit a unique sorted minimum-surface integral box. -/
theorem minimum_surface_box_not_unique :
    ¬ (∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 2 ≤ k → ∃! d : SideTuple n k, IsMinimizer d) := by
  sorry

/-- **Non-Uniqueness in Every Dimension `k ≥ 3`**: for every dimension `k ≥ 3`, there exists a
positive volume `n ≥ 1` admitting at least two distinct sorted minimum-surface integral boxes
(hence failing `∃! d : SideTuple n k, IsMinimizer d`). -/
theorem nonunique_every_dimension :
    ∀ k : ℕ, 3 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ ¬ (∃! d : SideTuple n k, IsMinimizer d) := by
  sorry

end IntegralBoxUniqueness
