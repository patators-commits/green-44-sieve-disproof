module

public import IntegralBoxUniqueness

@[expose] public section

/-!
# Proved Solution Surface

Exports the complete machine-checked proofs for every theorem declared in `Challenge.lean`,
using only standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`).
-/

namespace IntegralBoxUniqueness

theorem minimum_surface_box_unique_two :
    ∀ n : ℕ, 1 ≤ n → ∃! d : SideTuple n 2, IsMinimizer d :=
  minimum_surface_box_unique_two_proof

theorem three_dimensional_explicit_counterexample :
    1 ≤ witnessVolume ∧
    ∃ U V : SideTuple witnessVolume 3,
      U ≠ V ∧
      halfSurfaceArea U = witnessMinHalfSurface ∧
      halfSurfaceArea V = witnessMinHalfSurface ∧
      ∀ d : SideTuple witnessVolume 3, IsMinimizer d ↔ d = U ∨ d = V :=
  three_dimensional_explicit_counterexample_proof

theorem minimum_surface_box_not_unique :
    ¬ (∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 2 ≤ k → ∃! d : SideTuple n k, IsMinimizer d) :=
  minimum_surface_box_not_unique_proof

theorem nonunique_every_dimension :
    ∀ k : ℕ, 3 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ ¬ (∃! d : SideTuple n k, IsMinimizer d) :=
  nonunique_every_dimension_proof

end IntegralBoxUniqueness
