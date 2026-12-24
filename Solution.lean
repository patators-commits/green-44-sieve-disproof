module

public import Green44

@[expose] public section

/-!
# Proved Solution Surface

Exports complete machine-checked proofs for every theorem declared in `Challenge.lean`.
-/

namespace Green44

theorem not_green_44 :
    ¬ (∀ (N : ℕ) (p : Fin 1000 → ℕ) (A : (i : Fin 1000) → Finset (ZMod (p i))),
      let remaining := (Finset.Icc 1 N).filter (fun x => ∀ i, (x : ZMod (p i)) ∉ A i)
      (∀ i, (p i).Prime) →
      StrictMono p →
      (p 999) ^ 10 < N ^ 9 →
      (∀ i, (A i).card = (p i) / 2) →
      10 * remaining.card ≤ N) :=
  not_green_44_proof

theorem explicit_witness_100000 :
    ∃ (q : Fin 1000 → ℕ) (A : (i : Fin 1000) → Finset (ZMod (q i))),
      (∀ i, (q i).Prime) ∧
      StrictMono q ∧
      (q 999) ^ 10 < 100000 ^ 9 ∧
      (∀ i, (A i).card = (q i) / 2) ∧
      (Finset.Icc 1 100000).filter (fun x => ∀ i, (x : ZMod (q i)) ∉ A i) =
        Finset.Icc 1 10005 :=
  explicit_witness_100000_proof

theorem half_density_lower_bound :
    ∀ {ι : Type} [Fintype ι] (N m P : ℕ) (q : ι → ℕ),
      0 < m → m ≤ P → (∀ i, m ≤ q i) → (∀ i, q i ≤ P) →
      N / 2 ≤ ((Finset.Icc 1 N).filter (fun x => ∀ i, x % q i < (q i + 1) / 2)).card +
        (P - m) * (N / m) * (N / m + 1) / 2 :=
  @half_density_lower_bound_proof

theorem not_eventual_green_44 :
    (∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ q : Idx → ℕ, closePrimes N 2 q) →
    ¬ eventualGreen44 :=
  not_eventual_green_44_proof

end Green44
