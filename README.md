# Dimensional Classification and Higher-Dimensional Non-Uniqueness of Minimum-Surface Integral Boxes

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** formalization resolving in the negative the open uniqueness question of J. Rotgé and G. Tenenbaum (*On integral boxes of minimal surface*, [`arXiv:2602.02349`](https://arxiv.org/abs/2602.02349), February 2026, Introduction, following equation (1.1)), using the exact definitions of [`FormalConjectures/Arxiv/2602.02349/IntegralBoxUniqueness.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2602.02349/IntegralBoxUniqueness.lean).

Establishes the complete dimensional dichotomy for positive integer boxes of fixed volume `n ≥ 1` minimizing surface area:
- **Dimension `k = 2`:** the sorted minimizing edge pair is **always unique** for every `n ≥ 1`.
- **Every dimension `k ≥ 3`:** uniqueness **fails** — starting from an explicit 9-prime product `witnessVolume ≈ 1.169 × 10⁶⁴` in dimension `3` with **exactly two** distinct global minimizers `U ≠ V` (certified across all factorizations via Pratt primality proofs and division-free AM-GM divisor pruning), and lifting non-uniqueness inductively to every `k ≥ 3` by adjoining primes `p > n`.

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Verification Kernels:** `Lean` (`v4.37.1`), `con-ron`, and `NanoDa` via `lake comparator`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`s in proof modules, `0` `native_decide`)
- **License:** Apache-2.0

---

## Advertised Theorems (`Challenge.lean` / `Solution.lean`)

1. **`IntegralBoxUniqueness.minimum_surface_box_unique_two`** — for every `n ≥ 1`, `∃! d : SideTuple n 2, IsMinimizer d`.
2. **`IntegralBoxUniqueness.three_dimensional_explicit_counterexample`** — at the 9-prime product `witnessVolume = 4027 · 6397 · 8101 · 93861839 · 154582871 · 197475821 · 1829498161 · 2905031119 · 3678506239`, exhibits two distinct sorted boxes:
   - `U = (2208912333333881079941, 2289889341160361544563, 2311118723759292762857)`,
   - `V = (2208700892258189993837, 2291036342632678471331, 2310182802962181785873)`,
   both achieving half-surface area `witnessMinHalfSurface = 15455429592062221110864430748931038206158711`, and proves `∀ d : SideTuple witnessVolume 3, IsMinimizer d ↔ d = U ∨ d = V`.
3. **`IntegralBoxUniqueness.minimum_surface_box_not_unique`** — proves `¬ (∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 2 ≤ k → ∃! d : SideTuple n k, IsMinimizer d)`.
4. **`IntegralBoxUniqueness.nonunique_every_dimension`** — proves `∀ k : ℕ, 3 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ ¬ (∃! d : SideTuple n k, IsMinimizer d)` (determining the *smallest* counterexample volume `n > 10⁸` in dimension `3` remains open).

---

## Repository Structure

- `Challenge.lean` — standalone human-auditable statement surface importing only `Mathlib`.
- `Solution.lean` — exports all proved theorems matching `Challenge.lean` and `comparator.json`.
- `IntegralBoxUniqueness/Defs.lean` — shared definitions matching `Challenge.lean` and `FormalConjectures` verbatim.
- `IntegralBoxUniqueness/Core.lean` — complete machine-checked proof development (`0 sorry`, `0 native_decide`).
- `IntegralBoxUniqueness.lean` — top-level module re-exporting definitions and proofs.
- `comparator.json` — `lake comparator` verification contract.
- `formalization.yaml` — Palomar `v0.4` formalization metadata.

---

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
