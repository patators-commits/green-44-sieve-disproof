# Refutation and Half-Density Interval-Band Lower Bounds for Ben Green's Open Problem 44

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25633706.svg)](https://doi.org/10.5281/zenodo.25633706)
[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** formalization refuting the exact Lean formulation of Ben Green's Open Problem 44 in [`FormalConjectures/GreensOpenProblems/44.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/44.lean) (closely related to [Erdős Problem #1202](https://www.erdosproblems.com/1202)) via a compact `N = 100000` counterexample with exact survivor set `[1, 10005]`, alongside general finite-modulus interval-band half-density lower bounds.

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`s in proof modules, `0` `native_decide`)
- **License:** Apache-2.0

---

## Advertised Theorems (`Challenge.lean` / `Solution.lean`)

1. **`Green44.not_green_44`** — exact logical negation of `Green44.green_44` in `FormalConjectures/GreensOpenProblems/44.lean`.
2. **`Green44.explicit_witness_100000`** — exhibits 1,000 primes `20011 ≤ q 0 < ... < q 999 = 31607` (`31607^10 < 100000^9`) and upper-half residue sets `|A i| = q i / 2` leaving `[1, 10005]` (`10 * 10005 = 100050 > 100000`).
3. **`Green44.half_density_lower_bound`** — proves `N / 2 ≤ |survivors| + (P - m) * (N / m) * (N / m + 1) / 2` for arbitrary finite families `0 < m ≤ q i ≤ P`.
4. **`Green44.not_eventual_green_44`** — refutes the eventual (`N ≥ N₀`) version of Green #44 under short-interval 1,000-prime clustering (`closePrimes N 2 q`).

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
