<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000272](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000272&version=1).**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_modified-hasegawa-wakatani-transport-bounds/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization

The paper is named on the [front page of this repository](../README.md).

Theorems 1 to 8, Corollary 1 and the five benchmark bounds of the paper are proved here, with no assumed result from the literature. For smooth solutions of the modified Hasegawa–Wakatani equations in a channel, on all times `t ≥ 0`, they bound the long-time radial transport relative to conduction. The existence of solutions for general initial data is not claimed.

## The compared theorems

Fifty-two theorems of the namespace `Transport.Paper` are compared with [RegistryChallenge.lean](RegistryChallenge.lean), which repeats every definition that they use and imports only Mathlib. In the library they are in [Transport/Paper/Statements.lean](Transport/Paper/Statements.lean).

| Result of the paper | Theorems in Lean |
| --- | --- |
| Section 2, conduction | `conduction` |
| Section 3, linear onset | `linear_threshold` |
| Theorem 1(1) | `orthogonal`, `decay_nl`, `matching_lattice`, `matching_limit`, `threshold_ray`, `dome_ray_decay` |
| Theorem 1(2) | `decay_weighted`, `small_explicit`, `scalar_obstruction` |
| Theorem 2 | `weight_maximum`, `weight_envelope`, `radial_operator_iff`, `weighted_pv`, `weight_minima`, `weight_one`, `weight_eight`, `weight_cosines` |
| Theorem 3 | `kinetic_maximum`, `kinetic_bound`, `kinetic_weight`, `kinetic_obstruction`, `kinetic_envelope`, `kinetic_cosines` |
| Theorem 4 | `wirtinger`, `wirtinger_decimal` |
| Theorem 5 | `strain_strict`, `strain_sup`, `equal_transport`, `wall_decimal`, `coupled_flux`, `coupled_decimal` |
| Theorem 6 | `global_cap`, `skew_adjoint`, `perturbative` |
| Theorem 7 | `general_transport`, `mismatch_decimal` |
| Abstract, growth with the density drop | `equal_growth`, `unequal_growth` |
| Section 5, five benchmarks | `benchmark_1` to `benchmark_5` |
| Theorem 8 | `onset_spectrum`, `onset_constants`, `onset_blocks`, `onset_sobolev`, `onset_transport`, `onset_expansion` |
| Corollary 1 | `interpolate_transport` |

The library states 540 theorems. The [claim map](CLAIM_MAP.tsv) and the [proof steps](PROOF_STEPS.tsv) connect them with the printed claims.

## The files

- `Transport/Defs/All.lean` has every definition of the 52 statements. `RegistryChallenge.lean` repeats them word for word.
- `Transport/Defs/` has the other definitions, `Transport/Paper/Statements.lean` the statements and `Transport/Proofs/` the proofs.

The [guide](WHAT_TO_READ.md) explains the definitions and the proofs. The [audit notes](AUDIT_NOTES.md) describe how the statements model the paper and where a Lean proof takes another route than the printed one.

## How to verify

Install [Lean via elan](https://lean-lang.org/install/), Git, Bash, Python 3.10 or newer, awk and GNU coreutils. In this directory run

```sh
./scripts/check.sh
```

Lake uses the toolchain and the dependencies that are pinned in this directory. The command checks the stored statement hashes, builds the library, asks Lean for the type and the axioms of each theorem, and compares the result with the stored [audit](AUDIT.md). It ends with

```text
Verified 540 theorem reports against AUDIT.md using only standard axioms.
```

To compare the library with the 52 statements, run in the same directory

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --config=comparator.json
```

It ends with `Your solution is okay!`. The `export` line puts `nanoda_bin`, a checker that comes with Lean, on the `PATH`. `lake comparator` also needs `bubblewrap`. The 52 open proofs in `RegistryChallenge.lean` are deliberate.

`./scripts/kernel_replay.sh` replays the library with Lean's kernel and gives one export of it to six checkers. It is a longer, separate check.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
