# Sublinear bounds on radial transport enhancement in a modified Hasegawa–Wakatani channel: Lean proofs

Dave Goel

How much faster can drift waves carry particles across the magnetic field at the edge of a confined plasma than diffusion alone? This repository contains Lean 4 proofs of Theorems 1 to 8 and Corollary 1 of the paper *Sublinear Bounds on Radial Transport Enhancement in a Modified Hasegawa–Wakatani Channel* ([doi:10.5281/zenodo.25111855](https://doi.org/10.5281/zenodo.25111855)), and of its five benchmark bounds. No result from the literature is assumed. The bounds hold for smooth solutions that exist for all times. That such solutions exist for general initial data is not claimed.

## The model and the quantity that is bounded

The channel has width one, which is one ion-sound gyroradius, and a poloidal period `L_y`. The densities at the two walls are fixed and differ by `G > 0`. The other parameters are the viscosity `μ > 0`, the particle diffusivity `D > 0` and the resistive coupling `α ≥ 0`. The normalized transport `Nu_T` is one plus the mean of the convective flux over the time window from 0 to `T`, divided by `DG`. Pure conduction has `Nu_T = 1`. The theorems bound the upper limit of `Nu_T` as `T → ∞`. The walls are stress-free unless something else is said.

## The compared theorems

`lake comparator` checks 52 theorems against [lean/RegistryChallenge.lean](lean/RegistryChallenge.lean), a file that states them with all their definitions and imports only Mathlib.

1. **Theorem 1, decay to conduction.** For `μ = D = ν` and `α > 0`, the energy of every disturbance decays exponentially, and `Nu_T` tends to one, if `G` lies below an explicit threshold (`decay_nl`). The disturbance may have any size. At period `2π`, with a suitable weight, the ratio of this threshold to the threshold of linear instability tends to one as `α/ν → ∞` (`matching_limit`). A second criterion covers all `μ, D > 0` (`decay_weighted`). At `μ = D` and period `2π`, the drives that this criterion can cover stay below about 96 percent of the linear threshold in the limit `α/ν → 0` (`scalar_obstruction`).
2. **Theorem 2, weighted potential vorticity.** For `μ = D = ν`, `α > 0` and period `2π`, a comparison of two operators on the radial interval gives a flux bound (`weighted_pv`). The weight is bounded, positive almost everywhere and has integral 1. Two explicit weights pass the comparison, with the factors `17/20` and `8283/10000` (`weight_one`, `weight_eight`), and give two flux bounds (`weight_cosines`).
3. **Theorem 3, kinetic energy.** For `μ = D = ν`, `α > 0` and every period, a flux bound proportional to `G²` (`kinetic_bound`), a weighted form of it (`kinetic_weight`, `kinetic_cosines`) and a limit of the weights in one comparison (`kinetic_obstruction`).
4. **Theorem 4.** For `μ = D = ν`, `α > 0` and every period, `limsup Nu_T ≤ max(1, 3/(4π^(4/3)) (G/ν)^(2/3))` (`wirtinger`).
5. **Theorem 5.** For `μ = D = ν`, `α > 0` and every period, `limsup Nu_T ≤ max(1, C (α/ν)^(1/8) (G/ν)^(1/2))` with `C = (2/3)(30π)^(-1/4) < 0.214` (`equal_transport`). The wall-strain sum `Σ_(n≥1) k²(nπ)²/((nπ)²+k²)^(5/2)` in its proof has the supremum `1/(3π)` over `k > 0` (`strain_sup`).
6. **Theorem 6.** For all `μ, D > 0`, `α ≥ 0`, every period and stress-free or no-slip walls, `limsup Nu_T ≤ max(1, G/(2π²√(Dμ)))` (`global_cap`). A second bound, at stress-free walls, needs `α > 0` and a smallness condition on `|μ - D| G` (`perturbative`).
7. **Theorem 7.** For all `μ, D, α > 0` and every period, without a smallness condition, bounds on the flux and on `Nu_T` (`general_transport`). For `μ ≠ D` the bound on `Nu_T` grows as `G^(2/3)` when only `G` increases (`unequal_growth`). The bound of Theorem 5 grows as `G^(1/2)` (`equal_growth`).
8. **Theorem 8.** For `μ = D` and `α > 0`, a bound on an interval of drives just above the threshold of Theorem 1, with an explicit expansion (`onset_transport`, `onset_expansion`).
9. **Corollary 1.** For `μ = D = 0.001`, `α = 10` and period `2π`, exponential decay of the energy for `G ≤ 2.85` and a bound for `2.85 < G ≤ 3.2` (`interpolate_transport`).
10. **Five benchmarks.** For `μ = D = 0.001` and period `2π`, the bounds in the table (`benchmark_1` to `benchmark_5`). The proofs use rational data that Lean checks.

| Case | `G` | `α` | Upper bound for `limsup Nu_T` |
| --- | ---: | ---: | ---: |
| B1 | √(512/5) | 100 | 1.441141 |
| B2 | 3.2 | 10 | 1.354599 |
| B3 | 10 | 10 | 16.847573 |
| B4 | 2 | 1 | 5.378240 |
| B5 | 2 | 0.1 | 8.253536 |

The library in `lean/` proves 488 further theorems. They cover the two lemmas, further claims of the paper and many single steps of its proofs. They are not compared. The [claim map](lean/CLAIM_MAP.tsv) and the [proof steps](lean/PROOF_STEPS.tsv) together list all 540 theorems. The simulations of the paper play no role in any proof.

## Files

- [lean/RegistryChallenge.lean](lean/RegistryChallenge.lean): the 52 statements with all their definitions. It leaves the proofs open.
- [lean/Transport.lean](lean/Transport.lean) and [lean/comparator.json](lean/comparator.json): the library with the proofs, and the configuration for `lake comparator`. It permits only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- [lean/README.md](lean/README.md): the library, a guide to its files, and how to check the proofs. Lean and Mathlib have version `v4.35.0`.
- [lean/formalization.yaml](lean/formalization.yaml): the description for the registry.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
