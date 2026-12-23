# Reading the radial transport proofs

**Start with the quantity being bounded.** The model fixes the densities at opposite walls one ion-sound gyroradius apart. Diffusion alone gives normalized transport one. For a density drop G and diffusivity D, add the time average of the convective flux divided by DG to one. The theorems bound the upper limit as the averaging time tends to infinity. A finite window can have a different mean.

## The compared statements

[RegistryChallenge.lean](RegistryChallenge.lean) states 52 theorems with all their definitions and imports only Mathlib. In [the paper statements](Transport/Paper/Statements.lean) they stand among all 540 theorems of the namespace `Transport.Paper`. The definitions are the same text as in [All.lean](Transport/Defs/All.lean). The [README](README.md#the-compared-theorems) lists the names by theorem of the paper.

Start with these two. Both are about every smooth global solution with stress-free walls.

| Statement | Further hypotheses | Conclusion |
| --- | --- | --- |
| `equal_transport` | Positive coupling and equal viscosity and diffusivity | Theorem 5 bounds normalized transport by `Params.equalBound`. This is the maximum of one and a term proportional to the square root of G. |
| `general_transport` | Positive coupling, with any positive viscosity and diffusivity | Theorem 7 bounds the average convective flux by `Params.fluxBound` and normalized transport by `Params.generalBound`, in each case in the upper limit. No small mismatch or initial potential-vorticity constraint is required. |

In the general result the normalized bound includes one, the square-root term, and the **smaller** of two mismatch corrections. At equal coefficients the corrections vanish. Theorem 5 gives the sharper maximum of one and the square-root term. With unequal coefficients held fixed, the two-thirds power eventually controls the correction. The theorems `equal_growth` and `unequal_growth` give limits for these bounds as the drive increases. Sharpness of the transport growth rates remains open.

The proofs of both theorems use one density lift and a joint finite-window estimate. The library also proves the potential-vorticity steps used in the paper. See [Route differences](AUDIT_NOTES.md#route-differences) for the connection.

Three definitions need care.

- `Upper f b` says that `f(T)` is bounded for large `T` and that its upper limit is at most `b`.
- `Weight.Dominates p γ d` says that `γ M_p - diag(d_j)` is nonnegative on all finite sine sums. Here `M_p` is multiplication by the weight `p`. For the envelope of Theorem 2, `radial_operator_iff` shows that this is the operator inequality on complex L².
- `Onset.Gap c r δ K₀` says that `δ` and `K₀` are constants of a spectral gap above the threshold. Theorem 8 takes them as given, and `onset_spectrum` proves that they exist for all parameters of the theorem. The constants `K_8` and `Δ_0` are explicit functions of them.

## What a solution supplies

Read the first two parts of [All.lean](Transport/Defs/All.lean), the parameters and the channel. The parameters have positive density drop, viscosity, particle diffusivity and period, and nonnegative resistive coupling. Each theorem states any stronger restrictions. A `Solution` supplies two smooth real fields, potential and density perturbation, throughout the closed channel for all nonnegative times. They are periodic in the poloidal coordinate. Their equations hold in the interior for positive time. The resistive term uses the fluctuation after removing the poloidal mean.

Both fields vanish at the radial walls. Stress-free walls also have zero vorticity there. No-slip walls instead impose zero normal derivative of the potential. The theorem `global_cap` allows both wall types and zero coupling. The other bounds on solutions require stress-free walls. The zero perturbation and zero potential witness conduction for either wall at every allowed parameter tuple. A general existence theorem for prescribed initial data is outside the proof.

The predicate `Upper` includes eventual bounds on both sides, so the real-valued upper limit is used on a bounded tail. The proof keeps endpoint terms on finite windows. For estimates involving several quantities the windows must be coordinated. For instance, `flux_sequence` gives one sequence of positive times tending to infinity along which the average flux approaches its finite, nonnegative upper limit.

## A route through the library

| Paper | Useful entry points | What to look for |
| --- | --- | --- |
| Lemma 1 | `pv_equation`, `pv_invariant`, `pv_overshoot`, `pv_mismatch` | Potential vorticity is the vorticity minus total density. With equal diffusivities the wall interval is invariant, and both overshoots decay exponentially in spatial L² for arbitrary compatible initial data. Unequal diffusivities introduce a density source. The bound then controls projected excursions. |
| Theorem 1 | `variation_eigen`, `decay_nl`, `decay_weighted`, `matching_limit` | The amplitude equations describe a linearized mode. The sufficient decay criteria imply exponential decay of perturbation energy and convergence of normalized transport to one. |
| Theorems 2–4 | `weight_cosines`, `kinetic_bound`, `kinetic_weight`, `wirtinger` | The weighted comparison, the kinetic estimate and the period-independent bound have different parameter restrictions. |
| Theorems 5–7 | `strain_sup`, `equal_transport`, `coupled_flux`, `global_cap`, `perturbative`, `general_transport` | The exact supremum belongs to the kinematic strain sum. The perturbative estimate has a strict smallness condition. |
| Section 5 | `master_balance`, `master_blocks`, `fixture_valid`, `benchmark_1` through `benchmark_5` | One profile must work for every admissible frequency. The general implication takes a positivity hypothesis. The five applications discharge it. |
| Theorem 8 | `onset_spectrum`, `onset_constants`, `onset_transport`, `onset_expansion` | The bound starts just above the energy threshold for a fixed weight between zero and one. The gap separates higher radial indices and sufficiently high poloidal frequencies. The proof allows ties between poloidal wavenumbers at radial index one. |
| Corollary 1 | `interpolate_transport` | At the second benchmark's period, coupling and diffusivities, decay holds through drive 2.85. A separate interpolated bound extends through drive 3.2. |

At equal diffusivities write R for coupling divided by the common diffusivity. With period 2π and the matching weight, the sufficient energy threshold divided by linear onset tends to one as R increases. Even then, the interval guaranteed by Theorem 8 ends strictly below linear onset for all sufficiently large R. See `matching_limit` and `onset_width_separation`.

### Five continuum bounds

All five assume a smooth global stress-free solution, equal viscosity and diffusivity 0.001 and period 2π. The table bounds the upper limits of the normalized time averages.

| Case | Drive | Coupling | Upper bound |
| --- | ---: | ---: | ---: |
| B1 | √(512/5) | 100 | 1.441141 |
| B2 | 3.2 | 10 | 1.354599 |
| B3 | 10 | 10 | 16.847573 |
| B4 | 2 | 1 | 5.378240 |
| B5 | 2 | 0.1 | 8.253536 |

The certificate inputs in [All.lean](Transport/Defs/All.lean) are rational. The proof combines exact integer comparisons and bounds on rounding errors with analytical estimates for the infinite tails. For B1 the rational test drive is 253/25, followed by transfer to the actual drive. The two current B5 proofs share low-frequency calculations. [Audit notes](AUDIT_NOTES.md) explain where these arguments differ from the printed calculations.

Both primary B2 simulation comparisons missed their prescribed agreement margins. The certified bound and the simulation measurements answer different questions. The proof gives no accuracy estimate for a solver. The isolated-mode calculation in Section 6 gives a slope for the specified truncation. For fixed large R, the paper asks whether the supremum of excess transport over smooth, boundary-compatible global solutions has this right derivative at linear onset. That question remains open.

## Verification

The [main command](README.md#how-to-verify) checks the pinned signatures and definition files, compares the 52 statement headers, builds the library, and asks Lean for each theorem's type and axiom dependencies. The complete generated report is [AUDIT.md](AUDIT.md). Only `propext`, `Classical.choice` and `Quot.sound` are permitted. An axiom list describes dependencies. To see a theorem's premises, read its type and the definitions that occur in it. There are no assumed external certificates or cited theorems added as axioms.

After the build, the following short command displays the types of the compared theorems and their dependencies.

```sh
lake env lean PrintAxioms.lean
```

### Statement comparison

Use a Linux installation with the sandbox tools required by Lake, including bubblewrap. Run each command from this directory with the pinned dependencies available inside the project.

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --config=comparator.json
lake comparator --paranoid --config=comparator.json
```

The [configuration](comparator.json) selects the 52 theorems. Their deliberate `sorry` bodies are confined to the challenge, and the proof library never imports it. Lake compares the elaborated statements and checks the solution dependencies. The first command uses NanoDa and Lean's default kernel. The second one uses more kernels and takes longer. Agreement with the paper's mathematical meaning requires reading the definitions and the paper.

### Replay and exported declarations

For a separate full replay after the build, run the following command.

```sh
./scripts/kernel_replay.sh
```

The script asks Lake to confirm the build is current. It replays the compiled declarations of each non-root module in its imported environment. The root contains only imports. The export includes safe, nonpartial declarations from the entire solution library, including private declarations, together with their transitive dependencies. The script compares the requested names with the export and uses a single file for all six checks. It checks the input digests, process exits, affirmative messages and declaration counts where printed.

The same replay can be split across runs as described by `./scripts/kernel_replay.sh --help`. Store the build unchanged throughout. The replay files under `.lake/kernel_replay/` can be large. A skipped or incomplete check does not qualify as a pass.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0. See [LICENSE](LICENSE).
