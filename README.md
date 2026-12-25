# Sublinear Bounds on Radial Transport Enhancement in a Modified Hasegawa–Wakatani Channel

Dave Goel · First preprint · December 11, 2026

[Read the paper](paper/Goel_plasma_transport_bounds_v2.40.pdf) · [LaTeX source](paper/Goel_plasma_transport_bounds_v2.40.tex) · [Verification files](supplement/)

We bound long-time radial particle transport relative to conduction in the two-dimensional modified Hasegawa–Wakatani model with fixed densities at stress-free walls one ion-sound gyroradius apart. As the density drop increases with all other parameters fixed and positive, our upper bounds grow as the square root of the drop for equal viscosity and diffusivity and as its two-thirds power otherwise. To our knowledge these are the first continuum bounds on this flux in that setting. We also give a sufficient condition for disturbances of arbitrary amplitude to decay and certify sharper transport bounds at five parameter values. We establish these estimates for smooth, boundary-compatible global solutions without proving global existence for general initial data.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_modified-hasegawa-wakatani-transport-bounds/tree/main/lean

Checked with lake comparator and nanoda 0.4.32. All 52 checked statements (Theorems 1 to 8, Corollary 1, pure conduction in Section 2, the linear threshold in Section 3, the five benchmark bounds in Section 5, and both growth rates of the abstract) are proved unconditionally using only Lean's three standard axioms. The bounds hold for smooth solutions that exist for all times; that such solutions exist for general initial data is not claimed and not proved. The simulations are not in Lean.

Theorem numbers as in version 1 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000272&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_modified-hasegawa-wakatani-transport-bounds/

## Checking the bounds

The [supplement](supplement/README.md) gives two independent checks of the weighted potential-vorticity estimate and the steps to verify the five transport bounds in Section 5.2. To check your copy, keep all five files in the same directory and run

```sh
cd supplement
sha256sum -c SHA256SUMS
```

The two primary simulation comparisons in Section 6 exceeded their agreement margins. The supplement verifies the bounds. It does not contain the solver code or histories needed to repeat the simulations.

## Building the paper

Keep the [figure files](paper/figs_r13/) alongside the main source in the directory structure shown here. From the repository root, run

```sh
cd paper
latexmk -pdf -outdir=build Goel_plasma_transport_bounds_v2.40.tex
```

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files (`lean/`) and the documentation of this repository: Copyright (C) Dave Goel 2026–now, Apache License, Version 2.0.
