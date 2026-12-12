# Sublinear Bounds on Radial Transport Enhancement in a Modified Hasegawa–Wakatani Channel

Dave Goel · First preprint · December 11, 2026

[Read the paper](paper/Goel_plasma_transport_bounds_v2.40.pdf) · [LaTeX source](paper/Goel_plasma_transport_bounds_v2.40.tex) · [Verification files](supplement/)

We bound long-time radial particle transport relative to conduction in the two-dimensional modified Hasegawa–Wakatani model with fixed densities at stress-free walls one ion-sound gyroradius apart. As the density drop increases with all other parameters fixed and positive, our upper bounds grow as the square root of the drop for equal viscosity and diffusivity and as its two-thirds power otherwise. To our knowledge these are the first continuum bounds on this flux in that setting. We also give a sufficient condition for disturbances of arbitrary amplitude to decay and certify sharper transport bounds at five parameter values. We establish these estimates for smooth, boundary-compatible global solutions without proving global existence for general initial data.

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

Copyright (C) Dave Goel 2026. All rights reserved.
