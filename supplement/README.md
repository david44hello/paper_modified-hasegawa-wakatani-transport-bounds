# Reproducing the wall-bounded plasma transport bounds

Version 1.20, 11 December 2026. This supplement contains two independent checks of the weighted potential-vorticity bound and a portable archive for five continuum transport bounds.

From the directory containing this README, check the two Python files, this document and the compressed archive together.

```sh
sha256sum -c SHA256SUMS
```

## Eight-cosine weight

From this directory, run the following with Python 3. Both scripts use the standard library.

```sh
python3 weighted_pv_replay.py
python3 weighted_pv.py
```

The first command checks the factor 8283/10000 by reverse Schur elimination on two 20-by-20 rational blocks. Its JSON result gives the factor, positive-pivot summaries and the infinite-tail lower bound 726987/15130000. The second command uses forward LDL elimination. Its output lists the tested cosine weights by degree. The degree-eight row gives the corresponding certified factor.

## Five continuum transport bounds

The README inside the archive uses the original section number §7.2. In the paper, see the five benchmark ceilings in §5.2 and the eight replay cases in the verification manifest in Appendix B. Match rows by case name. The first two rows in `cases.tsv` correspond to benchmarks B2 and B1, in that order.

Use Python 3.12. Start in a fresh directory containing the archive. The following checks use only the standard library and the system utilities. They verify the archived files and results without repeating the interval calculations.

```sh
tar -xzf five-fixture-replay-v020.tar.gz
cd five-fixture-replay
sha256sum -c SHA256SUMS
python3.12 run.py --check-archive
```

For a fresh 192-bit replay, stay in the extracted directory. Use a new output directory for each run. The runner checks both negative controls and compares key fields against the manifest.

```sh
python3.12 -m venv .venv
.venv/bin/python -m pip install python-flint==0.9.0
.venv/bin/python run.py --out replay-output
```

For a separate byte comparison of all eight result files, run the following in the same directory. The reference replay used CPython 3.12.3 and python-flint 0.9.0.

```sh
(
    for reference in receipts/*.json; do
        cmp "$reference" "replay-output/${reference##*/}" || exit 1
    done
)
```

The eight rows of `cases.tsv` include seven certified results and one expected inconclusive check. For the low-adiabaticity case at drive 2 and adiabaticity 0.1, the generic checker leaves the original cutoff-36 tail unresolved. A separate Schur checker certifies those same profile bytes, and the generic checker certifies the same physical coefficients at cutoff 64. Both give the ceiling 8.253536 after outward rounding.

## Scope of the simulation evidence

The replay checks the continuum certificates. The archive’s `DNS.md` summarizes selected direct numerical simulations. Reproducing the simulation diagnostics in the paper requires additional records, including solver code, time histories, checkpoint fields and full discretization budgets. This supplement omits those records.

In the archive, “preregistered” means that an internal protocol dated 10 December 2026 specified the agreement test for the two solvers in advance. We make no claim of public registration. For each seed at the primary benchmark B2, the allowance sums both sampling half-widths and each solver’s absolute changes under separate mesh and time-step refinements. Both baseline discrepancies exceeded that allowance. For the separate test of drift between halves of a single run, we chose the tolerance of twice the sampling half-width during implementation.
