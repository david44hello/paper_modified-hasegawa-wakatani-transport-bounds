/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Balances
public import Transport.Defs.Channel
public import Transport.Defs.Modes
public import Transport.Defs.Onset
public import Transport.Defs.Velocity
import Transport.Proofs.ExchangeEnergy
import Transport.Proofs.OnsetGeneralReserve
import Transport.Proofs.DriveRays
import Transport.Proofs.ModalDetails
import Transport.Proofs.FixedModeFlux
public import Transport.Defs.Exchange
import Transport.Proofs.VariationScalar
import Transport.Proofs.VariationModes
import Transport.Proofs.VariationCarrier
import Transport.Proofs.VariationResidual
import Transport.Proofs.DensityEquation
import Transport.Proofs.PriceEquivalence
import Transport.Proofs.DroppedOptima
import Transport.Proofs.UnitPrice
public import Transport.Defs.Variation
import Transport.Proofs.RegimeTable
import Transport.Proofs.TransferPositive
import Transport.Proofs.TransferSlopes
import Transport.Proofs.Travelling
import Transport.Proofs.ZonalExcursion
public import Transport.Defs.DriveTransfer
public import Transport.Defs.Generator
import Transport.Proofs.TailSchur
import Transport.Proofs.FullSections
import Transport.Proofs.TailAssembly
import Transport.Proofs.Earlier
public import Transport.Defs.TailSteps
import Transport.Proofs.ReducedTransport
import Transport.Proofs.SingleShells
import Transport.Proofs.ReducedBand
import Transport.Proofs.SingleTruncation
import Transport.Proofs.SingleFlux
public import Transport.Defs.Reduced
import Transport.Proofs.ArchiveData
public import Transport.Defs.Archive
import Transport.Proofs.SingleLinear
public import Transport.Defs.SingleMode
import Transport.Proofs.SearchRecover
import Transport.Proofs.DriveWindow
import Transport.Proofs.SearchScale
import Transport.Proofs.SearchPerspective
public import Transport.Defs.Search
import Transport.Proofs.DriveLow
import Transport.Proofs.ModalEnergy
import Transport.Proofs.OnsetSeparation
public import Transport.Defs.ModalMatrix
import Transport.Proofs.OnsetFirstReserve
import Transport.Proofs.InitialFour
import Transport.Proofs.OnsetFractions
public import Transport.Defs.Initial
import Transport.Proofs.CombinedWindow
public import Transport.Defs.OnsetSteps
import Transport.Proofs.DomeFigure
public import Transport.Defs.Combination
import Transport.Proofs.ExcursionAverages
import Transport.Proofs.DomeWeighted
import Transport.Proofs.DomeSubsequence
import Transport.Proofs.ExcursionCeiling
import Transport.Proofs.DomeLinear
import Transport.Proofs.DomeTies
import Transport.Proofs.DomeShort
import Transport.Proofs.ExcursionTests
import Transport.Proofs.DomeMargins
public import Transport.Defs.Dome
import Transport.Proofs.ClippedVariance
import Transport.Proofs.StrainPoisson
public import Transport.Defs.Excursions
import Transport.Proofs.StrainFourier
import Transport.Proofs.DensityYoung
import Transport.Proofs.ZetaEnvelope
import Transport.Proofs.StrainBessel
import Transport.Proofs.ShiftedPoincare
import Transport.Proofs.DensityLayer
import Transport.Proofs.WallPowers
public import Transport.Defs.StrainTransform
import Transport.Proofs.WallPairing
import Transport.Proofs.WallStrainFlux
import Transport.Proofs.WallProjected
import Transport.Proofs.StrainDecay
public import Transport.Defs.WallStrain
import Transport.Proofs.PerturbSteps
import Transport.Proofs.RadialConsequences
import Transport.Proofs.PVAbsorb
import Transport.Proofs.OptimalWidth
import Transport.Proofs.GrowthViscosity
import Transport.Proofs.GrowthHigh
public import Transport.Defs.RadialL2
import Transport.Proofs.SharedEndpoint
import Transport.Proofs.ExampleGeneral
public import Transport.Defs.Growth
import Transport.Proofs.ExampleCoupled
import Transport.Proofs.ExamplePerturb
import Transport.Proofs.ExampleWeights
import Transport.Proofs.SharedSigned
import Transport.Proofs.SharedJensen
import Transport.Proofs.RealLiftedFlux
import Transport.Proofs.PotentialDiffusion
import Transport.Proofs.ExampleTable
import Transport.Proofs.ExampleGains
import Transport.Proofs.ExampleWalls
public import Transport.Defs.SharedSpectrum
public import Transport.Defs.Examples
import Transport.Proofs.DirichletInverse
import Transport.Proofs.DirichletJet
import Transport.Proofs.CosineDiagonal
import Transport.Proofs.CosineCharges
import Transport.Proofs.CosineFourier
import Transport.Proofs.SkewGeneral
import Transport.Proofs.WallBandTime
public import Transport.Defs.Dirichlet
import Transport.Proofs.AveragedModal
import Transport.Proofs.EdgeAbsorb
import Transport.Proofs.SkewWindow
import Transport.Proofs.SkewCauchy
import Transport.Proofs.EdgeGeometry
import Transport.Proofs.EdgeDecay
import Transport.Proofs.SkewOperator
public import Transport.Defs.Edge
import Transport.Proofs.VariantComparisons
import Transport.Proofs.VariantLimit
public import Transport.Defs.Variant
import Transport.Proofs.OvershootRate
public import Transport.Defs.SkewFlux
import Transport.Proofs.WeakBalances
import Transport.Proofs.NeutralNeighborhood
import Transport.Proofs.ExactVorticity
import Transport.Proofs.NeutralSeparation
import Transport.Proofs.ExactEnergy
public import Transport.Defs.Lifted
import Transport.Proofs.NeutralAdiabatic
import Transport.Proofs.NeutralSmallLimit
import Transport.Proofs.NeutralScalar
import Transport.Proofs.NeutralContinuous
import Transport.Proofs.NeutralShort
import Transport.Proofs.PriceObstruction
import Transport.Proofs.WeightNecessary
import Transport.Proofs.NeutralThreshold
import Transport.Proofs.SmoothModal
import Transport.Proofs.WeightCertificates
import Transport.Proofs.KineticBound
import Transport.Proofs.CosineBounds
import Transport.Proofs.RadialBounds
import Transport.Proofs.OnsetLimit
import Transport.Proofs.WeightTail
import Transport.Proofs.CosineWeights
import Transport.Proofs.WeightEnvelope
import Transport.Proofs.WeightFrequency
import Transport.Proofs.KineticOptimum
import Transport.Proofs.KineticEnvelope
import Transport.Proofs.OnsetSobolev
import Transport.Proofs.OnsetTransport
import Transport.Proofs.ApplyB5
import Transport.Proofs.OnsetGap
import Transport.Proofs.OnsetProfile
import Transport.Proofs.OnsetSplit
import Transport.Proofs.OnsetWidth
public import Transport.Defs.WeightedBounds
public import Transport.Defs.Charged
public import Transport.Defs.Neutral
public import Mathlib.Analysis.Fourier.AddCircle
import Transport.Proofs.ApplyB1
import Transport.Proofs.ApplyB2
import Transport.Proofs.ApplyB3
import Transport.Proofs.ApplyB4
import Transport.Proofs.MasterExtension
import Transport.Proofs.BlockExtension
import Transport.Proofs.TailCoercive
import Transport.Proofs.MasterPhysical
import Transport.Proofs.Bandwidth
public import Transport.Defs.Tails
import Transport.Proofs.ProfileVariance
import Transport.Proofs.FixtureApplication
import Transport.Proofs.ProfileIntegrals
import Transport.Proofs.Perturbative
public import Transport.Defs.Master
import Transport.Proofs.UniformBounds
import Transport.Proofs.CoupledRate
import Transport.Proofs.UniformWall
import Transport.Proofs.DecayWeighted
import Transport.Proofs.CoupledFlux
import Transport.Proofs.ChannelWall
import Transport.Proofs.Decay
import Transport.Proofs.ChannelLift
import Transport.Proofs.Weighted
import Transport.Proofs.Invariance
import Transport.Proofs.Potential
import Transport.Proofs.Energy
import Transport.Proofs.Optimize
import Transport.Proofs.Reductions
import Transport.Proofs.SharpStrain
import Transport.Proofs.Windows
import Transport.Proofs.Velocity
import Transport.Proofs.Small
import Transport.Proofs.Ray
import Transport.Proofs.Arithmetic
import Transport.Proofs.Lift
import Transport.Proofs.Dissipation
import Transport.Proofs.Strain
public import Transport.Defs.Fixtures
import Transport.Proofs.Conduction
import Transport.Proofs.Scalar

public section
noncomputable section
open Real Filter Set
open scoped Topology
namespace Transport.Paper

/-- Auxiliary estimate for the wall-strain series used in the primary bounds. -/
theorem strain_elementary (k : ℝ) (hk : 0 < k) :
    Summable (strainTerm k) ∧ strainSum k ≤ 1/(2*π) :=
  Proofs.strain_elementary k hk

/-- Theorem 5, the wall-strain sum. `Σ_str(k) < 1/(3π)` for every `k > 0`. -/
theorem strain_strict (k : ℝ) (hk : 0 < k) :
    strainSum k < 1/(3*π) :=
  Proofs.strain_strict k hk

/-- Appendix A.6, large wavenumber limit. -/
theorem strain_limit : Tendsto strainSum atTop (𝓝 (1/(3*π))) :=
  Proofs.strain_limit

/-- Theorem 5, the wall-strain sum. The supremum of `Σ_str(k)` over `k > 0` is `1/(3π)`. -/
theorem strain_sup : IsLUB (strainSum '' Ioi 0) (1/(3*π)) :=
  Proofs.strain_sup

/-- Appendix A.6, pointwise wall velocity estimate for one poloidal mode. -/
theorem velocity_mode (k x Z P C : ℝ) (φ : ℕ → ℂ) (hk : 0 < k)
    (hx : x ∈ Icc (0:ℝ) 1) (hC : strainSum k ≤ C)
    (hZ : HasSum (fun i => spectrum (i+1) k ^ 2 * ‖φ i‖^2) Z)
    (hP : HasSum (fun i => spectrum (i+1) k ^ 3 * ‖φ i‖^2) P) :
    Summable (velocityTerm k x φ) ∧
    ‖∑' i, velocityTerm k x φ i‖^2 ≤ 2*C*(min x (1-x))^2*√Z*√P :=
  Proofs.velocity_mode k x Z P C φ hk hx hC hZ hP

/-- Appendix A.6, both signs of the poloidal modes, summed at one radius. -/
theorem velocity_pairs (k Z P : ℕ → ℝ) (φ : ℕ → ℕ → ℂ) (x C z p : ℝ)
    (hk : ∀ m, 0 < k m) (hx : x ∈ Icc (0:ℝ) 1) (hC : ∀ m, strainSum (k m) ≤ C)
    (hZ : ∀ m, HasSum (fun i => spectrum (i+1) (k m) ^ 2 * ‖φ m i‖^2) (Z m))
    (hP : ∀ m, HasSum (fun i => spectrum (i+1) (k m) ^ 3 * ‖φ m i‖^2) (P m))
    (hz : HasSum (fun m => 2 * Z m) z) (hp : HasSum (fun m => 2 * P m) p) :
    Summable (fun m => 2 * ‖∑' i, velocityTerm (k m) x (φ m) i‖^2) ∧
    (∑' m, 2 * ‖∑' i, velocityTerm (k m) x (φ m) i‖^2) ≤
      2*C*(min x (1-x))^2*√z*√p :=
  Proofs.velocity_pairs k Z P φ x C z p hk hx hC hZ hP hz hp

/-- Theorem 1(1), the split of the dissipation on one mode. For `s > 0`, real `ν`, `α` and complex `n`, `φ`, put `q = -sφ - n` and `w = n - φ`. Then `νs|n|² +
νs²|φ|² + α|w|² = νs/(1+s) |q|² + (α + νs²/(1+s)) |w|²`. -/
theorem orthogonal (ν α s : ℝ) (hs : 0 < s) (n φ : ℂ) :
    ν*s*‖n‖^2 + ν*s^2*‖φ‖^2 + α*‖n - φ‖^2 =
      ν*s/(1+s)*‖-(s:ℂ)*φ - n‖^2 + (α + ν*s^2/(1+s))*‖n - φ‖^2 :=
  Proofs.orthogonal ν α s hs n φ

/-- Appendix A.9, factorization before subtracting the drive. -/
theorem determinant_factor (ν α r s : ℝ) :
    dissDet ν α r s = (1-r)*ν*s*(1+r*s)*(ν*s^2+α*(1+s)) :=
  Proofs.determinant_factor ν α r s

/-- Appendix A.9, identification of the nonlinear threshold. Here `μ = D` and `α > 0`. -/
theorem determinant_threshold (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (r s k : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (hs : 0 < s) (hk : 0 < k) :
    dissDet c.D c.α r s = k^2/4 * modeNL c r s k ^ 2 :=
  Proofs.determinant_threshold c he ha r s k hr hs hk

/-- Theorem 1(1), second consequence. For `μ = D = ν`, `α > 0`, period `2π` and `R ≤ 50`, the threshold `G_NL(R;6/13)` is larger than `32√(αν)`. -/
theorem threshold_ray (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (hL : c.Ly = 2*π) (hR : c.R ≤ 50) :
    32*√(c.α*c.D) < threshold c (modeNL c (6/13)) :=
  Proofs.threshold_ray c he ha hL hR

/-- Appendix A.2, strict pointwise discriminants give one uniform margin. -/
theorem small_margin (c : Params) (ε : ℝ) (hε : 0 < ε) (h : smallTest c ε) :
    ∃ ρ ∈ Ico (0:ℝ) 1, allModes c (fun s k =>
      ε^2*c.G^2*k^2 + c.α^2*(1+ε)^2 ≤ ρ^2*(4*ε*(c.D*s+c.α)*(c.μ*s^2+c.α))) :=
  Proofs.small_margin c ε hε h

/-- Theorem 1(2), at every period. If `0 < α ≤ √(Dμ)` and `G ≤ Dμ/α`, the inequality of part (2) holds on every mode with `ε = α²/(Dμ)`. -/
theorem small_explicit (c : Params) (ha : 0 < c.α) (ha' : c.α ≤ √(c.D*c.μ))
    (hG : c.G ≤ c.D*c.μ/c.α) : smallTest c (c.α^2/(c.D*c.μ)) :=
  Proofs.small_explicit c ha ha' hG

/-- Section 2. Pure conduction, `φ = n = 0`, is a solution for all parameters and both kinds of walls. Its normalized transport is one on every time window from
`0` to `T > 0`. -/
theorem conduction (c : Params) (wall : Wall) :
    Solution c ⟨0,0⟩ wall ∧ ∀ T > 0, c.nu (avg (flux c ⟨0,0⟩)) T = 1 :=
  Proofs.conduction c wall

/-- Lemma 1, uniform bounds on energy and enstrophy. -/
theorem uniform_bounds (c : Params) (u : Fields) (hu : Solution c u .stressFree) :
    ∃ M : ℝ, ∀ t ≥ 0, energy c u t ≤ M ∧ normSq c u.ζ t ≤ M :=
  Proofs.uniform_bounds c u hu

/-- Lemma 1, potential vorticity equation, including the diffusivity mismatch. -/
theorem pv_equation (c : Params) (u : Fields) (hu : Solution c u .stressFree) :
    ∀ t > 0, ∀ x ∈ Ioo (0:ℝ) 1, ∀ y,
      dt (u.pv c) t x y + jac u.φ (u.pv c) t x y =
        c.μ * lap (u.pv c) t x y + (c.μ-c.D) * lap u.n t x y :=
  Proofs.pv_equation c u hu

/-- Lemma 1, pointwise invariance requires the initial PV interval. Here `μ = D`. -/
theorem pv_invariant (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D)
    (hi : ∀ x ∈ Icc (0:ℝ) 1, ∀ y, u.pv c 0 x y ∈ Icc (-c.G) 0) :
    ∀ t ≥ 0, ∀ x ∈ Icc (0:ℝ) 1, ∀ y, u.pv c t x y ∈ Icc (-c.G) 0 :=
  Proofs.pv_invariant c u hu he hi

/-- Theorem 1(1), for `μ = D = ν`, `α > 0` and every period. Let `0 < r < 1` and `G < G_NL(R;r)`. For every smooth global solution with stress-free walls the
energy decays exponentially, and the normalized transport tends to one. -/
theorem decay_nl (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1)
    (hG : c.G < threshold c (modeNL c r)) : Decay c u :=
  Proofs.decay_nl c u hu he ha r hr hG

/-- Theorem 1(2), for all `μ, D > 0`, `α ≥ 0` and every period. Suppose that for some `ε > 0` the inequality `ε²G²k² + α²(1+ε)² < 4ε(Ds+α)(μs²+α)` holds on
every mode. For every smooth global solution with stress-free walls the energy decays exponentially, and the normalized transport tends to one. -/
theorem decay_weighted (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (ε : ℝ) (hε : 0 < ε) (hs : smallTest c ε) : Decay c u :=
  Proofs.decay_weighted c u hu ε hε hs

/-- Lemma 2, energy decay on the low-drive branch. Here `μ = D` and `α > 0`. -/
theorem decay_energy (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) (hG : c.G < 4*π^2*c.D) : Decay c u :=
  Proofs.decay_energy c u hu he ha hG

/-- Appendix A.7, deriving the lifted energy estimates for either wall. -/
theorem channel_lift (c : Params) (u : Fields) (wall : Wall) (hu : Solution c u wall) :
    Lift c (avg (flux c u)) :=
  Proofs.channel_lift c u wall hu

/-- Appendix A.1 and A.8, from the channel to the wall and clipping estimates. -/
theorem channel_wall (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (ha : 0 < c.α) : WallData c (avg (flux c u)) :=
  Proofs.channel_wall c u hu ha

/-- Appendix A.2 and A.5, the two weighted energy estimates at equal diffusivities. -/
theorem channel_energy (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) : EnergyData c (avg (flux c u)) :=
  Proofs.channel_energy c u hu he ha

/-- The finite estimates are consistent even at zero time-averaged flux. -/
theorem data_witness (c : Params) : WallData c (fun _ => 0) ∧ EnergyData c (fun _ => 0) :=
  Proofs.data_witness c

/-- Appendix A.7, absorbing the lifted flux and choosing the layer width. -/
theorem from_lift (c : Params) (F : ℝ → ℝ) (h : Lift c F) :
    Upper (c.nu F) c.linearBound ∧ IsBoundedUnder (· ≤ ·) atTop F ∧
    IsBoundedUnder (· ≥ ·) atTop F ∧ 0 ≤ limsup F atTop :=
  Proofs.from_lift c F h

/-- Joint vorticity and gradient estimate retaining both enstrophy losses. -/
theorem joint_enstrophy (q z p e : ℝ) (h : p^2 + z^2 ≤ q*z + e) :
    3*z*p ≤ q^2 + 5*e/2 :=
  Proofs.joint_enstrophy q z p e h

/-- Appendix A.8, take the upper limit with the width still fixed. -/
theorem from_windows (c : Params) (F : ℝ → ℝ) (ha : 0 < c.α) (h : WallData c F) :
    WallLaw c (limsup F atTop) :=
  Proofs.from_windows c F ha h

/-- Appendix A.6, closing the conduction branch using weighted energy. Here `μ = D` and `α > 0`. -/
theorem from_energy (c : Params) (F : ℝ → ℝ) (he : c.μ = c.D) (ha : 0 < c.α)
    (hl : lowDrive c) (h : EnergyData c F) : Tendsto (c.nu F) atTop (𝓝 1) :=
  Proofs.from_energy c F he ha hl h

/-- Appendix A.6, equal-diffusivity optimization above the layer crossover. -/
theorem wall_high (c : Params) (L : ℝ) (he : c.μ = c.D) (ha : 0 < c.α)
    (hg : ¬ lowDrive c) (h : WallLaw c L) : 1 + L/(c.D*c.G) ≤ c.equalBound :=
  Proofs.wall_high c L he ha hg h

/-- Appendix A.8, optimize before introducing the two mismatch estimates. -/
theorem wall_quadratic (c : Params) (L : ℝ) (ha : 0 < c.α) (h : WallLaw c L) :
    L^2 ≤ c.a^2 + c.b^2 * √L :=
  Proofs.wall_quadratic c L ha h

/-- Appendix A.8, both corrections to the limiting convective flux. -/
theorem solve_flux (L a b : ℝ) (hL : 0 ≤ L) (ha : 0 < a) (hb : 0 ≤ b)
    (h : L^2 ≤ a^2 + b^2 * √L) :
    L ≤ a + min (b ^ ((4:ℝ)/3)) (b^2 / (2 * √a)) :=
  Proofs.solve_flux L a b hL ha hb h

/-- Theorem 5, transport deduction from the explicit finite-window estimates. Here `μ = D` and `α > 0`. -/
theorem equal_reduction (c : Params) (F : ℝ → ℝ) (he : c.μ = c.D) (ha : 0 < c.α)
    (hw : WallData c F) (hen : EnergyData c F) :
    Upper (c.nu F) c.equalBound :=
  Proofs.equal_reduction c F he ha hw hen

/-- Theorem 7, both flux and total transport from the finite-window estimates. -/
theorem general_reduction (c : Params) (F : ℝ → ℝ) (ha : 0 < c.α) (hw : WallData c F) :
    Upper F c.fluxBound ∧ Upper (c.nu F) c.generalBound :=
  Proofs.general_reduction c F ha hw

/-- Theorem 4, for `μ = D = ν`, `α > 0` and every period. For every smooth global solution with stress-free walls, `limsup Nu_T ≤ max(1, 3/(4π^(4/3))
(G/ν)^(2/3))`. -/
theorem wirtinger (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) :
    Upper (c.nu (avg (flux c u))) c.wirtingerBound :=
  Proofs.wirtinger c u hu he ha

/-- Theorem 5, for `μ = D = ν`, `α > 0` and every period. For every smooth global solution with stress-free walls, `limsup Nu_T ≤ max(1, C_D (α/ν)^(1/8)
(G/ν)^(1/2))` with `C_D = (2/3)(30π)^(-1/4)`. -/
theorem equal_transport (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) :
    Upper (c.nu (avg (flux c u))) c.equalBound :=
  Proofs.equal_transport c u hu he ha

/-- Theorem 5, the coupled flux bound, for `μ = D = ν`, `α > 0` and every period. For every smooth global solution with stress-free walls, `limsup Γ_T ≤ C_cpl
ν^(2/5) α^(1/15) G^(23/15)` with `C_cpl = ((2/3) 2^(1/8) (15π)^(-1/4))^(16/15)`. -/
theorem coupled_flux (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) : Upper (avg (flux c u)) c.coupledBound :=
  Proofs.coupled_flux c u hu he ha

/-- Theorem 6(1), for all `μ, D > 0`, `α ≥ 0`, every period and both kinds of walls. For every smooth global solution, `limsup Nu_T ≤ max(1, G/(2π²√(Dμ)))`. -/
theorem global_cap (c : Params) (u : Fields) (wall : Wall) (hu : Solution c u wall) :
    Upper (c.nu (avg (flux c u))) c.linearBound :=
  Proofs.global_cap c u wall hu

/-- Theorem 6(2), for all `μ, D, α > 0` and every period with `η = C_K|μ-D|G/(2κ₀μ√(αD)) < 1`. For every smooth global solution with stress-free walls, `limsup
Nu_T ≤ 1 + C_K²G²/(4αD(1-η)²)`. -/
theorem perturbative (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (ha : 0 < c.α) (hη : c.η < 1) :
    Upper (c.nu (avg (flux c u))) c.perturbBound :=
  Proofs.perturbative c u hu ha hη

/-- Theorem 7, for all `μ, D, α > 0` and every period, without a smallness condition. Put `R = α/μ` and `d = |μ-D|/(κ₀μ)`. For every smooth global solution with
stress-free walls, `limsup Γ_T ≤ a + min(b^(4/3), b²/(2√a))` with `a = C_D D^(1/2) R^(1/8) G^(3/2)` and `b = A (3π)^(-1/4) D^(1/4) R^(1/8) d^(1/2) G^(5/4)`, and
`limsup Nu_T ≤ 1 + C_D R^(1/8) (G/D)^(1/2) + min(C_≠ R^(1/6) d^(2/3) (G/D)^(2/3), A²/(2√(3πC_D)) R^(3/16) d (G/D)^(3/4))`. -/
theorem general_transport (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (ha : 0 < c.α) :
    Upper (avg (flux c u)) c.fluxBound ∧ Upper (c.nu (avg (flux c u))) c.generalBound :=
  Proofs.general_transport c u hu ha

/-- Section 5.2, rational profile objectives, denominator identities,
weight floors and outward rounding. Modal positivity is separate. -/
theorem fixture_arithmetic :
    B1.Arithmetic ∧ B2.Arithmetic ∧ B3.Arithmetic ∧ B4.Arithmetic ∧ B5.Arithmetic :=
  Proofs.fixture_arithmetic

/-- Appendix B.4, the first benchmark is strictly below its rational test drive. -/
theorem first_drive :
    (B1.G:ℝ)^2 - (√(512/5))^2 = 9/625 ∧ 0 < √(512/5) / B1.G ∧
      √(512/5) / B1.G < 1 :=
  Proofs.first_drive

/-- Appendix B.4, conjugate interpolation on the values of a Hermitian form.
The two signed values are obtained by evaluating on a vector and its conjugate. -/
theorem conjugate_interpolation (R I t : ℝ) (hp : 0 ≤ R+I) (hm : 0 ≤ R-I)
    (ht : t ∈ Icc (-1:ℝ) 1) :
    R + t*I = (1+t)/2*(R+I) + (1-t)/2*(R-I) ∧ 0 ≤ R + t*I :=
  Proofs.conjugate_interpolation R I t hp hm ht

/-- Appendix B.3, strict determinant test with the explicit tail floor. -/
theorem tail_floor (A B C N Q : ℝ) (hA : 0 < A) (hB : 0 < B) (hd : C^2 < A*B) :
    0 < (A*B-C^2)/(A+B) ∧
      (A*B-C^2)/(A+B)*(N^2+Q^2) ≤ A*N^2 + B*Q^2 - 2*C*N*Q :=
  Proofs.tail_floor A B C N Q hA hB hd

/-- Appendix B.3, scalar form of the correction to the finite block. -/
theorem tail_absorption (L E T n q δ : ℝ) (hδ : 0 < δ)
    (hL : E^2/δ ≤ L) (hT : δ*q^2 ≤ T) :
    0 ≤ L*n^2 + 2*E*n*q + T :=
  Proofs.tail_absorption L E T n q δ hδ hL hT

/-- Section 5, benchmark B1: `μ = D = 0.001`, `α = 100`, `G = √(512/5)` and period `2π`. For every smooth global solution with stress-free walls, `limsup Nu_T ≤
1.441141`. -/
theorem benchmark_1 (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (hc : B1.At c (√(512/5))) : Upper (c.nu (avg (flux c u))) B1.ceiling :=
  Proofs.benchmark_1 c u hu hc

/-- Section 5, benchmark B2: `μ = D = 0.001`, `α = 10`, `G = 3.2` and period `2π`. For every smooth global solution with stress-free walls, `limsup Nu_T ≤
1.354599`. -/
theorem benchmark_2 (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (hc : B2.At c (16/5)) : Upper (c.nu (avg (flux c u))) B2.ceiling :=
  Proofs.benchmark_2 c u hu hc

/-- Section 5, benchmark B3: `μ = D = 0.001`, `α = 10`, `G = 10` and period `2π`. For every smooth global solution with stress-free walls, `limsup Nu_T ≤
16.847573`. -/
theorem benchmark_3 (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (hc : B3.At c (10)) : Upper (c.nu (avg (flux c u))) B3.ceiling :=
  Proofs.benchmark_3 c u hu hc

/-- Section 5, benchmark B4: `μ = D = 0.001`, `α = 1`, `G = 2` and period `2π`. For every smooth global solution with stress-free walls, `limsup Nu_T ≤
5.378240`. -/
theorem benchmark_4 (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (hc : B4.At c (2)) : Upper (c.nu (avg (flux c u))) B4.ceiling :=
  Proofs.benchmark_4 c u hu hc

/-- Section 5, benchmark B5: `μ = D = 0.001`, `α = 0.1`, `G = 2` and period `2π`. For every smooth global solution with stress-free walls, `limsup Nu_T ≤
8.253536`. -/
theorem benchmark_5 (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (hc : B5.At c (2)) : Upper (c.nu (avg (flux c u))) B5.ceiling :=
  Proofs.benchmark_5 c u hu hc

/-- Corollary 1, for `μ = D = 0.001`, `α = 10`, period `2π` and `0 < G ≤ 3.2`. For every smooth global solution with stress-free walls: if `G ≤ 2.85`, the
energy decays exponentially, the normalized transport tends to one, and `limsup Nu_T ≤ 1`. If `G > 2.85`, `limsup Nu_T ≤ 1 + ((G-2.85)/0.35)(3.2/G)(U_1-1)`,
where `U_1` is the fraction `B2.exactValue`. -/
theorem interpolate_transport (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (hc : B2.At c c.G) (hg : c.G ≤ 16/5) :
    (c.G ≤ 57/20 → Decay c u ∧ Upper (c.nu (avg (flux c u))) 1) ∧
    (57/20 < c.G → Upper (c.nu (avg (flux c u)))
      (1 + (c.G - 57/20)/(7/20) * ((16/5)/c.G) * ((B2.exactValue : ℝ) - 1))) :=
  Proofs.interpolate_of_blocks Proofs.blocks_B2 c u hu hc hg

/-- Slope and weight normalizations and excess costs. -/
theorem profile_integrals (c : Params) (P : Profile) (h : P.Valid) :
    (∫ x in (0:ℝ)..1, P.densitySlope c x) = -c.G ∧
    (∫ x in (0:ℝ)..1, P.pvSlope c x) = c.G ∧
    (∫ x in (0:ℝ)..1, P.weight x) = 1 ∧
    (∫ x in (0:ℝ)..1, (P.densitySlope c x)^2) = c.G^2 + cosCost P.a ∧
    (∫ x in (0:ℝ)..1, (P.pvSlope c x)^2) = c.G^2 + cosCost P.b :=
  Proofs.profile_integrals c P h

/-- Weighted variance used in the master estimate, with the finite-time error. Here `μ = D`. -/
theorem profile_variance (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (P : Profile) (h : P.Valid) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T > 0, P.γ * avg (P.variance c u) T ≤ P.γ*c.G^2/4 + C/T :=
  Proofs.profile_variance c u hu he P h

/-- Master inequality before dropping the non-zonal term. Here `μ = D`. -/
theorem master_window (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (P : Profile) (h : P.Valid) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T > 0,
      P.den c * avg (flux c u) T + avg (P.form c u) T ≤
        c.D * P.cost + P.γ*c.G^2/4 + C/T :=
  Proofs.master_window c u hu he P h

/-- The continuum estimate from a physical positivity certificate. Here `μ = D`. -/
theorem master_physical (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (P : Profile) (h : P.Valid)
    (hd : 0 < P.den c) (hp : P.Positive c) :
    Upper (c.nu (avg (flux c u))) (P.objective c) :=
  Proofs.master_physical c u hu he P h hd hp

/-- Finite sine-block positivity at every cutoff implies physical positivity. Here `μ = D`. -/
theorem master_extension (c : Params) (he : c.μ = c.D)
    (P : Profile) (h : P.Valid) (hp : P.BlocksPositive c) : P.Positive c :=
  Proofs.master_extension c he P h hp

/-- The continuum estimate from finite sine-block positivity at all cutoffs. Here `μ = D`. -/
theorem master_blocks (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (P : Profile) (h : P.Valid)
    (hd : 0 < P.den c) (hp : P.BlocksPositive c) :
    Upper (c.nu (avg (flux c u))) (P.objective c) :=
  Proofs.master_blocks c u hu he P h hd hp

/-- Section 5.2. The archived profiles have admissible harmonics and a
positive variance floor, also after changing the drive. -/
theorem fixture_valid (f : Fixture) (hf : f ∈ [B1, B2, B3, B4, B5]) (s : ℝ) :
    (f.profile s).Valid ∧ 0 < (f.floor:ℝ) ∧
      ∀ x ∈ Icc (0:ℝ) 1, (f.floor:ℝ) ≤ (f.profile s).weight x :=
  Proofs.fixture_valid f hf s

/-- Appendix B.4. Scaling both slopes and the flux multiplier preserves
the exact objective in the normalization used by the five certificates. -/
theorem scaled_objective (f : Fixture) (hf : f.Arithmetic) (c : Params) (s : ℝ)
    (hs : 0 < s) (hc : f.At c (s*(f.G:ℝ))) :
    (f.profile s).den c = c.G ∧ (f.profile s).objective c = (f.exactValue:ℝ) :=
  Proofs.scaled_objective f hf c s hs hc

/-- Appendix B.4. For the lower drive the form is a convex combination
of the original form evaluated on a vector and on its conjugate. -/
theorem block_transfer (f : Fixture) (c₀ c : Params) (s : ℝ)
    (h₀ : f.At c₀ f.G) (hc : f.At c (s*(f.G:ℝ))) (hs : s ∈ Ioc (0:ℝ) 1)
    (hp : (f.profile 1).BlocksPositive c₀) : (f.profile s).BlocksPositive c :=
  Proofs.block_transfer f c₀ c s h₀ hc hs hp

/-- Section 5.2. From positivity at the archived test drive to the
continuum ceiling at every lower positive drive. -/
theorem fixture_reduction (f : Fixture) (hf : f ∈ [B1, B2, B3, B4, B5])
    (hp : ∀ c₀ : Params, f.At c₀ f.G → (f.profile 1).BlocksPositive c₀)
    (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (hc : f.At c c.G) (hG : c.G ≤ (f.G:ℝ)) :
    Upper (c.nu (avg (flux c u))) f.exactValue :=
  Proofs.apply_fixture Proofs.master_blocks f hf hp c u hu hc hG

/-- Section 5.2 and Appendix B. Nonnegative finite blocks for the rational B1 test drive. -/
theorem blocks_B1 (c : Params) (hc : B1.At c B1.G) :
    (B1.profile 1).BlocksPositive c :=
  Proofs.blocks_B1 c hc

/-- Section 5.2 and Appendix B. Nonnegative finite blocks for the B2 test drive. -/
theorem blocks_B2 (c : Params) (hc : B2.At c B2.G) :
    (B2.profile 1).BlocksPositive c :=
  Proofs.blocks_B2 c hc

/-- Section 5.2 and Appendix B. Nonnegative finite blocks for the B3 test drive. -/
theorem blocks_B3 (c : Params) (hc : B3.At c B3.G) :
    (B3.profile 1).BlocksPositive c :=
  Proofs.blocks_B3 c hc

/-- Section 5.2 and Appendix B. Nonnegative finite blocks for the B4 test drive. -/
theorem blocks_B4 (c : Params) (hc : B4.At c B4.G) :
    (B4.profile 1).BlocksPositive c :=
  Proofs.blocks_B4 c hc

/-- Section 5.2 and Appendix B. Nonnegative finite blocks for the B5 test drive. -/
theorem blocks_B5 (c : Params) (hc : B5.At c B5.G) :
    (B5.profile 1).BlocksPositive c :=
  Proofs.blocks_B5 c hc

/-- Appendix B.1. The reflection terms do not enlarge the cosine bandwidth. -/
theorem cosine_band (a : Harmonics) (d i j : ℕ) (ha : ∀ e ∈ a, e.1 ≤ d)
    (h : i+d < j ∨ j+d < i) : cosEntry a i j = 0 :=
  Proofs.cosine_band a d i j ha h

/-- Appendix B.3. Tail bound in density and potential-vorticity coordinates. -/
theorem tail_coercivity (P : Profile) (c : Params) (hP : P.Valid)
    (k s t : ℝ) (hk : 0 < k) (hs : 0 < s) (ht : 0 ≤ t) (hpos : P.TailTest c s t)
    (J N : ℕ) (n q : ℕ → ℂ)
    (hspec : ∀ i : ℕ, J ≤ i → i < N →
      s ≤ spectrum (i+1) k ∧ k / spectrum (i+1) k ≤ t) :
    0 < P.tailMargin c s t ∧
    P.tailMargin c s t * modeMass N (high J n) (high J q) ≤
      P.block c k N (high J n) (high J q) :=
  Proofs.tail_coercivity P c hP k s t hk hs ht hpos J N n q hspec

/-- Appendix B.3. It suffices to retain the low modes and their d neighbours. -/
theorem radial_extension (P : Profile) (c : Params) (hP : P.Valid)
    (k : ℝ) (hk : 0 < k) (J d : ℕ) (hband : P.Band d) (hcheck : P.LowTest c k J d)
    (N : ℕ) (n q : ℕ → ℂ) : 0 ≤ P.block c k N n q :=
  Proofs.radial_extension P c hP k hk J d hband hcheck N n q

/-- Appendix B.3. Reduction of the full integer lattice to finite matrix tests. -/
theorem poloidal_extension (P : Profile) (c : Params) (hP : P.Valid) (hL : c.Ly = 2*π)
    (J K d : ℕ) (hcheck : P.FiniteTests c J K d) : P.BlocksPositive c :=
  Proofs.poloidal_extension P c hP hL J K d hcheck

/-- Appendix B.5. The full cutoff-64 route for B1 at the rational upper drive. -/
theorem finite_B1 (c : Params) (hc : B1.At c B1.G) :
    (B1.profile 1).FiniteTests c 32 64 8 :=
  Proofs.finite_B1 c hc

/-- Appendix B.5. The full cutoff-64 route for B2. -/
theorem finite_B2 (c : Params) (hc : B2.At c B2.G) :
    (B2.profile 1).FiniteTests c 32 64 8 :=
  Proofs.finite_B2 c hc

/-- Appendix B.5. The full cutoff-64 route for B3. -/
theorem finite_B3 (c : Params) (hc : B3.At c B3.G) :
    (B3.profile 1).FiniteTests c 32 64 8 :=
  Proofs.finite_B3 c hc

/-- Appendix B.5. The full cutoff-64 route for B4. -/
theorem finite_B4 (c : Params) (hc : B4.At c B4.G) :
    (B4.profile 1).FiniteTests c 32 64 8 :=
  Proofs.finite_B4 c hc

/-- Appendix B.5. The full cutoff-64 route for B5. -/
theorem finite_B5 (c : Params) (hc : B5.At c B5.G) :
    (B5.profile 1).FiniteTests c 64 64 16 :=
  Proofs.finite_B5 c hc

/-- Theorem 8, the spectral gap, for `μ = D`, `α > 0` and `0 < r < 1`. The threshold `G_E(r)` is positive. For each `m ≥ 1` the mode thresholds increase
strictly with the radial index, and their squares are at least `4(1-r)rD²s³`. Constants `δ` and `K₀` of a spectral gap exist. -/
theorem onset_spectrum (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
    0 < Onset.critical c r ∧
    (∀ m : ℕ, 1 ≤ m → StrictMono (fun i : ℕ => Onset.modeDrive c r (i+1) m)) ∧
    (∀ j m : ℕ, 1 ≤ j → 1 ≤ m →
      4*(1-r)*r*c.D^2*spectrum j (wave c m)^3 ≤ Onset.modeDrive c r j m ^ 2) ∧
    ∃ δ K₀, Onset.Gap c r δ K₀ :=
  Proofs.onset_spectrum c he ha r hr

/-- Theorem 8, the constants, for `μ = D`, `α > 0`, `0 < r < 1` and constants `δ`, `K₀` of a spectral gap. Then `0 < σ ≤ 1`, `κ > 0`, `K_8 > 0` and `Δ_0 > 0`.
-/
theorem onset_constants (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (δ K₀ : ℝ) (gap : Onset.Gap c r δ K₀) :
    Onset.sigma c r ∈ Ioc (0:ℝ) 1 ∧ 0 < Onset.kappa c r δ ∧
    0 < Onset.K8 c r δ K₀ ∧ 0 < Onset.radius c r δ K₀ :=
  Proofs.onset_constants c he ha r hr δ K₀ gap

/-- A.9. Exact scaled form, with the first diagonal reflection and each pair once. -/
theorem onset_split (c : Params) (r h η k : ℝ) (hh : 0 < h) (N : ℕ) (n φ : ℕ → ℂ) :
    h * (Onset.profile c r h η).block c k N n (Onset.pv k n φ) =
      (∑ i ∈ Finset.range N, Onset.diagonal c r h η k n φ i) +
      ∑ i ∈ Finset.range (N-2), Onset.edge r η k n φ i :=
  Proofs.onset_split c r h η k hh N n φ

/-- A.9. Small root and exact profile normalization on the closed upper endpoint. Here `μ = D` and `α > 0`. -/
theorem onset_profile (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (δ K₀ : ℝ) (gap : Onset.Gap c r δ K₀)
    (h : ℝ) (hh : h ∈ Ioc (0:ℝ) (Onset.radius c r δ K₀))
    (hg : c.G = Onset.critical c r + h) :
    let η := Onset.root (Onset.K8 c r δ K₀) h
    let P := Onset.profile c r h η
    0 < η ∧ η ≤ 4*h ∧ η-2*h = Onset.K8 c r δ K₀ * η^2 ∧
    P.Valid ∧ P.den c = 1 ∧ P.cost = η^2/(2*h) ∧
    P.objective c = 1 + η^2/(2*c.G*h) :=
  Proofs.onset_profile c he ha r hr δ K₀ gap h hh hg

/-- Theorem 8, positivity on finite sine sums. Let `μ = D`, `α > 0`, `0 < r < 1`, let `δ`, `K₀` be constants of a spectral gap, and let `0 < h ≤ Δ_0` and `G =
G_E(r) + h`. For the profile of the theorem, `Q_k ≥ 0` for every `k = 2πm/Ly`, `m ≥ 1`, on all finite sine sums. -/
theorem onset_blocks (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (δ K₀ : ℝ) (gap : Onset.Gap c r δ K₀)
    (h : ℝ) (hh : h ∈ Ioc (0:ℝ) (Onset.radius c r δ K₀))
    (hg : c.G = Onset.critical c r + h) :
    let η := Onset.root (Onset.K8 c r δ K₀) h
    (Onset.profile c r h η).BlocksPositive c :=
  Proofs.onset_blocks c he ha r hr δ K₀ gap h hh hg

/-- The stress-free weak derivative and trace conditions give the spectral domain. -/
theorem onset_sine_domain (k : ℝ) (θ Φ : ℝ → ℂ) (hw : Onset.StressFree θ Φ) :
    Onset.Domain k (Onset.sineCoeff θ) (Onset.sineCoeff Φ) :=
  Proofs.onset_sine_domain k θ Φ hw

/-- Theorem 8. Absolute summability, convergence of the original finite forms and nonnegativity on the entire weighted sine domain. Here `μ = D` and `α > 0`. -/
theorem onset_domain (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (δ K₀ : ℝ) (gap : Onset.Gap c r δ K₀)
    (h : ℝ) (hh : h ∈ Ioc (0:ℝ) (Onset.radius c r δ K₀))
    (hg : c.G = Onset.critical c r + h)
    (m : ℕ) (hm : 1 ≤ m) (n φ : ℕ → ℂ) (hw : Onset.Domain (wave c m) n φ) :
    let η := Onset.root (Onset.K8 c r δ K₀) h
    let k := wave c m
    Summable (Onset.diagonal c r h η k n φ) ∧ Summable (Onset.edge r η k n φ) ∧
    Tendsto (fun N => (Onset.profile c r h η).block c k N n (Onset.pv k n φ))
      atTop (𝓝 (Onset.value c r h η k n φ)) ∧
    0 ≤ Onset.value c r h η k n φ :=
  Proofs.onset_domain c he ha r hr δ K₀ gap h hh hg m hm n φ hw

/-- Theorem 8, positivity on the form domain. Let `μ = D`, `α > 0`, `0 < r < 1`, let `δ`, `K₀` be constants of a spectral gap, and let `0 < h ≤ Δ_0` and `G =
G_E(r) + h`. For the profile of the theorem and every `k = 2πm/Ly`, `m ≥ 1`, `Q_k ≥ 0` for all `θ ∈ H¹₀(0,1)` and `Φ ∈ H³(0,1) ∩ H¹₀(0,1)` with `Φ''(0) = Φ''(1)
= 0`. -/
theorem onset_sobolev (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (δ K₀ : ℝ) (gap : Onset.Gap c r δ K₀)
    (h : ℝ) (hh : h ∈ Ioc (0:ℝ) (Onset.radius c r δ K₀))
    (hg : c.G = Onset.critical c r + h)
    (m : ℕ) (hm : 1 ≤ m) (θ Φ : ℝ → ℂ) (hw : Onset.StressFree θ Φ) :
    let η := Onset.root (Onset.K8 c r δ K₀) h
    0 ≤ Onset.value c r h η (wave c m) (Onset.sineCoeff θ) (Onset.sineCoeff Φ) :=
  Proofs.onset_sobolev c he ha r hr δ K₀ gap h hh hg m hm θ Φ hw

/-- Theorem 8, the bound. Let `μ = D`, `α > 0`, `0 < r < 1`, let `δ`, `K₀` be constants of a spectral gap, and let `0 < h ≤ Δ_0` and `G = G_E(r) + h`. For every
smooth global solution with stress-free walls, `limsup Nu_T ≤ 1 + η²/(2Gh)` with `η = (1 - √(1-8K_8h))/(2K_8)`. -/
theorem onset_transport (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (δ K₀ : ℝ) (gap : Onset.Gap c r δ K₀)
    (h : ℝ) (hh : h ∈ Ioc (0:ℝ) (Onset.radius c r δ K₀))
    (hg : c.G = Onset.critical c r + h)
    (u : Fields) (hu : Solution c u .stressFree) :
    let η := Onset.root (Onset.K8 c r δ K₀) h
    Upper (c.nu (avg (flux c u))) (1 + η^2/(2*c.G*h)) :=
  Proofs.onset_transport c he ha r hr δ K₀ gap h hh hg u hu

/-- Theorem 8, the expansion. Let `μ = D`, `α > 0`, `0 < r < 1`, let `δ`, `K₀` be constants of a spectral gap, `0 < h ≤ Δ_0` and `G = G_E(r) + h`. The bound `1
+ η²/(2Gh)` differs from `1 + 2h/G + 8K_8h²/G` by at most `(320K_8²/G_E(r)) h³`. -/
theorem onset_expansion (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (δ K₀ : ℝ) (gap : Onset.Gap c r δ K₀)
    (h : ℝ) (hh : h ∈ Ioc (0:ℝ) (Onset.radius c r δ K₀)) :
    let K := Onset.K8 c r δ K₀
    let G := Onset.critical c r + h
    |(1 + Onset.root K h ^ 2/(2*G*h)) - (1 + 2*h/G + 8*K/G*h^2)| ≤
      (320*K^2/Onset.critical c r)*h^3 :=
  Proofs.onset_expansion c he ha r hr δ K₀ gap h hh

/-- A.9. The high-ratio upper orders for all admissible choices of the gap. -/
theorem onset_width (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : Params, c.μ = c.D → 1 ≤ c.R →
      ∀ δ K₀, Onset.Gap c r δ K₀ →
        Onset.sigma c r ≤ C/c.R ∧ Onset.kappa c r δ ≤ C/c.R ∧
        Onset.radius c r δ K₀ ≤ C*c.D/c.R :=
  Proofs.onset_width r hr

open MeasureTheory

/-- Theorem 2, the constant `B(α,ν)`, for `α > 0` and `ν = D`. It is positive, it is the maximum of `d_1(k)` over all integers `k ≥ 1`, and it is at most
`1/(4(1+π²)α)`. -/
theorem weight_maximum (c : Params) (ha : 0 < c.α) :
    0 < Weight.B c ∧
    IsGreatest ((fun k : ℕ => Weight.d c 1 k) '' Ici 1) (Weight.B c) ∧
    Weight.B c ≤ 1/(4*(1+π^2)*c.α) :=
  Proofs.weight_maximum c ha

/-- Theorem 2, the envelope, for `α > 0` and `ν = D`. For all integers `j, k ≥ 1`, `d_j(k)/B(α,ν) ≤ D_j`. -/
theorem weight_envelope (c : Params) (ha : 0 < c.α)
    (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    Weight.d c j k / Weight.B c ≤ Weight.envelope j :=
  Proofs.weight_envelope c ha j k hj hk

/-- Lemma 1 and A.3. The weighted PV variance estimate for an arbitrary essentially bounded positive weight of unit integral. Here `μ = D`. -/
theorem weighted_variance (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (p : ℝ → ℝ) (hp : Weight.Admissible p) :
    let q := fluct c (u.ζ-u.n)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T > 0, avg (mean c (radialWeight p (q*q))) T ≤ c.G^2/4 + C/T :=
  Proofs.weighted_variance c u hu he p hp

/-- Theorem 2, for `μ = D = ν`, `α > 0` and period `2π`. Let `p` be an admissible weight and `0 < f < 1` with `f M_p - diag(D_j) ≥ 0`. For every smooth global
solution with stress-free walls, `limsup Γ_T ≤ f G³B/4 ≤ f G³/(16(1+π²)α)` and `limsup (Nu_T - 1) ≤ f G²B/(4ν)`. -/
theorem weighted_pv (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) (hL : c.Ly = 2*π)
    (p : ℝ → ℝ) (hp : Weight.Admissible p) (f : ℝ) (hf : f ∈ Ioo (0:ℝ) 1)
    (hd : Weight.Dominates p f Weight.envelope) :
    Upper (avg (flux c u)) (f*c.G^3*Weight.B c/4) ∧
      f*c.G^3*Weight.B c/4 ≤ f*c.G^3/(16*(1+π^2)*c.α) ∧
      Upper (fun T => c.nu (avg (flux c u)) T - 1) (f*c.G^2*Weight.B c/(4*c.D)) :=
  Proofs.weighted_pv c u hu he ha hL p hp f hf hd

/-- Theorem 2, the cosine weights. For every `n` the weight `1 - Σ_(r=1)^n 2/(4r²-1) cos(2rπx)` is admissible, and its minimum on `[0,1]` is `1/(2n+1)`. This is
`1/3` for `n = 1` and `1/17` for `n = 8`. -/
theorem weight_minima (n : ℕ) :
    Weight.Admissible (Weight.cosine n) ∧
      IsLeast (Weight.cosine n '' Icc (0:ℝ) 1) (1/(2*(n:ℝ)+1)) :=
  Proofs.weight_minima n

/-- Theorem 2(1). The weight with one cosine satisfies `f M_p - diag(D_j) ≥ 0` with `f = 17/20`. -/
theorem weight_one :
    Weight.Dominates (Weight.cosine 1) (17/20) Weight.envelope :=
  Proofs.weight_one

/-- Theorem 2(2). The weight with eight cosines satisfies `f M_p - diag(D_j) ≥ 0` with `f = 8283/10000`. -/
theorem weight_eight :
    Weight.Dominates (Weight.cosine 8) (8283/10000) Weight.envelope :=
  Proofs.weight_eight

/-- Theorem 2(1) and (2), for `μ = D = ν`, `α > 0` and period `2π`. For every smooth global solution with stress-free walls, both for `f = 17/20` and for `f =
8283/10000`, `limsup Γ_T ≤ f G³B/4 ≤ f G³/(16(1+π²)α)` and `limsup (Nu_T - 1) ≤ f G²B/(4ν)`. -/
theorem weight_cosines (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) (hL : c.Ly = 2*π) :
    ∀ f ∈ ([17/20,8283/10000] : List ℝ),
      Upper (avg (flux c u)) (f*c.G^3*Weight.B c/4) ∧
      f*c.G^3*Weight.B c/4 ≤ f*c.G^3/(16*(1+π^2)*c.α) ∧
      Upper (fun T => c.nu (avg (flux c u)) T - 1) (f*c.G^2*Weight.B c/(4*c.D)) :=
  Proofs.pv_from_cosines Proofs.weight_one Proofs.weight_eight c u hu he ha hL

/-- The first radial mode gives a necessary lower bound on any factor. -/
theorem weight_necessary (p : ℝ → ℝ) (hp : Weight.Admissible p) (f : ℝ)
    (hd : Weight.Dominates p f Weight.envelope) : 8/π^2 ≤ f :=
  Proofs.weight_necessary p hp f hd

/-- The high-frequency asymptotic is independent of the fixed radial index. -/
theorem weight_frequency (c : Params) (j : ℕ) (hj : 1 ≤ j) :
    Tendsto (fun k => c.D*k^4*Weight.d c j k) atTop (𝓝 1) :=
  Proofs.weight_frequency c j hj

/-- Theorem 3, the maximizer, for `α > 0` and `ν = D`. The number `t_* = 2c₀/(c₁ + √(c₁² + 12νc₀))` is positive, and it is the only maximizer of `√t/m(t)` on `t
≥ 0`. -/
theorem kinetic_maximum (c : Params) (ha : 0 < c.α) :
    0 < Weight.maximumAt c ∧ ∀ t ≥ 0, t ≠ Weight.maximumAt c →
      Weight.factor c t < Weight.factor c (Weight.maximumAt c) :=
  Proofs.kinetic_maximum c ha

/-- Theorem 3, for `μ = D = ν`, `α > 0` and every period. For every smooth global solution with stress-free walls, `limsup Γ_T ≤ (αG²/8) √t_*/m(t_*) ≤
min(9αG²/(128√3 π³ν), G²/(16√(1+π²)))`. -/
theorem kinetic_bound (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) :
    let C := c.α*c.G^2/8 * Weight.factor c (Weight.maximumAt c)
    Upper (avg (flux c u)) C ∧
    C ≤ min (9*c.α*c.G^2/(128*√3*π^3*c.D)) (c.G^2/(16*√(1+π^2))) :=
  Proofs.kinetic_bound c u hu he ha

/-- Theorem 3, the weighted estimate, for `μ = D = ν`, `α > 0` and every period. Let `p` be an admissible weight, `c_φ > 0` and `γ ≥ 0` with `γ M_p -
diag(e_j(k)) ≥ 0` for every `k = 2πm/Ly`, `m ≥ 1`. For every smooth global solution with stress-free walls, `limsup Γ_T ≤ γG²/4`. -/
theorem kinetic_weight (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) (p : ℝ → ℝ) (hp : Weight.Admissible p)
    (β γ : ℝ) (hb : 0 < β) (hg : 0 ≤ γ)
    (hd : ∀ m : ℕ, 1 ≤ m → Weight.Dominates p γ (Weight.price c β (wave c m))) :
    Upper (avg (flux c u)) (γ*c.G^2/4) :=
  Proofs.kinetic_weight c u hu he ha p hp β γ hb hg hd

/-- Theorem 3(1), for `α > 0`. Drop the viscous term in `e_j(k)` and put `u = √(1+π²)`, `c_φ = u/α`. Let `p` be an
admissible weight and `γ ≥ 0`. For each `j ≥ 1`, `e_j(k)` tends to `1/(4u)` as `k → ∞`. If
`γ M_p - diag(e_j(k)) ≥ 0` for every `k = 2πm/Ly`, `m ≥ 1`, then `γ p ≥ 1/(4u)` almost everywhere, and `γ > 1/(4u)`
unless `p = 1` almost everywhere. -/
theorem kinetic_obstruction (c : Params) (ha : 0 < c.α) (p : ℝ → ℝ) (hp : Weight.Admissible p)
    (γ : ℝ) (hg : 0 ≤ γ) :
    let u := √(1+π^2)
    let β := u/c.α
    (∀ j : ℕ, 1 ≤ j → Tendsto (fun k => Weight.thinPrice c β k j) atTop (𝓝 (1/(4*u)))) ∧
    ((∀ m : ℕ, 1 ≤ m → Weight.Dominates p γ (Weight.thinPrice c β (wave c m))) →
      (∀ᵐ x ∂MeasureTheory.volume.restrict (Icc (0:ℝ) 1), 1/(4*u) ≤ γ*p x) ∧
      (¬ (∀ᵐ x ∂MeasureTheory.volume.restrict (Icc (0:ℝ) 1), p x = 1) → 1/(4*u) < γ)) :=
  Proofs.kinetic_obstruction c ha p hp γ hg

/-- Theorem 3(2), for `α > 0`, `ν = D` and every real `k > 0`, with `c_φ = π/(√3 α)`. Then `e_1(k) ≤ e_1^* = 3√3 α/(32π³ν)`, and for `j ≥ 2`, `e_j(k)/e_1^* ≤
2/(3j²-1) < 10/(1+9j²) < D_j`. -/
theorem kinetic_envelope (c : Params) (ha : 0 < c.α) (k : ℝ) (hk : 0 < k) :
    let e := Weight.price c (π/(√3*c.α)) k
    e 1 ≤ Weight.kineticCost c ∧ ∀ j : ℕ, 2 ≤ j →
      e j / Weight.kineticCost c ≤ 2/(3*(j:ℝ)^2-1) ∧
      2/(3*(j:ℝ)^2-1) < 10/(1+9*(j:ℝ)^2) ∧ 10/(1+9*(j:ℝ)^2) < Weight.envelope j :=
  Proofs.kinetic_envelope c ha k hk

/-- Theorem 3(2) and the remark after it, for `μ = D = ν`, `α > 0` and every period. For every smooth global solution with stress-free walls, `limsup Γ_T ≤
153αG²/(2560√3 π³ν)` and `limsup Γ_T ≤ (8283/10000) · 9αG²/(128√3 π³ν)`. -/
theorem kinetic_cosines (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) :
    Upper (avg (flux c u)) (153*c.α*c.G^2/(2560*√3*π^3*c.D)) ∧
    Upper (avg (flux c u)) ((8283/10000)*9*c.α*c.G^2/(128*√3*π^3*c.D)) :=
  Proofs.kinetic_from_cosines Proofs.weight_one Proofs.weight_eight c u hu he ha

/-- A different multiplier at the specified shorter period improves the
viscosity-independent comparison even with constant weight. -/
theorem kinetic_short (c : Params) (ha : 0 < c.α) (hl : c.Ly = π / √(1+π^2)) :
    let u := √(1+π^2)
    1/(5*u) < 1/(4*u) ∧ ∀ m : ℕ, 1 ≤ m →
      Weight.Dominates (fun _ => 1) (1/(5*u)) (Weight.thinPrice c (2*u/c.α) (wave c m)) :=
  Proofs.kinetic_short c ha hl

/-- Theorem 3 remark. For `μ = D = 0.001`, `α = 0.1` and `G = 2`, the upper limit of the normalized transport is strictly below 33.5 at every period. -/
theorem kinetic_example (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (hg : c.G = 2) (ha : c.α = 1/10) (hd : c.D = 1/1000) :
    limsup (c.nu (avg (flux c u))) atTop < 67/2 :=
  Proofs.kinetic_example c u hu he hg ha hd

/-- Appendix A.3. Both charged rational blocks are strictly positive. -/
theorem weight_eight_blocks (par : ℕ) (hp : par < 2) (v : ℕ → ℂ)
    (hv : ∃ i < 20, v i ≠ 0) : 0 < Weight.charged par v :=
  Proofs.weight_eight_blocks par hp v hv

/-- Appendix A.3. The entire tail retains the stated positive constant
after charging even the couplings across the cutoff. -/
theorem weight_eight_tail (i N : ℕ) (hi : 40 ≤ i) :
    0 < (726987/15130000:ℝ) ∧
    726987/15130000 ≤ 8283/10000*(1 - ∑ j ∈ Finset.range N, |cosEntry Weight.eightTerms i j|) -
      Weight.envelope (i+1) :=
  Proofs.weight_eight_tail i N hi

/-- The printed reductions in percent follow from the two factors. -/
theorem weight_percentages :
    (1-17/20:ℚ) = 15/100 ∧ (1-8283/10000:ℚ) = 1717/10000 ∧
      (2545/100000:ℚ) < 1-(8283/10000)/(17/20) ∧
      (1-(8283/10000)/(17/20):ℚ) < 2555/100000 :=
  Proofs.weight_percentages

/-- The unweighted estimate attains the lower limit of the price in
the viscosity-independent auxiliary comparison. -/
theorem kinetic_attained (c : Params) (ha : 0 < c.α) :
    let u := √(1+π^2)
    ∀ k : ℝ, 0 < k →
      Weight.Dominates (fun _ => 1) (1/(4*u)) (Weight.thinPrice c (u/c.α) k) :=
  Proofs.kinetic_attained c ha

/-- The infimum in the onset estimate can also be controlled by its
large-spectrum limit. -/
theorem onset_chi_limit (c : Params) (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
    Tendsto (Onset.chi c r) atTop (𝓝 (1-r)) :=
  Proofs.onset_chi_limit c r hr

/-- Section 5.1. Each positive poloidal mode contributes twice to the
smooth non-zonal form. Its value is the limit of the finite sine blocks. -/
theorem smooth_modal_identity (c : Params) (u : Fields) (hu : SpatialTest c u)
    (P : Profile) (h : P.Valid) (t : ℝ) (ht : 0 ≤ t) :
    let coeff := fun (f : Field) (m : ℕ) => Onset.sineCoeff (fun x =>
      fourierCoeffOn c.period_pos (fun y => (f t x y : ℂ)) ((m:ℤ)+1))
    ∃ Q : ℕ → ℝ, (∀ m : ℕ,
      Tendsto (fun N => P.block c (wave c (m+1)) N (coeff u.n m) (coeff (u.ζ-u.n) m))
        atTop (𝓝 (Q m))) ∧ HasSum (fun m => 2*Q m) (P.form c u t) :=
  Proofs.smooth_modal_identity c u hu P h t ht

/-- Appendix A.2. The two linearized amplitude equations are singular exactly at the roots of the characteristic polynomial. Here `μ = D` and `α > 0`. -/
theorem linear_characteristic (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (s k : ℝ) (z : ℂ) :
    Neutral.Eigen c s k z ↔ Neutral.characteristic c s k z = 0 :=
  Proofs.linear_characteristic c he ha s k z

/-- The neutral frequency, neutral drive and unstable side of each mode. Here `μ = D` and `α > 0`. -/
theorem linear_neutral (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (s k : ℝ) (hs : 0 < s) (hk : 0 < k) :
    (∀ ω : ℝ, Neutral.Eigen c s k (Complex.I*(ω:ℂ)) ↔
      c.G = modeLinear c s k ∧ ω = Neutral.frequency c s k) ∧
    ((∃ z : ℂ, Neutral.Eigen c s k z ∧ 0 < z.re) ↔ modeLinear c s k < c.G) :=
  Proofs.linear_neutral c he ha s k hs hk

/-- Section 3, the neutral curve, for `μ = D` and `α > 0`. The linear threshold `G_L` is positive, and a mode with radial index one attains the infimum. At `G =
G_L` some mode has a purely imaginary eigenvalue. A mode with an eigenvalue of positive real part exists if and only if `G > G_L`. -/
theorem linear_threshold (c : Params) (he : c.μ = c.D) (ha : 0 < c.α) :
    0 < Neutral.linear c ∧ (∃ m, Neutral.Minimum c (modeLinear c) 1 m) ∧
    (c.G = Neutral.linear c → ∃ m : ℕ, 1 ≤ m ∧ ∃ ω : ℝ,
      Neutral.Eigen c (spectrum 1 (wave c m)) (wave c m) (Complex.I*(ω:ℂ))) ∧
    ((∃ j m : ℕ, 1 ≤ j ∧ 1 ≤ m ∧ ∃ z : ℂ,
      Neutral.Eigen c (spectrum j (wave c m)) (wave c m) z ∧ 0 < z.re) ↔
      Neutral.linear c < c.G) :=
  Proofs.linear_threshold c he ha

/-- Large-ratio limits of the actual lattice infima at any fixed period. Each ratio uses the same coupling and diffusivity for both thresholds. Here `μ = D`. -/
theorem adiabatic_limits (c : Params) (he : c.μ = c.D) (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
    0 < threshold c Neutral.lead ∧
    Tendsto (fun R => Neutral.linear (Neutral.atRatio c R) / √(R*c.D*c.D)) atTop
      (𝓝 (threshold c Neutral.lead)) ∧
    Tendsto (fun R => Neutral.energy (Neutral.atRatio c R) r / √(R*c.D*c.D)) atTop
      (𝓝 (threshold c (Neutral.coupled r))) ∧
    Tendsto (fun R => Neutral.energy (Neutral.atRatio c R) r / Neutral.linear (Neutral.atRatio c R))
      atTop (𝓝 (threshold c (Neutral.coupled r) / threshold c Neutral.lead)) :=
  Proofs.adiabatic_limits c he r hr

/-- Theorem 1(1), first consequence, at period `2π` in the limit `R → ∞`. The weight `r = (π²+3)/(2(π²+4))` lies in `(0,1)`. The limits of the linear and of the
nonlinear mode thresholds over `√(αν)` have the same unique minimizer, `j = 1` and `k = 2`, and the same minimum `(5+π²)^(3/2)/2`. -/
theorem matching_lattice (c : Params) (hL : c.Ly = 2*π) :
    let r := Neutral.matching (π^2+4)
    r ∈ Ioo (0:ℝ) 1 ∧
    Neutral.UniqueMin c Neutral.lead 1 2 ∧
    Neutral.UniqueMin c (Neutral.coupled r) 1 2 ∧
    threshold c Neutral.lead = (5+π^2)*√(5+π^2)/2 ∧
    threshold c (Neutral.coupled r) = threshold c Neutral.lead :=
  Proofs.matching_lattice c hL

/-- Theorem 1(1), first consequence, for `μ = D = ν` at period `2π`. As `R = α/ν → ∞` with `ν` fixed, `G_L/√(αν)` tends to `(5+π²)^(3/2)/2`. For the weight `r =
(π²+3)/(2(π²+4))` the ratio `G_NL(R;r)/G_L(R)` tends to one. -/
theorem matching_limit (c : Params) (he : c.μ = c.D) (hL : c.Ly = 2*π) :
    let r := Neutral.matching (π^2+4)
    Tendsto (fun R => Neutral.linear (Neutral.atRatio c R) / √(R*c.D*c.D))
      atTop (𝓝 ((5+π^2)*√(5+π^2)/2)) ∧
    Tendsto (fun R => Neutral.energy (Neutral.atRatio c R) r / Neutral.linear (Neutral.atRatio c R))
      atTop (𝓝 1) :=
  Proofs.matching_limit c he hL

/-- The remark after Theorem 8. The common minimizing mode persists for all sufficiently large ratios and gives the exact finite-ratio gap. Here `μ = D` and the
period is `2π`. -/
theorem matching_separation (c : Params) (he : c.μ = c.D) (hL : c.Ly = 2*π) :
    let s := π^2+4
    let r := Neutral.matching s
    ∀ᶠ R : ℝ in atTop,
      let C := Neutral.atRatio c R
      Neutral.UniqueMin C (modeLinear C) 1 2 ∧
      Neutral.UniqueMin C (modeNL C r) 1 2 ∧
      Neutral.linear C/Neutral.energy C r = 1 + 2*s^2/((1+s)*R) ∧
      Neutral.linear C-Neutral.energy C r =
        s^2*√(1+s)/√R*c.D*√(1+s^2/((1+s)*R)) :=
  Proofs.matching_separation c he hL

/-- The scaled small-ratio lower bound for each linear mode. Here `μ = D` and `α > 0`. -/
theorem small_linear_mode (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (s k : ℝ) (hs : 0 < s) (hk : 0 < k) :
    Neutral.small s k ≤ c.α/c.D^2*modeLinear c s k :=
  Proofs.small_linear_mode c he ha s k hs hk

/-- At period 2π the limiting minimum is at radial and poloidal indices one. Here `μ = D`. -/
theorem small_linear_limit (c : Params) (he : c.μ = c.D) (hL : c.Ly = 2*π) :
    Neutral.UniqueMin c Neutral.small 1 1 ∧
    Tendsto (fun R => R/c.D * Neutral.linear (Neutral.atRatio c R))
      (𝓝[>] 0) (𝓝 (2*(1+π^2)^3)) :=
  Proofs.small_linear_limit c he hL

/-- Theorem 1(2), the limit of this family of tests, for `μ = D` at period `2π`. The constant `scalarLimit`, about `0.9595`, lies in `(0,1)`. For each `ξ > 0`
there is `δ > 0` such that for `0 < R < δ` and every `ε > 0` the inequality of part (2) forces `G ≤ (scalarLimit + ξ) G_L`. -/
theorem scalar_obstruction :
    Neutral.scalarLimit ∈ Ioo (0:ℝ) 1 ∧
    ∀ ξ : ℝ, 0 < ξ → ∃ δ : ℝ, 0 < δ ∧ ∀ c : Params, c.μ = c.D → c.Ly = 2*π →
      c.R ∈ Ioo (0:ℝ) δ → ∀ ε : ℝ, 0 < ε → smallTest c ε →
      c.G ≤ (Neutral.scalarLimit+ξ)*Neutral.linear c :=
  Proofs.scalar_obstruction

/-- Appendix A.2. Exact factorization at the continuous optimum. -/
theorem continuous_factor (t : ℝ) (ht : 0 < t) :
    let T := Neutral.stationary
    let s := π^2+T
    let r := Neutral.matching s
    Neutral.squareLimit r t - Neutral.squareLimit r T =
      (t-T)^2/t*((3-(s⁻¹)^2)*(1+s)+(1-(s⁻¹)^2)*(t-T)) :=
  Proofs.continuous_factor t ht

/-- Continuous positive frequencies. The matching weight maximizes the
minimum and attains it uniquely at the first radial mode and k² = T. -/
theorem continuous_optimum :
    let T := Neutral.stationary
    let s := π^2+T
    let r := Neutral.matching s
    r ∈ Ioo (0:ℝ) 1 ∧
    (∀ j : ℕ, 1 ≤ j → ∀ k : ℝ, 0 < k →
      Neutral.lead s (√T) ≤ Neutral.coupled r (spectrum j k) k ∧
      (Neutral.lead s (√T) = Neutral.coupled r (spectrum j k) k ↔ j = 1 ∧ k^2 = T)) ∧
    (∀ w ∈ Icc (0:ℝ) 1, Neutral.coupled w s (√T) ≤ Neutral.lead s (√T) ∧
      (Neutral.coupled w s (√T) = Neutral.lead s (√T) ↔ w = r)) :=
  Proofs.continuous_optimum

/-- Each adjacent pair ties at a period where both are global minimizers.
The first tie has the explicit spacing in Appendix A.2. -/
theorem adjacent_ties (m : ℕ) (hm : 1 ≤ m) :
    ∃ h : ℝ, 0 < h ∧ Neutral.tie m h ∧
      (m = 1 → h^2 = (1+π^2)*((4:ℝ)^((1:ℝ)/3)-1)/(4-(4:ℝ)^((1:ℝ)/3))) ∧
      ∀ c : Params, c.Ly = 2*π/h →
        Neutral.Minimum c Neutral.lead 1 m ∧ Neutral.Minimum c Neutral.lead 1 (m+1) :=
  Proofs.adjacent_ties m hm

/-- Near a tie the strict loss is uniform over the entire closed weight
interval, including at nearby periods with a unique minimizing mode. -/
theorem tie_obstruction (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 0 < h) (ht : Neutral.tie m h) :
    ∃ q ∈ Ioo (0:ℝ) 1, ∀ᶠ L : ℝ in 𝓝 (2*π/h), 0 < L ∧ ∀ c : Params, c.Ly = L →
      (∀ r ∈ Icc (0:ℝ) 1, threshold c (Neutral.coupled r) ≤ q*threshold c Neutral.lead) ∧
      (L ≠ 2*π/h → ∃ l : ℕ, Neutral.UniqueMin c Neutral.lead 1 l) :=
  Proofs.tie_obstruction m hm h hh ht

/-- At `R = 50` and period `10π/11`, for `μ = D` and `α > 0`, the threshold lies below `32√(αν)` for `r = 6/13` and for every weight `0 < r < 1`. -/
theorem noninteger_period (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (hL : c.Ly = 10*π/11) (hR : c.R = 50) :
    wave c 1 = 11/5 ∧
    Neutral.energy c (6/13) / √(c.α*c.D) ≤ 31962761/1000000 ∧
    (∀ r ∈ Ioo (0:ℝ) 1, Neutral.energy c r / √(c.α*c.D) < 31963881/1000000) ∧
    (31963881:ℝ)/1000000 < 32 :=
  Proofs.noninteger_period c he ha hL hR

/-- Appendix A.1, separate kinetic and density tests before addition. -/
theorem kinetic_density_tests (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => gradSq c u.φ s / 2)
      (-c.μ*normSq c u.ζ t + c.α*mean c (fluct c u.φ * Lifted.w c u) t) t ∧
    HasDerivAt (fun s => normSq c u.n s / 2)
      (c.G*flux c u t - c.D*gradSq c u.n t - c.α*mean c (fluct c u.n * Lifted.w c u) t) t :=
  Proofs.kinetic_density_tests c u hu t ht

/-- Appendix A.1, exact instantaneous perturbation energy balance. -/
theorem perturbation_rate (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 < t) :
    HasDerivAt (energy c u)
      (c.G*flux c u t - c.D*gradSq c u.n t - c.μ*normSq c u.ζ t -
        c.α*normSq c (Lifted.w c u) t) t :=
  Proofs.perturbation_rate c u hu t ht

/-- Lemma 1, unlifted identity with both endpoints and the density estimate. -/
theorem perturbation_window (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (T : ℝ) (hT : 0 < T) :
    c.D*avg (gradSq c u.n) T + c.μ*avg (normSq c u.ζ) T +
      c.α*avg (normSq c (Lifted.w c u)) T =
      c.G*avg (flux c u) T + (energy c u 0-energy c u T)/T ∧
    c.D*avg (gradSq c u.n) T ≤ c.G*avg (flux c u) T + energy c u 0/T :=
  Proofs.perturbation_window c u hu T hT

/-- Lemma 1, lower limit of the finite-window Nusselt numbers. -/
theorem transport_floor (c : Params) (u : Fields) (hu : Solution c u .stressFree) :
    1 ≤ liminf (c.nu (avg (flux c u))) atTop :=
  Proofs.transport_floor c u hu

/-- Appendix A.1, arbitrary radial lift, with the gradient cross term. -/
theorem density_single_lift (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (τ d : ℝ → ℝ) (h : Lifted.Trace c.G τ d) (t : ℝ) (ht : 0 < t) :
    let b := Lifted.offset c.G τ
    let g := Lifted.slope c.G d
    HasDerivAt (fun s => (normSq c (Lifted.shifted u.n b) s + gradSq c u.φ s)/2)
      (-c.D*Lifted.gradient c u.n g t - c.μ*normSq c u.ζ t - c.α*normSq c (Lifted.w c u) t -
        Lifted.drift c u u.n d b t - c.D*Lifted.cross c u.n d g t) t :=
  Proofs.density_single_lift c u hu τ d h t ht

/-- Lemma 1, exact lifted density balance for every H¹ profile. -/
theorem density_lift (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (τ d : ℝ → ℝ) (h : Lifted.Trace c.G τ d) (T : ℝ) (hT : 0 < T) :
    let b := Lifted.offset c.G τ
    let g := Lifted.slope c.G d
    c.D*avg (Lifted.gradient c u.n g) T + c.μ*avg (normSq c u.ζ) T +
      c.α*avg (normSq c (Lifted.w c u)) T + 2*avg (Lifted.drift c u u.n d b) T =
      c.D*Lifted.cost d - c.D*c.G^2 - c.G*avg (flux c u) T +
        (Lifted.densityEnd c u b T-Lifted.densityEnd c u b 0)/T :=
  Proofs.density_lift c u hu τ d h T hT

/-- Lemma 1, unconditional and uniform endpoint bounds, and exact
cancellation for conduction. -/
theorem density_endpoint (c : Params) (u : Fields) (τ d : ℝ → ℝ) (h : Lifted.Trace c.G τ d)
    (t : ℝ) :
    let b := Lifted.offset c.G τ
    Lifted.densityEnd c u b t ≤ Lifted.cost b ∧
    ((∀ x ∈ Icc (0:ℝ) 1, τ x ∈ Icc 0 c.G) → Lifted.cost b ≤ c.G^2) ∧
    Lifted.densityEnd c ⟨0,0⟩ b t = Lifted.densityEnd c ⟨0,0⟩ b 0 :=
  Proofs.density_endpoint c u τ d h t

/-- Appendix A.1, vorticity contributes zero net radial flux. -/
theorem pv_flux (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 ≤ t) :
    mean c (u.ζ * dy u.φ) t = 0 ∧ mean c ((u.ζ-u.n) * dy u.φ) t = flux c u t :=
  Proofs.pv_flux c u hu t ht

/-- Lemma 1, equal diffusion and an arbitrary H¹ lift with opposite drop. -/
theorem pv_lift (c : Params) (u : Fields) (hu : Solution c u .stressFree) (he : c.μ = c.D)
    (σ d : ℝ → ℝ) (h : Lifted.Trace (-c.G) σ d) (T : ℝ) (hT : 0 < T) :
    let b := Lifted.offset (-c.G) σ
    let g := Lifted.slope (-c.G) d
    let q := u.ζ-u.n
    c.D*avg (Lifted.gradient c q g) T + 2*avg (Lifted.drift c u q d b) T =
      c.D*Lifted.cost d - c.D*c.G^2 - c.G*avg (flux c u) T +
        (Lifted.endpoint c q b T-Lifted.endpoint c q b 0)/T ∧
    ∀ t : ℝ, Lifted.endpoint c q b t ≤ Lifted.cost b :=
  Proofs.pv_lift c u hu he σ d h T hT

/-- Lemma 1, for `μ = D`. Both overshoots decay exponentially, for arbitrary compatible initial data. -/
theorem pv_overshoot (c : Params) (u : Fields) (hu : Solution c u .stressFree) (he : c.μ = c.D)
    (t : ℝ) (ht : 0 ≤ t) :
    √(normSq c (Lifted.above c u) t) ≤
      Real.exp (-c.D*π^2*t)*√(normSq c (Lifted.above c u) 0) ∧
    √(normSq c (Lifted.below c u) t) ≤
      Real.exp (-c.D*π^2*t)*√(normSq c (Lifted.below c u) 0) :=
  Proofs.pv_overshoot c u hu he t ht

/-- Lemma 1, unweighted equal-diffusion potential vorticity ceiling. -/
theorem pv_equal (c : Params) (u : Fields) (hu : Solution c u .stressFree) (he : c.μ = c.D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T > 0,
      avg (normSq c (fluct c (u.pv c))) T ≤ c.G^2/4 + C/T :=
  Proofs.pv_equal c u hu he

/-- Lemma 1, unequal coefficients allowed. The last term gives an explicit
vanishing error for every positive averaging window. -/
theorem pv_mismatch (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (T : ℝ) (hT : 0 < T) :
    0 ≤ c.G*avg (flux c u) T + energy c u 0/T ∧
    √(avg (normSq c (fluct c (u.pv c))) T) ≤
      c.G/2 + c.d*√((c.G*avg (flux c u) T + energy c u 0/T)/c.D) +
        √(normSq c (u.pv c) 0/T/c.μ)/c.κ :=
  Proofs.pv_mismatch c u hu T hT

/-- Lemma 1, exact stress-free enstrophy derivative, also at zero coupling. -/
theorem vorticity_rate (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => normSq c u.ζ s / 2)
      (-c.μ*gradSq c u.ζ t - c.α*projectedGrad c u.φ t -
        c.α*mean c (fluct c u.n * fluct c u.ζ) t) t :=
  Proofs.vorticity_rate c u hu t ht

/-- Appendix A.1, time-averaged identity after substituting projected PV. -/
theorem vorticity_window (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (T : ℝ) (hT : 0 < T) :
    c.μ*avg (gradSq c u.ζ) T + c.α*avg (normSq c (fluct c u.ζ)) T +
      c.α*avg (projectedGrad c u.φ) T =
      c.α*avg (mean c (fluct c (u.pv c) * fluct c u.ζ)) T +
        (normSq c u.ζ 0-normSq c u.ζ T)/(2*T) :=
  Proofs.vorticity_window c u hu T hT

/-- Lemma 1, projected enstrophy and viscous loss with explicit errors. -/
theorem vorticity_bounds (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (ha : 0 < c.α) (T : ℝ) (hT : 0 < T) :
    let Q := avg (normSq c (fluct c (u.pv c))) T
    avg (normSq c (fluct c u.ζ)) T ≤ Q + normSq c u.ζ 0/(c.α*T) ∧
    c.μ*avg (gradSq c u.ζ) T ≤ c.α/4*Q + normSq c u.ζ 0/(2*T) :=
  Proofs.vorticity_bounds c u hu ha T hT

/-- Lemma 1, exponential vorticity decay with zero coupling. -/
theorem uncoupled_vorticity (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (ha : c.α = 0) :
    (∀ t ≥ 0, √(normSq c u.ζ t) ≤ Real.exp (-c.μ*π^2*t)*√(normSq c u.ζ 0)) ∧
    Tendsto (fun t => √(normSq c u.ζ t)) atTop (𝓝 0) :=
  Proofs.uncoupled_vorticity c u hu ha

/-- The normalized transform on the full complex L² space respects
almost-everywhere equality and preserves the normalized squared norm. -/
theorem skew_plancherel (c : Params) (v : SkewFlux.Space c) (F : ℝ × ℝ → ℂ)
    (hF : (v : ℝ × ℝ → ℂ) =ᵐ[SkewFlux.measure c] F) :
    SkewFlux.coefficient c v = SkewFlux.coefficient c F ∧
    HasSum (fun z => ‖SkewFlux.coefficient c F z‖^2) (‖v‖^2/c.Ly) :=
  Proofs.skew_plancherel c v F hF

/-- Every square-summable array, including both signs and zero frequency,
is the transform of exactly one L² class. -/
theorem skew_synthesis (c : Params) (a : SkewFlux.Index → ℂ)
    (ha : Summable (fun z => ‖a z‖^2)) :
    ∃! v : SkewFlux.Space c, SkewFlux.coefficient c v = a :=
  Proofs.skew_synthesis c a ha

/-- Lemma 1. The symbol determines a bounded complex linear operator
on the full cell L² space. -/
theorem skew_operator (c : Params) :
    ∃! K : SkewFlux.Operator c, SkewFlux.IsMultiplier c K :=
  Proofs.skew_operator c

/-- Theorem 6(2), the operator `𝒦 = ∂_y(1-Δ)⁻¹` on complex `L²` of the cell, at every period. Its symbol `ik/(1+s)` is at most `C_K = 1/(2√(1+π²))` in absolute
value, its norm is at most `C_K`, and it is skew-adjoint. -/
theorem skew_adjoint (c : Params) (K : SkewFlux.Operator c) (hK : SkewFlux.IsMultiplier c K) :
    (∀ z, ‖SkewFlux.symbol c z‖ ≤ skewConstant) ∧ ‖K‖ ≤ skewConstant ∧
    ∀ v w : SkewFlux.Space c, inner ℂ v (K w) = -inner ℂ (K v) w :=
  Proofs.skew_adjoint c K hK

/-- The non-zonal decomposition in sine and Fourier coordinates, with
the density-minus-potential convention for w. -/
theorem skew_coordinates (c : Params) (u : Fields) (hu : SpatialTest c u)
    (t : ℝ) (ht : 0 ≤ t) (z : SkewFlux.Index) :
    let q := SkewFlux.coeff c (SkewFlux.q c u) t z
    let w := SkewFlux.coeff c (Lifted.w c u) t z
    let φ := SkewFlux.coeff c (fluct c u.φ) t z
    q = -↑(1+SkewFlux.eigenvalue c z)*φ-w ∧
    SkewFlux.coeff c (dy (fluct c u.φ)) t z = -SkewFlux.symbol c z*q-SkewFlux.symbol c z*w :=
  Proofs.skew_coordinates c u hu t ht z

/-- Lemma 1. All three signed pairings on the actual fields, at each
nonnegative time, including the vanishing self-pairings. -/
theorem skew_flux (c : Params) (u : Fields) (hu : SpatialTest c u)
    (K : SkewFlux.Operator c) (hK : SkewFlux.IsMultiplier c K) (t : ℝ) (ht : 0 ≤ t) :
    ∃ W Q Y Φ : SkewFlux.Space c,
      SkewFlux.Represents c W (Lifted.w c u) t ∧ SkewFlux.Represents c Q (SkewFlux.q c u) t ∧
      SkewFlux.Represents c Y (dy (fluct c u.φ)) t ∧ SkewFlux.Represents c Φ (fluct c u.φ) t ∧
      Y = -K Q-K W ∧ SkewFlux.pairing c Φ Y = 0 ∧ SkewFlux.pairing c W (K W) = 0 ∧
      flux c u t = -mean c (Lifted.w c u * dy (fluct c u.φ)) t ∧
      flux c u t = -SkewFlux.pairing c W Y ∧ flux c u t = SkewFlux.pairing c W (K Q) ∧
      flux c u t = -SkewFlux.pairing c Q (K W) :=
  Proofs.skew_flux c u hu K hK t ht

/-- A.7. The finite-window flux estimate, including unequal diffusivities. -/
theorem skew_window (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (T : ℝ) (hT : 0 < T) :
    |avg (flux c u) T| ≤ skewConstant * √(avg (normSq c (Lifted.w c u)) T) *
      √(avg (normSq c (SkewFlux.q c u)) T) :=
  Proofs.skew_window c u hu T hT

/-- A.3. The weighted inverse-dissipation norm bound on the actual PV. -/
theorem skew_price (c : Params) (u : Fields) (hu : SpatialTest c u)
    (ha : 0 < c.α) (hL : c.Ly = 2*π) (p : ℝ → ℝ) (hp : Weight.Admissible p)
    (f : ℝ) (hf : f ∈ Ioo (0:ℝ) 1) (hd : Weight.Dominates p f Weight.envelope)
    (t : ℝ) (ht : 0 ≤ t) :
    let q := SkewFlux.q c u
    let term := fun z => ‖SkewFlux.symbol c z * SkewFlux.coeff c q t z‖^2 /
      Weight.H c (SkewFlux.eigenvalue c z)
    Summable term ∧ (∑' z, term z) ≤ f*Weight.B c*mean c (radialWeight p (q*q)) t :=
  Proofs.skew_price c u hu ha hL p hp f hf hd t ht

/-- A.3. Finite-window quadratic inequality before taking a limsup. Here `μ = D`, `α > 0` and the period is `2π`. -/
theorem skew_cauchy (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) (hL : c.Ly = 2*π)
    (p : ℝ → ℝ) (hp : Weight.Admissible p) (f : ℝ) (hf : f ∈ Ioo (0:ℝ) 1)
    (hd : Weight.Dominates p f Weight.envelope) (T : ℝ) (hT : 0 < T) :
    let q := SkewFlux.q c u
    avg (flux c u) T ^ 2 ≤ f*Weight.B c*avg (mean c (radialWeight p (q*q))) T *
      (c.G*avg (flux c u) T + energy c u 0/T) :=
  Proofs.skew_cauchy c u hu he ha hL p hp f hf hd T hT

/-- Section 5.1. Direct positive-frequency decomposition of the convective flux. -/
theorem positive_modal_flux (c : Params) (u : Fields) (hu : SpatialTest c u)
    (t : ℝ) (ht : 0 ≤ t) :
    HasSum (fun m : ℕ => 2*SkewFlux.modalFlux c u t m) (flux c u t) :=
  Proofs.positive_modal_flux c u hu t ht

/-- Section 5.1. The same modal values represent the physical form
instantaneously and after finite-window averaging. -/
theorem averaged_modal_identity (c : Params) (u : Fields) (hu : SpatialTest c u)
    (P : Profile) (h : P.Valid) :
    ∃ Q : ℕ → ℝ → ℝ,
      (∀ m, ContinuousOn (Q m) (Ici 0)) ∧
      (∀ t ≥ 0, ∀ m : ℕ,
        let v := fun f i => SkewFlux.coeff c f t ((m:ℤ)+1,i)
        Tendsto (fun N => P.block c (wave c (m+1)) N (v u.n) (v (u.ζ-u.n))) atTop (𝓝 (Q m t))) ∧
      (∀ t ≥ 0, HasSum (fun m => 2*Q m t) (P.form c u t)) ∧
      ∀ T > 0, HasSum (fun m => 2*avg (Q m) T) (avg (P.form c u) T) :=
  Proofs.averaged_modal_identity c u hu P h

/-- Appendix A.4, finite-window Schur bound. The same argument allows
unequal diffusion coefficients and either sign of the flux. -/
theorem kinetic_schur_window (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (p : ℝ → ℝ) (hp : Weight.Admissible p) (β γ : ℝ) (hb : 0 < β) (hg : 0 ≤ γ)
    (hd : ∀ m : ℕ, 1 ≤ m →
      Weight.Dominates p γ (Weight.price (Variant.viscous c) β (wave c m)))
    (T : ℝ) (hT : 0 < T) :
    let q := fluct c (u.ζ-u.n)
    |avg (flux c u) T| ≤ γ*avg (mean c (radialWeight p (q*q))) T + β*Variant.K c u 0/T :=
  Proofs.kinetic_schur_window c u hu p hp β γ hb hg hd T hT

/-- Appendix A.7, the viscosity-dependent maximum defining the coefficient. -/
theorem variant_maximum (c : Params) :
    let F := Weight.factor (Variant.viscous c)
    0 ≤ Variant.best c ∧ IsGreatest (F '' Ici 0) (F (Weight.maximumAt (Variant.viscous c))) :=
  Proofs.variant_maximum c

/-- Appendix A.7, an explicit finite-window error at positive coupling. -/
theorem variant_window (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (ha : 0 < c.α) (T : ℝ) (hT : 0 < T) :
    |avg (flux c u) T| ≤ Variant.best c * Variant.Q c u T +
      (√(Weight.maximumAt (Variant.viscous c))/c.α)*Variant.K c u 0/T :=
  Proofs.variant_window c u hu ha T hT

/-- At zero coupling the limiting flux is zero even for unequal diffusion. -/
theorem uncoupled_flux (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (ha : c.α = 0) :
    Tendsto (avg (flux c u)) atTop (𝓝 0) ∧ Tendsto (c.nu (avg (flux c u))) atTop (𝓝 1) :=
  Proofs.uncoupled_flux c u hu ha

/-- Appendix A.7, the limiting inequality before the smallness condition. -/
theorem variant_flux (c : Params) (u : Fields) (hu : Solution c u .stressFree) :
    let L := limsup (avg (flux c u)) atTop
    0 ≤ L ∧ √L ≤ √(Variant.best c) * (c.G/2 + c.d*√(c.G*L/c.D)) :=
  Proofs.variant_flux c u hu

/-- The kinetic and potential-vorticity variant after Theorem 6,
at arbitrary period and with viscosity in the kinetic denominator. -/
theorem kinetic_mismatch (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (h : Variant.eta c < 1) :
    Upper (c.nu (avg (flux c u))) (Variant.ceiling c) :=
  Proofs.kinetic_mismatch c u hu h

/-- The minimum of the four applicable stress-free transport bounds. -/
theorem combined_ceiling (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (ha : 0 < c.α) (hp : c.η < 1) (hk : Variant.eta c < 1) :
    Upper (c.nu (avg (flux c u)))
      (min (min c.linearBound c.perturbBound) (min c.generalBound (Variant.ceiling c))) :=
  Proofs.combined_ceiling c u hu ha hp hk

/-- Appendix A.4, full L² test for the viscosity-independent comparison. -/
theorem kinetic_l2_test (c : Params) (ha : 0 < c.α) (p : ℝ → ℝ) (hp : Weight.Admissible p)
    (γ : ℝ) (hg : 0 ≤ γ)
    (hd : ∀ m : ℕ, 1 ≤ m →
      Weight.Dominates p γ (Weight.thinPrice c (√(1+π^2)/c.α) (wave c m)))
    (v : ℝ → ℂ) (hv : IntegrableOn (fun x => ‖v x‖^2) (Icc 0 1)) :
    IntegrableOn (fun x => p x * ‖v x‖^2) (Icc 0 1) ∧
      (1/(4*√(1+π^2)))*(∫ x in (0:ℝ)..1, ‖v x‖^2) ≤
        γ*(∫ x in (0:ℝ)..1, p x * ‖v x‖^2) :=
  Proofs.kinetic_l2_test c ha p hp γ hg hd v hv

/-- Appendix A.4, first-mode equality at every frequency for the original
viscosity-independent comparison. -/
theorem kinetic_first_equality (c : Params) (ha : 0 < c.α) (k : ℝ) :
    let u := √(1+π^2)
    Weight.thinPrice c (u/c.α) k 1 = 1/(4*u) :=
  Proofs.kinetic_first_equality c ha k

/-- Appendix A.4, strict viscosity-only majorant with its attaining frequency. -/
theorem kinetic_majorant (c : Params) (ha : 0 < c.α) (j : ℕ) (hj : 1 ≤ j) :
    let t := ((j:ℝ)^2-2/3)*π^2
    (∀ k : ℝ, Weight.price c (π/(√3*c.α)) k j < Variant.majorant c j (k^2)) ∧
      0 ≤ t ∧ IsGreatest (Variant.majorant c j '' Ici 0) (Variant.majorant c j t) ∧
      Variant.majorant c j t = 2/(3*(j:ℝ)^2-1)*Weight.kineticCost c :=
  Proofs.kinetic_majorant c ha j hj

/-- Appendix A.4, explicit positive margin at the example coefficients. -/
theorem kinetic_example_margin (c : Params) (ha : c.α = 1/10) (hd : c.D = 1/1000)
    (t : ℝ) (ht : 0 ≤ t) :
    1/1000*((t-9/2)^2+7/4) < Weight.M c (π^2+t) - 5/39*(t+9) ∧
      √t/(t+9) ≤ 1/6 ∧ Weight.factor c t < 13/10 :=
  Proofs.kinetic_example_margin c ha hd t ht

/-- The channel drift is divergence free and impermeable, including
no-slip walls. -/
theorem drift_geometry (c : Params) (u : Fields) (wall : Wall) (hu : Solution c u wall)
    (t : ℝ) (ht : 0 ≤ t) :
    (∀ x ∈ Icc (0:ℝ) 1, ∀ y, dx (dy u.φ) t x y = dy (dx u.φ) t x y) ∧
    ∀ x ∈ ({0,1} : Set ℝ), ∀ y, dy u.φ t x y = 0 ∧ dy (dy u.φ) t x y = 0 :=
  Proofs.drift_geometry c u wall hu t ht

/-- The total density and potential vorticity have opposite boundary
values. Only the stress-free wall imposes zero vorticity. -/
theorem total_wall_values (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 ≤ t) (y : ℝ) :
    u.totalDensity c t 0 y = c.G ∧ u.totalDensity c t 1 y = 0 ∧
    u.pv c t 0 y = -c.G ∧ u.pv c t 1 y = 0 ∧
    ∀ x ∈ Icc (0:ℝ) 1, fluct c (u.pv c) t x y = fluct c u.ζ t x y - fluct c u.n t x y ∧
      fluct c (u.pv c) t x y = fluct c (u.ζ-u.n) t x y :=
  Proofs.total_wall_values c u hu t ht y

/-- The conductive state has zero instantaneous and averaged flux. -/
theorem conduction_flux (c : Params) (t T : ℝ) :
    flux c ⟨0,0⟩ t = 0 ∧ avg (flux c ⟨0,0⟩) T = 0 :=
  Proofs.conduction_flux c t T

/-- Lemma 1. A radial lift preserves fluctuations and gives homogeneous
traces, both for the density and for potential vorticity. -/
theorem shifted_traces (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (τ d σ e : ℝ → ℝ) (h : Lifted.Trace c.G τ d) (hs : Lifted.Trace (-c.G) σ e)
    (t : ℝ) (ht : 0 ≤ t) :
    let θ := Lifted.shifted u.n (Lifted.offset c.G τ)
    let v := Lifted.shifted (u.ζ-u.n) (Lifted.offset (-c.G) σ)
    (∀ x ∈ Icc (0:ℝ) 1, ∀ y,
      θ t x y = u.totalDensity c t x y - τ x ∧ v t x y = u.pv c t x y - σ x ∧
      fluct c θ t x y = fluct c u.n t x y ∧ fluct c v t x y = fluct c (u.pv c) t x y) ∧
    ∀ x ∈ ({0,1} : Set ℝ), ∀ y, θ t x y = 0 ∧ v t x y = 0 :=
  Proofs.shifted_traces c u hu τ d σ e h hs t ht

/-- The flux averages are bounded at infinity. Their upper limit is
nonnegative and is realized along a sequence of positive windows. -/
theorem flux_sequence (c : Params) (u : Fields) (wall : Wall) (hu : Solution c u wall) :
    let F := avg (flux c u)
    IsBoundedUnder (· ≤ ·) atTop F ∧ IsBoundedUnder (· ≥ ·) atTop F ∧
    0 ≤ limsup F atTop ∧ ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧ Tendsto t atTop atTop ∧
      Tendsto (F ∘ t) atTop (𝓝 (limsup F atTop)) :=
  Proofs.flux_sequence c u wall hu

/-- Appendix A.7, the mixed-derivative identity and estimate require
only periodicity and zero boundary values of the smooth potential. -/
theorem mixed_gradient (c : Params) (f : Field) (hf : smooth f)
    (hp : ∀ t ≥ 0, ∀ x ∈ Icc (0:ℝ) 1, Function.Periodic (f t x) c.Ly)
    (hw : ∀ t ≥ 0, ∀ x ∈ ({0,1} : Set ℝ), ∀ y, f t x y = 0)
    (t : ℝ) (ht : 0 ≤ t) :
    mean c (dx (dx f)*dy (dy f)) t = normSq c (dx (dy f)) t ∧
    normSq c (lap f) t = normSq c (dx (dx f)) t + 2*normSq c (dx (dy f)) t +
      normSq c (dy (dy f)) t ∧
    4*normSq c (dx (dy f)) t ≤ normSq c (lap f) t :=
  Proofs.mixed_gradient c f hf hp hw t ht

/-- Appendix A.7. The viscous and advective tests at no-slip walls
do not require zero vorticity at either wall. -/
theorem noslip_tests (c : Params) (u : Fields) (hu : Solution c u .noSlip)
    (t : ℝ) (ht : 0 < t) :
    (∀ x ∈ ({0,1} : Set ℝ), ∀ y,
      u.ζ t x y * dx u.φ t x y - u.φ t x y * dx u.ζ t x y = 0) ∧
    mean c ((-u.φ)*lap u.ζ) t = -normSq c u.ζ t ∧
    mean c (u.φ*jac u.φ u.ζ) t = 0 ∧
    HasDerivAt (fun s => gradSq c u.φ s / 2)
      (-c.μ*normSq c u.ζ t + c.α*mean c (fluct c u.φ * Lifted.w c u) t) t :=
  Proofs.noslip_tests c u hu t ht

/-- Appendix A.7. Full lifted energy identity for no-slip walls. -/
theorem noslip_lift (c : Params) (u : Fields) (hu : Solution c u .noSlip)
    (τ d : ℝ → ℝ) (h : Lifted.Trace c.G τ d) (T : ℝ) (hT : 0 < T) :
    let b := Lifted.offset c.G τ
    let g := Lifted.slope c.G d
    c.D*avg (Lifted.gradient c u.n g) T + c.μ*avg (normSq c u.ζ) T +
      c.α*avg (normSq c (Lifted.w c u)) T + 2*avg (Lifted.drift c u u.n d b) T =
      c.D*Lifted.cost d - c.D*c.G^2 - c.G*avg (flux c u) T +
        (Lifted.densityEnd c u b T-Lifted.densityEnd c u b 0)/T :=
  Proofs.noslip_lift c u hu τ d h T hT

/-- Appendix A.1 step 3, the identity before time averaging. -/
theorem density_instant (c : Params) (u : Fields) (wall : Wall) (hu : Solution c u wall)
    (τ d : ℝ → ℝ) (h : Lifted.Trace c.G τ d) (t : ℝ) (ht : 0 < t) :
    let b := Lifted.offset c.G τ
    let g := Lifted.slope c.G d
    HasDerivAt (Lifted.densityEnd c u b)
      (c.D*Lifted.gradient c u.n g t + c.μ*normSq c u.ζ t +
        c.α*normSq c (Lifted.w c u) t + 2*Lifted.drift c u u.n d b t -
        c.D*Lifted.cost d + c.D*c.G^2 + c.G*flux c u t) t :=
  Proofs.density_instant c u wall hu τ d h t ht

/-- Two linear layers, including the common endpoint at width one half.
Either sign of the drop is permitted. -/
theorem layer_profile (A δ : ℝ) (hδ : layer δ) :
    Lifted.Trace A (Edge.profile A δ) (Edge.derivative A δ) ∧
    Lifted.cost (Edge.derivative A δ) = A^2/(2*δ) ∧
    ∀ x ∈ Icc (0:ℝ) 1, Edge.profile A δ x ∈ uIcc 0 A :=
  Proofs.layer_profile A δ hδ

/-- Appendix A.5 and A.8. Pairing the weak derivative of the layer
profile with the drift retains exactly the signed convection on the walls. -/
theorem layer_convection (c : Params) (u : Fields) (wall : Wall) (hu : Solution c u wall)
    (f : Field) (hf : smooth f) (A δ : ℝ) (hδ : layer δ) (t : ℝ) (ht : 0 ≤ t) :
    Lifted.drift c u f (Edge.derivative A δ) (Lifted.offset A (Edge.profile A δ)) t =
      -A/(2*δ) * Edge.convection c u f δ t :=
  Proofs.layer_convection c u wall hu f hf A δ hδ t ht

/-- Appendix A.5. Finite-time PV lift specialization with the signed convection and both endpoints. Here `μ = D`. -/
theorem pv_wall_window (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (δ : ℝ) (hδ : layer δ) (T : ℝ) (hT : 0 < T) :
    let q := u.ζ-u.n
    let b := Lifted.offset (-c.G) (Edge.profile (-c.G) δ)
    let g := Lifted.slope (-c.G) (Edge.derivative (-c.G) δ)
    c.nu (avg (flux c u)) T + avg (Lifted.gradient c q g) T/c.G^2 =
      1/(2*δ) - avg (Edge.convection c u q δ) T/(c.D*c.G*δ) +
        (Lifted.endpoint c q b T-Lifted.endpoint c q b 0)/(T*c.D*c.G^2) :=
  Proofs.pv_wall_window c u hu he δ hδ T hT

/-- Appendix A.1 and A.7. Absolute value of the layer term on either
wall condition, followed by its absorption at the stated threshold. -/
theorem density_wall_absorb (c : Params) (u : Fields) (wall : Wall) (hu : Solution c u wall)
    (δ : ℝ) (hδ : layer δ) (t : ℝ) (ht : 0 ≤ t) :
    let d := Edge.derivative c.G δ
    let b := Lifted.offset c.G (Edge.profile c.G δ)
    let H := Lifted.gradient c u.n (Lifted.slope c.G d) t
    let Z := normSq c u.ζ t
    2*|Lifted.drift c u u.n d b t| ≤ 2*c.G*δ/π^2 * √H * √Z ∧
    (c.G*δ/π^2 ≤ √(c.D*c.μ) →
      2*|Lifted.drift c u u.n d b t| ≤ c.D*H + c.μ*Z) :=
  Proofs.density_wall_absorb c u wall hu δ hδ t ht

/-- Appendix A.5. Algebraic lower bound on the non-zonal symbol. -/
theorem energy_symbol (j : ℕ) (hj : 1 ≤ j) (k : ℝ) (hk : k ≠ 0) :
    let s := spectrum j k
    2*π^2 < 3*√3*π^2/2 ∧ 3*√3*π^2/2 ≤ s*√s/|k| :=
  Proofs.energy_symbol j hj k hk

/-- Appendix A.5. Instantaneous flux estimate and the explicit exponential energy envelope for small drive. Here `μ = D`. -/
theorem energy_envelope (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (hG : c.G < 4*π^2*c.D) (t : ℝ) (ht : 0 ≤ t) :
    let γ := 2*c.D*π^2*(1-c.G/c.D/(4*π^2))
    0 < γ ∧
    |flux c u t| ≤ 1/(2*π^2)*√(gradSq c u.n t)*√(normSq c u.ζ t) ∧
    c.G*|flux c u t| ≤ c.G/(4*π^2)*(gradSq c u.n t+normSq c u.ζ t) ∧
    (0 < t → deriv (energy c u) t ≤ -γ*energy c u t) ∧
    energy c u t ≤ energy c u 0 * Real.exp (-γ*t) :=
  Proofs.energy_envelope c u hu he hG t ht

/-- Appendix A.1, gradient expansion and Young bound for a weak lift.
The smooth field is zero on the walls. -/
theorem lifted_gradient_terms (c : Params) (f : Field) (hf : smooth f)
    (hw : ∀ t ≥ 0, ∀ x ∈ ({0,1} : Set ℝ), ∀ y, f t x y = 0)
    (A : ℝ) (τ d : ℝ → ℝ) (h : Lifted.Trace A τ d) (t : ℝ) (ht : 0 ≤ t) :
    let g := Lifted.slope A d
    gradSq c f t = Lifted.gradient c f g t + (Lifted.cost d-A^2) +
      2*Lifted.cross c f d g t ∧
    |Lifted.cross c f d g t| ≤ Lifted.gradient c f g t/4 + Lifted.cost d :=
  Proofs.lifted_gradient_terms c f hf hw A τ d h t ht

/-- Appendix A.1, the particular width for the uniform energy estimate. -/
theorem wall_width (c : Params) :
    let δ := min (1/2) (π^2*√(c.D*c.μ)/(√2*c.G))
    layer δ ∧ c.G^2*δ^2/(π^4*c.D) ≤ c.μ/2 :=
  Proofs.wall_width c

/-- Appendix A.1, single-lift differential estimate at the chosen width. -/
theorem layer_energy_rate (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 < t) :
    let δ := min (1/2) (π^2*√(c.D*c.μ)/(√2*c.G))
    let g := Lifted.slope c.G (Edge.derivative c.G δ)
    let θ := Lifted.shifted u.n (Lifted.offset c.G (Edge.profile c.G δ))
    deriv (fun s => (normSq c θ s + gradSq c u.φ s)/2) t +
      c.D/2*Lifted.gradient c u.n g t + c.μ/2*normSq c u.ζ t +
      c.α*normSq c (Lifted.w c u) t ≤ c.D*c.G^2/(2*δ) :=
  Proofs.layer_energy_rate c u hu t ht

/-- The radial part after projection costs no more than the weak
gradient of the lifted field, for either sign of the affine drop. -/
theorem projected_lift (c : Params) (f : Field) (hf : smooth f)
    (A : ℝ) (τ d : ℝ → ℝ) (h : Lifted.Trace A τ d) (t : ℝ) (ht : 0 ≤ t) :
    normSq c (fluct c (dx f)) t ≤ normSq c (dx f - Lifted.radial (Lifted.slope A d)) t ∧
    projectedGrad c f t ≤ Lifted.gradient c f (Lifted.slope A d) t :=
  Proofs.projected_lift c f hf A τ d h t ht

/-- Appendix A.5, the derivative of the radial velocity uses only the
fluctuating vorticity. -/
theorem projected_velocity (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 ≤ t) :
    4*normSq c (dx (dy u.φ)) t ≤ normSq c (fluct c u.ζ) t :=
  Proofs.projected_velocity c u hu t ht

/-- One-end Wirtinger on both layers. The projected field and the radial
velocity are controlled by their respective derivatives on the same layers. -/
theorem projected_layer_norms (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (f : Field) (hf : smooth f) (hw : ∀ t ≥ 0, ∀ x ∈ ({0,1} : Set ℝ), ∀ y, f t x y = 0)
    (δ : ℝ) (hδ : layer δ) (t : ℝ) (ht : 0 ≤ t) :
    let q := fluct c f
    let qx := fluct c (dx f)
    let v := dy u.φ
    let vx := dx v
    Edge.band δ (zonal c (q*q) t) ≤ 4*δ^2/π^2*Edge.band δ (zonal c (qx*qx) t) ∧
    Edge.band δ (zonal c (v*v) t) ≤ 4*δ^2/π^2*Edge.band δ (zonal c (vx*vx) t) :=
  Proofs.projected_layer_norms c u hu f hf hw δ hδ t ht

/-- Appendix A.5, absolute value inside the radial integral.
The estimate holds for both projected density and projected PV. -/
theorem absolute_layer_flux (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (f : Field) (hf : smooth f) (hw : ∀ t ≥ 0, ∀ x ∈ ({0,1} : Set ℝ), ∀ y, f t x y = 0)
    (A : ℝ) (τ d : ℝ → ℝ) (h : Lifted.Trace A τ d)
    (δ : ℝ) (hδ : layer δ) (t : ℝ) (ht : 0 ≤ t) :
    Edge.band δ (fun x => |zonal c (fluct c f * (-dy u.φ)) t x|) / δ ≤
      2*δ/π^2 * √(normSq c (fluct c u.ζ) t) *
        √(Lifted.gradient c f (Lifted.slope A d) t) :=
  Proofs.absolute_layer_flux c u hu f hf hw A τ d h δ hδ t ht

/-- Appendix A.8, the time-averaged density wall estimate, with
a uniform upper bound on the terminal term and the exact initial term. -/
theorem density_band_window (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (δ : ℝ) (hδ : layer δ) (T : ℝ) (hT : 0 < T) :
    let g := Lifted.slope c.G (Edge.derivative c.G δ)
    let b := Lifted.offset c.G (Edge.profile c.G δ)
    c.G*avg (flux c u) T + c.D*avg (Lifted.gradient c u.n g) T ≤
      c.D*c.G^2*(1/(2*δ)-1) +
      c.G/δ*avg (fun t => Edge.band δ (fun x => |zonal c (fluct c u.n * (-dy u.φ)) t x|)) T +
      (c.G^2-Lifted.densityEnd c u b 0)/T :=
  Proofs.density_band_window c u hu δ hδ T hT

/-- A.3. Dissipation of the mismatch, including summability, integrability and the finite-window cost of the initial energy. Here `μ = D`. -/
theorem skew_dissipation (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (T : ℝ) (hT : 0 < T) :
    let term := fun t z => Weight.H c (SkewFlux.eigenvalue c z) *
      ‖SkewFlux.coeff c (Lifted.w c u) t z‖^2
    let total := fun t => ∑' z, term t z
    (∀ t ≥ 0, Summable (term t) ∧ total t ≤ c.D*gradSq c u.n t +
      c.D*normSq c u.ζ t + c.α*normSq c (Lifted.w c u) t) ∧
    IntervalIntegrable total volume 0 T ∧
    avg total T ≤ c.G*avg (flux c u) T + energy c u 0/T :=
  Proofs.skew_dissipation c u hu he T hT

/-- A.3. General diagonal comparison, with the physical wave numbers of
an arbitrary channel period and an arbitrary nonnegative comparison constant. -/
theorem skew_price_general (c : Params) (u : Fields) (hu : SpatialTest c u)
    (ha : 0 < c.α) (p : ℝ → ℝ) (hp : Weight.Admissible p) (γ : ℝ) (hg : 0 ≤ γ)
    (hd : ∀ m : ℕ, 1 ≤ m → Weight.Dominates p γ (fun j => Weight.d c j (wave c m)))
    (t : ℝ) (ht : 0 ≤ t) :
    let q := SkewFlux.q c u
    let term := fun z => ‖SkewFlux.symbol c z * SkewFlux.coeff c q t z‖^2 /
      Weight.H c (SkewFlux.eigenvalue c z)
    Summable term ∧ (∑' z, term z) ≤ γ*mean c (radialWeight p (q*q)) t :=
  Proofs.skew_price_general c u hu ha p hp γ hg hd t ht

/-- A.3. Finite-window consequence under direct diagonal comparison. Here `μ = D` and `α > 0`. -/
theorem skew_cauchy_general (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) (p : ℝ → ℝ) (hp : Weight.Admissible p)
    (γ : ℝ) (hg : 0 ≤ γ)
    (hd : ∀ m : ℕ, 1 ≤ m → Weight.Dominates p γ (fun j => Weight.d c j (wave c m)))
    (T : ℝ) (hT : 0 < T) :
    let q := SkewFlux.q c u
    avg (flux c u) T ^ 2 ≤ γ*avg (mean c (radialWeight p (q*q))) T *
      (c.G*avg (flux c u) T + energy c u 0/T) :=
  Proofs.skew_cauchy_general c u hu he ha p hp γ hg hd T hT

/-- Spectral characterization of the physical H² Dirichlet completion,
including the poloidal derivative and all zonal modes. -/
theorem dirichlet_jet (c : Params) (v h y : SkewFlux.Space c) :
    Dirichlet.Jet c v h y ↔
      ∀ z, SkewFlux.coefficient c h z =
          ↑(1+SkewFlux.eigenvalue c z)*SkewFlux.coefficient c v z ∧
        SkewFlux.coefficient c y z =
          Complex.I*↑(SkewFlux.waveNumber c z.1)*SkewFlux.coefficient c v z :=
  Proofs.dirichlet_jet c v h y

/-- The physical graph defines exactly one partially defined linear map. -/
theorem dirichlet_operator (c : Params) :
    ∃! A : Dirichlet.Partial c, Dirichlet.Realizes c A :=
  Proofs.dirichlet_operator c

/-- Lemma 1. Self-adjointness and positivity on the full Dirichlet domain. -/
theorem dirichlet_positive (c : Params) (A : Dirichlet.Partial c)
    (hA : Dirichlet.Realizes c A) :
    IsSelfAdjoint A ∧ Dense (A.domain : Set (SkewFlux.Space c)) ∧ A.IsClosed ∧
    (∀ v : SkewFlux.Space c, v ∈ A.domain ↔
      Summable (fun z => (1+SkewFlux.eigenvalue c z)^2 * ‖SkewFlux.coefficient c v z‖^2)) ∧
    ∀ v : A.domain, (1+π^2)*‖(v : SkewFlux.Space c)‖^2 ≤
      (inner ℂ (v : SkewFlux.Space c) (A v)).re :=
  Proofs.dirichlet_positive c A hA

/-- The inverse exists on the entire cell L² space. -/
theorem dirichlet_inverse (c : Params) (A : Dirichlet.Partial c)
    (hA : Dirichlet.Realizes c A) :
    ∃! R : SkewFlux.Operator c, Dirichlet.Inverts c A R :=
  Proofs.dirichlet_inverse c A hA

/-- Lemma 1. Differentiating the inverse in the periodic direction
recovers the skew multiplier as an equality in physical L². -/
theorem dirichlet_skew (c : Params) (A : Dirichlet.Partial c)
    (hA : Dirichlet.Realizes c A) (R K : SkewFlux.Operator c)
    (hR : Dirichlet.Inverts c A R) (hK : SkewFlux.IsMultiplier c K) :
    ‖R‖ ≤ 1/(1+π^2) ∧ ∀ h y : SkewFlux.Space c,
      Dirichlet.Jet c (R h) h y ↔ y = K h :=
  Proofs.dirichlet_skew c A hA R K hR hK

/-- The sine profile whose partial sum is used in Theorem 2. Real
Fourier coefficients on a unit period, in the constant, cosine, sine order. -/
theorem weight_fourier :
    let p := fun x : ℝ => π/2*Real.sin (π*x)
    (∫ x in (0:ℝ)..1, p x) = 1 ∧
    ∀ r : ℕ, 1 ≤ r →
      2*(∫ x in (0:ℝ)..1, p x * Real.cos (2*r*π*x)) = -2/(4*(r:ℝ)^2-1) ∧
      2*(∫ x in (0:ℝ)..1, p x * Real.sin (2*r*π*x)) = 0 :=
  Proofs.weight_fourier

/-- First radial price decreases beyond frequency four. -/
theorem weight_decreasing (c : Params) (ha : 0 < c.α) (k l : ℝ) (hk : 4 ≤ k) (hl : k < l) :
    l^2/(1+π^2+l^2)^2 < k^2/(1+π^2+k^2)^2 ∧
    Weight.H c (π^2+k^2) < Weight.H c (π^2+l^2) ∧
    Weight.d c 1 l < Weight.d c 1 k :=
  Proofs.weight_decreasing c ha k l hk hl

/-- Appendix A.3 step 1, strict envelope for higher radial indices,
including the individual strict factors at the comparison mode. -/
theorem higher_radial (c : Params) (ha : 0 < c.α) (j : ℕ) (hj : 2 ≤ j) (k : ℝ) (hk : 1 ≤ k) :
    Weight.H c (spectrum 1 3)/Weight.H c (spectrum j k) < 1 ∧
    (10+π^2)^2/(36*(1+π^2)) = 1+(π^2-8)^2/(36*(1+π^2)) ∧
    (10+π^2)^2/(36*(1+π^2)) < 51/50 ∧
    (1+π^2)/(1+((j:ℝ)*π)^2) < 10/(1+9*(j:ℝ)^2) ∧
    Weight.d c j k / Weight.B c ≤ (10+π^2)^2/(36*(1+((j:ℝ)*π)^2)) ∧
    Weight.d c j k / Weight.B c < Weight.envelope j :=
  Proofs.higher_radial c ha j hj k hk

/-- Appendix A.3 step 2. Entries of the one-cosine multiplication
matrix, in the zero-based orthonormal sine coordinates. -/
theorem one_cosine_entries (i j : ℕ) :
    let e := fun (k : ℕ) (x : ℝ) => √2*Real.sin ((↑(k+1):ℝ)*π*x)
    (∫ x in (0:ℝ)..1, Weight.cosine 1 x * (e i x * e j x)) =
      if i = j then (if i = 0 then 4/3 else 1)
      else if i+2 = j ∨ j+2 = i then -1/3 else 0 :=
  Proofs.one_cosine_entries i j

/-- Appendix A.3 step 2, the even block. This gives the stated
positive gap on every finite initial section of that block. -/
theorem one_cosine_even (N : ℕ) (v : ℕ → ℂ) (he : ∀ i < N, i%2 = 0 → v i = 0) :
    (12/37:ℝ) < 1/3 ∧
    (1/3-12/37)*(∑ i ∈ Finset.range N, ‖v i‖^2) ≤
      (∫ x in (0:ℝ)..1, Weight.cosine 1 x * ‖Weight.polynomial N v x‖^2) -
        ∑ i ∈ Finset.range N, 20/17*Weight.envelope (i+1)*‖v i‖^2 :=
  Proofs.one_cosine_even N v he

/-- Appendix A.3 step 2. The odd tail starts at radial index five,
and the terminal node of each finite chain pays no outgoing charge. -/
theorem one_cosine_tail (N : ℕ) (v : ℕ → ℂ) :
    (169/180:ℝ) < 107/113 ∧
    (∀ j : ℕ, 5 ≤ j → 107/113 ≤ 1-20/17*Weight.envelope j) ∧
    4/5*‖v 0‖^2 ≤
      (∑ i ∈ Finset.range (N+1), (1-20/17*Weight.envelope (2*i+5))*‖v i‖^2) -
      ∑ i ∈ Finset.range N, 2/3*realPair (v i) (v (i+1)) :=
  Proofs.one_cosine_tail N v

/-- Appendix A.3 step 2. The first two odd nodes and their connection
to the reserved diagonal at node five. -/
theorem one_cosine_start (a b d : ℂ) :
    1-20/17*Weight.envelope 3-5/36 = 1055/1476 ∧
    (17/24:ℝ) < 1055/1476 ∧ (4/3:ℝ)-20/17 = 8/51 ∧
    2/3*realPair b d ≤ 5/36*‖b‖^2 + 4/5*‖d‖^2 ∧
    ((a ≠ 0 ∨ b ≠ 0) → 2/3*realPair a b < 8/51*‖a‖^2 + 1055/1476*‖b‖^2) :=
  Proofs.one_cosine_start a b d

/-- Appendix A.3 step 3. The two parities, the bandwidth and the
exact endpoint minima of the eight-cosine test. -/
theorem eight_cosine_structure :
    (∑ i ∈ Finset.range 8, 2/(4*((i:ℝ)+1)^2-1)) = (16/17:ℝ) ∧
    Weight.cosine 8 0 = 1/17 ∧ Weight.cosine 8 1 = 1/17 ∧
    ∀ i j : ℕ, i%2 ≠ j%2 ∨ i+16 < j ∨ j+16 < i → cosEntry Weight.eightTerms i j = 0 :=
  Proofs.eight_cosine_structure

/-- Section 5.2, the analytical column for B1 at the physical drive. -/
theorem analytical_1 (c : Params) (hc : B1.At c (√(512/5))) :
    Example.upward (Example.weighted c) (5832968/1000000) ∧
    (∀ u : Fields, Solution c u .stressFree →
      Upper (c.nu (avg (flux c u))) (5832968/1000000)) :=
  Proofs.analytical_1 c hc

/-- Section 5.2, the analytical column for B2. -/
theorem analytical_2 (c : Params) (hc : B2.At c (16/5)) :
    Example.upward (Example.weighted c) (5825187/1000000) ∧
    (∀ u : Fields, Solution c u .stressFree →
      Upper (c.nu (avg (flux c u))) (5825187/1000000)) :=
  Proofs.analytical_2 c hc

/-- Section 5.2, the analytical column for B3. -/
theorem analytical_3 (c : Params) (hc : B3.At c 10) :
    Example.upward (Example.weighted c) (48120966/1000000) ∧
    (∀ u : Fields, Solution c u .stressFree →
      Upper (c.nu (avg (flux c u))) (48120966/1000000)) :=
  Proofs.analytical_3 c hc

/-- Section 5.2, the analytical column for B4. -/
theorem analytical_4 (c : Params) (hc : B4.At c 2) :
    Example.upward (Example.weighted c) (19549753/1000000) ∧
    (∀ u : Fields, Solution c u .stressFree →
      Upper (c.nu (avg (flux c u))) (19549753/1000000)) :=
  Proofs.analytical_4 c hc

/-- Section 5.2, the analytical column for B5. -/
theorem analytical_5 (c : Params) (hc : B5.At c 2) :
    Example.upward (c.equalBound) (17015941/1000000) ∧
    (∀ u : Fields, Solution c u .stressFree →
      Upper (c.nu (avg (flux c u))) (17015941/1000000)) :=
  Proofs.analytical_5 c hc

/-- Ratios of analytical to certified bounds, both for the printed
pair and for any value in the analytical rounding interval. -/
theorem analytical_gains :
    Example.gain B1 (5832968/1000000) (405/100) ∧
    Example.gain B2 (5825187/1000000) (430/100) ∧
    Example.gain B3 (48120966/1000000) (286/100) ∧
    Example.gain B4 (19549753/1000000) (363/100) ∧
    Example.gain B5 (17015941/1000000) (206/100) :=
  Proofs.analytical_gains

/-- Theorem 4 example and the corresponding B5 wall estimate at arbitrary period. Here `μ = D = 0.001`, `α = 0.1` and `G = 2`. -/
theorem analytical_walls (c : Params) (he : c.μ = c.D)
    (hd : c.D = 1/1000) (ha : c.α = 1/10) (hg : c.G = 2) :
    Example.upward c.wirtingerBound (25875064/1000000) ∧
    Example.upward c.equalBound (17015941/1000000) :=
  Proofs.analytical_walls c he hd ha hg

/-- The B5 unweighted integer and continuous comparisons, with viscosity
retained only in the discrete one. -/
theorem analytical_unweighted (c : Params) (hc : B5.At c 2) :
    Weight.B c = Weight.d c 1 3 ∧
    1+c.G^2/(16*(1+π^2)*c.α*c.D) ∈ Ioo (230995/1000:ℝ) (231005/1000) ∧
    1+c.G^2*Weight.B c/(4*c.D) ∈ Ioo (19431995/100000:ℝ) (19432005/100000) :=
  Proofs.analytical_unweighted c hc

/-- The two low-ratio analytical values on the resolution ray. These statements concern the continuum bound alone. Here `μ = D = 0.001`. -/
theorem analytical_ray_walls (c : Params) (he : c.μ = c.D) (hd : c.D = 1/1000) :
    (c.α = 1/10 → c.G = 1 → Example.upward c.equalBound (12032087/1000000)) ∧
    (c.α = 1 → c.G = √10 → Example.upward c.equalBound (28532575/1000000)) :=
  Proofs.analytical_ray_walls c he hd

/-- The high-ratio analytical value on the resolution ray at period 2π. -/
theorem analytical_ray_weight (c : Params) (hc : B1.At c (√1000)) :
    Example.upward (Example.weighted c) (48196949/1000000) ∧
    (∀ u : Fields, Solution c u .stressFree →
      Upper (c.nu (avg (flux c u))) (48196949/1000000)) :=
  Proofs.analytical_ray_weight c hc

/-- Section 5.1. Absolute summability and pointwise reconstruction of a real
smooth periodic field, with both walls and time zero included. -/
theorem real_fourier_reconstruction (c : Params) (f : Field) (hf : smooth f)
    (hp : ∀ t ≥ 0, ∀ x ∈ Icc (0:ℝ) 1, Function.Periodic (f t x) c.Ly)
    (t : ℝ) (ht : 0 ≤ t) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    let a := fun m => SkewFlux.yCoeff c f t m x
    a 0 = ↑(zonal c f t x) ∧ (∀ m, a (-m) = star (a m)) ∧
    Summable (fun m => ‖a m‖) ∧
    ∀ y : ℝ, HasSum (fun m : ℕ => 2*(a ((m:ℤ)+1) *
      Complex.exp (Complex.I * ↑(wave c (m+1)) * ↑y)).re)
      (f t x y - zonal c f t x) :=
  Proofs.real_fourier_reconstruction c f hf hp t ht x hx

/-- Each conjugate pair contributes twice the positive mode's radial mass. -/
theorem real_fourier_norm (c : Params) (f : Field) (hf : smooth f)
    (t : ℝ) (ht : 0 ≤ t) :
    let E := SharedSpectrum.mass c f t
    (∀ m, E (-m) = E m) ∧ HasSum E (normSq c f t) ∧
    HasSum (fun m : ℕ => 2*E ((m:ℤ)+1))
      (normSq c f t - ∫ x in (0:ℝ)..1, (zonal c f t x)^2) :=
  Proofs.real_fourier_norm c f hf t ht

/-- Subtracting any radial offset has no effect on the nonzero density
coefficients. The zero mode contributes no flux and the two signs contribute equally. -/
theorem real_fourier_flux (c : Params) (u : Fields) (hu : SpatialTest c u)
    (b : ℝ → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    let J := SharedSpectrum.liftedFlux c u b t
    (∀ x ∈ Icc (0:ℝ) 1, ∀ m : ℤ, m ≠ 0 →
      SkewFlux.yCoeff c (Lifted.shifted u.n b) t m x = SkewFlux.yCoeff c u.n t m x) ∧
    J 0 = 0 ∧ (∀ m, J (-m) = J m) ∧
    (∀ m : ℕ, J ((m:ℤ)+1) = SkewFlux.modalFlux c u t m) ∧
    HasSum J (flux c u t) ∧ HasSum (fun m : ℕ => 2*J ((m:ℤ)+1)) (flux c u t) :=
  Proofs.real_fourier_flux c u hu b t ht

/-- Section 5.1. The skew symbol cancels the shifted eigenvalue. The
lifted density has the same projected flux for any radial offset. -/
theorem lifted_skew_flux (c : Params) (u : Fields) (hu : SpatialTest c u)
    (b : ℝ → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    (∀ z, SkewFlux.symbol c z * ↑(1+SkewFlux.eigenvalue c z) =
      Complex.I * ↑(SkewFlux.waveNumber c z.1)) ∧
    flux c u t + mean c (fluct c (Lifted.shifted u.n b) * dy (fluct c u.φ)) t = 0 :=
  Proofs.lifted_skew_flux c u hu b t ht

/-- The two potentials recover the field coordinates and the signed flux. -/
theorem potential_coordinates (c : Params) (u : Fields) (hu : SpatialTest c u)
    (t : ℝ) (ht : 0 ≤ t) (z : SkewFlux.Index) :
    let s := SkewFlux.eigenvalue c z
    let a := SharedSpectrum.adiabatic c u t z
    let b := SharedSpectrum.nonadiabatic c u t z
    let n := SharedSpectrum.density c u t z
    let φ := SharedSpectrum.potential c u t z
    ↑(1+s)*a = -SharedSpectrum.pv c u t z ∧
    ↑(1+s)*b = -SharedSpectrum.mismatch c u t z ∧
    φ = a+b ∧ n = a-↑s*b ∧
    ‖n‖^2+s*‖φ‖^2 = (1+s)*(‖a‖^2+s*‖b‖^2) ∧
    SharedSpectrum.splitFlux c u t z =
      -realPair n (Complex.I * ↑(SkewFlux.waveNumber c z.1) * φ) :=
  Proofs.potential_coordinates c u hu t ht z

/-- The signed two-potential contributions sum to the physical flux. -/
theorem potential_flux (c : Params) (u : Fields) (hu : SpatialTest c u)
    (t : ℝ) (ht : 0 ≤ t) :
    HasSum (SharedSpectrum.splitFlux c u t) (flux c u t) :=
  Proofs.potential_flux c u hu t ht

/-- Equal diffusivities give exactly the diffusive part of the orthogonal split. -/
theorem potential_diffusion (c : Params) (u : Fields) (hu : SpatialTest c u)
    (he : c.μ = c.D) (t : ℝ) (ht : 0 ≤ t) (z : SkewFlux.Index) :
    let s := SkewFlux.eigenvalue c z
    let a := SharedSpectrum.adiabatic c u t z
    let b := SharedSpectrum.nonadiabatic c u t z
    let d := c.D*s*‖SharedSpectrum.density c u t z‖^2 +
      c.μ*s^2*‖SharedSpectrum.potential c u t z‖^2
    d = c.D*s*(1+s)*(‖a‖^2+s*‖b‖^2) ∧
    d = c.D*s/(1+s)*‖SharedSpectrum.pv c u t z‖^2 +
      c.D*s^2/(1+s)*‖SharedSpectrum.mismatch c u t z‖^2 :=
  Proofs.potential_diffusion c u hu he t ht z

/-- A.4 and A.7. The shift in the completed square is orthogonal to
the poloidal PV derivative, including as a physical L² pairing. -/
theorem shared_pairing (c : Params) (u : Fields) (hu : SpatialTest c u)
    (t : ℝ) (ht : 0 ≤ t) :
    let d := dy (SkewFlux.q c u)
    let r := SharedSpectrum.inversePV c u t
    (∀ z, realPair (SkewFlux.coeff c d t z) (r z) = 0) ∧
    HasSum (SharedSpectrum.pairingTerm c u t) (-flux c u t) ∧
    ∃ V R Φ : SkewFlux.Space c,
      SkewFlux.Represents c V d t ∧ SkewFlux.coefficient c R = r ∧
      SkewFlux.Represents c Φ (fluct c u.φ) t ∧
      SkewFlux.pairing c V R = 0 ∧
      flux c u t = -SkewFlux.pairing c V (Φ + (↑(c.α/2):ℂ) • R) :=
  Proofs.shared_pairing c u hu t ht

/-- The same signed pairing gives the flux on each finite time window. -/
theorem shared_flux_window (c : Params) (u : Fields) (hu : SpatialTest c u)
    (T : ℝ) (hT : 0 < T) :
    let J := SharedSpectrum.pairingTerm c u
    IntervalIntegrable (fun t => ∑' z, J t z) volume 0 T ∧
    avg (flux c u) T = -avg (fun t => ∑' z, J t z) T ∧
    HasSum (fun z => avg (fun t => J t z) T) (-avg (flux c u) T) :=
  Proofs.shared_flux_window c u hu T hT

/-- The two moments use one common nonnegative spectrum. Its M-weighted
sum equals the actual projected PV variance, including the normalization in time. -/
theorem shared_moments (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (T : ℝ) (hT : 0 < T) :
    let Z := SharedSpectrum.Z c u T
    let X := SharedSpectrum.X c u T
    let Y := SharedSpectrum.Y c u T
    (∀ z, 0 ≤ Z z) ∧ HasSum Z X ∧ HasSum (fun z => SharedSpectrum.kSq c z * Z z) Y ∧
    HasSum (fun z => SharedSpectrum.M c z * Z z) (Variant.Q c u T) ∧
    0 ≤ X ∧ 0 ≤ Y ∧ Y ≤ Variant.Q c u T/(c.μ*π^2) :=
  Proofs.shared_moments c u hu T hT

/-- Both inverse-weighted squared norms integrate to the moments above. -/
theorem shared_norms (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (T : ℝ) (hT : 0 < T) :
    let F := fun t z => ‖SharedSpectrum.pv c u t z‖^2 / SharedSpectrum.M c z
    let G := fun t z => ‖SkewFlux.coeff c (dy (SkewFlux.q c u)) t z‖^2 / SharedSpectrum.M c z
    (∀ t ≥ 0, Summable (F t) ∧ Summable (G t)) ∧
    IntervalIntegrable (fun t => ∑' z, F t z) volume 0 T ∧
    IntervalIntegrable (fun t => ∑' z, G t z) volume 0 T ∧
    avg (fun t => ∑' z, F t z) T = SharedSpectrum.X c u T ∧
    avg (fun t => ∑' z, G t z) T = SharedSpectrum.Y c u T :=
  Proofs.shared_norms c u hu T hT

/-- The space-time square completion with the initial kinetic energy. -/
theorem shared_square (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (T : ℝ) (hT : 0 < T) :
    let S := SharedSpectrum.square c u
    let total := fun t => ∑' z, S t z
    (∀ t ≥ 0, Summable (S t)) ∧ IntervalIntegrable total volume 0 T ∧
    HasSum (fun z => avg (fun t => S t z) T) (avg total T) ∧
    avg total T ≤ c.α^2/4*SharedSpectrum.X c u T + Variant.K c u 0/T :=
  Proofs.shared_square c u hu T hT

/-- Space-time Cauchy–Schwarz before and after applying the square bound. -/
theorem shared_cauchy (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (T : ℝ) (hT : 0 < T) :
    let X := SharedSpectrum.X c u T
    let Y := SharedSpectrum.Y c u T
    let S := fun t => ∑' z, SharedSpectrum.square c u t z
    |avg (flux c u) T| ≤ √Y * √(avg S T) ∧
    |avg (flux c u) T| ≤ √Y * √(c.α^2/4*X + Variant.K c u 0/T) :=
  Proofs.shared_cauchy c u hu T hT

/-- The radial minimum is a convex function of squared poloidal frequency. -/
theorem shared_convex (c : Params) :
    ConvexOn ℝ (Ici 0) (SharedSpectrum.minimumCost c) ∧
    ∀ z, 0 < SharedSpectrum.minimumCost c (SharedSpectrum.kSq c z) ∧
      SharedSpectrum.minimumCost c (SharedSpectrum.kSq c z) ≤ SharedSpectrum.M c z :=
  Proofs.shared_convex c

/-- Jensen's inequality at the measured mean squared frequency. -/
theorem shared_jensen (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (T : ℝ) (hT : 0 < T) (hx : 0 < SharedSpectrum.X c u T) :
    let X := SharedSpectrum.X c u T
    let Y := SharedSpectrum.Y c u T
    let r := Y/X
    let w := fun z => SharedSpectrum.Z c u T z / X
    let m := SharedSpectrum.minimumCost c
    0 ≤ r ∧ HasSum w 1 ∧ HasSum (fun z => SharedSpectrum.kSq c z * w z) r ∧
    Summable (fun z => m (SharedSpectrum.kSq c z)*w z) ∧
    m r ≤ (∑' z, m (SharedSpectrum.kSq c z)*w z) ∧
    X*m r ≤ Variant.Q c u T ∧ √(X*Y) = X*√r ∧
    √(X*Y) ≤ Variant.Q c u T * √r / m r :=
  Proofs.shared_jensen c u hu T hT hx

/-- The vanishing first moment case requires no division by X. -/
theorem shared_zero (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (T : ℝ) (hT : 0 < T) (hx : SharedSpectrum.X c u T = 0) :
    (∀ z, SharedSpectrum.Z c u T z = 0) ∧ SharedSpectrum.Y c u T = 0 ∧
    Variant.Q c u T = 0 ∧ avg (flux c u) T = 0 :=
  Proofs.shared_zero c u hu T hT hx

/-- A.7. Finite-window bound using the common spectrum, also at zero coupling. -/
theorem shared_window (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (T : ℝ) (hT : 0 < T) :
    let X := SharedSpectrum.X c u T
    let Y := SharedSpectrum.Y c u T
    let e := SharedSpectrum.remainder c u T
    |avg (flux c u) T| ≤ c.α/2*√(X*Y) + e ∧
    c.α/2*√(X*Y) + e ≤ Variant.best c * Variant.Q c u T + e :=
  Proofs.shared_window c u hu T hT

/-- The actual measured second moment makes the kinetic endpoint error vanish. -/
theorem shared_endpoint (c : Params) (u : Fields) (hu : Solution c u .stressFree) :
    IsBoundedUnder (· ≤ ·) atTop (Variant.Q c u) ∧
    IsBoundedUnder (· ≤ ·) atTop (SharedSpectrum.Y c u) ∧
    Tendsto (SharedSpectrum.remainder c u) atTop (𝓝 0) :=
  Proofs.shared_endpoint c u hu

/-- Theorem 4, the constant. `3/(4π^(4/3))` lies between `0.1630025` and `0.1630035`. -/
theorem wirtinger_decimal :
    3/(4*π^((4:ℝ)/3)) ∈ Ioo (1630025/10000000:ℝ) (1630035/10000000) :=
  Proofs.wirtinger_decimal

/-- Theorem 5, the constant. `C_D` lies between `0.2139635` and `0.2139645`, so it is less than `0.214`. -/
theorem wall_decimal :
    wallConstant ∈ Ioo (2139635/10000000:ℝ) (2139645/10000000) ∧
    wallConstant < 214/1000 :=
  Proofs.wall_decimal

/-- Theorem 5, the constant. `C_cpl` lies between `0.2547465` and `0.2547475`, so it is less than `0.25475`, and `C_cpl = (2^(3/8) C_D)^(16/15)`. -/
theorem coupled_decimal :
    coupledConstant ∈ Ioo (2547465/10000000:ℝ) (2547475/10000000) ∧
    coupledConstant < 25475/100000 ∧
    coupledConstant = ((2:ℝ)^((3:ℝ)/8)*wallConstant)^((16:ℝ)/15) :=
  Proofs.coupled_decimal

/-- Theorem 7, the constant. `C_≠` lies between `0.2031455` and `0.2031465`, so it is less than `0.20315`. -/
theorem mismatch_decimal :
    mismatchConstant ∈ Ioo (2031455/10000000:ℝ) (2031465/10000000) ∧
    mismatchConstant < 20315/100000 :=
  Proofs.mismatch_decimal

/-- Theorem 4 at `μ = D = 0.001` and `G = 2`. The coupling and the period can take arbitrary positive values. -/
theorem wirtinger_example (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (hd : c.D = 1/1000) (hg : c.G = 2) (ha : 0 < c.α) :
    Upper (c.nu (avg (flux c u))) (25875064/1000000) :=
  Proofs.wirtinger_example c u hu he hd hg ha

/-- Theorem 5, normalized coupled estimate for total transport. Here `μ = D` and `α > 0`. -/
theorem coupled_normalized (c : Params) (he : c.μ = c.D) (ha : 0 < c.α) :
    let U := wallConstant * c.R ^ ((1:ℝ)/8) * √(c.G/c.D)
    c.coupledBound/(c.D*c.G) = U*(64*U/c.R)^((1:ℝ)/15) ∧
    ∀ u : Fields, Solution c u .stressFree →
      Upper (c.nu (avg (flux c u))) (1 + U*(64*U/c.R)^((1:ℝ)/15)) :=
  Proofs.coupled_normalized c he ha

/-- For `μ = D = 0.001` and `R = 10000` the coupled estimate is strictly better than the bound of Theorem 5 for `3.2 ≤ G ≤ 12`. -/
theorem coupled_improvement (c : Params) (he : c.μ = c.D) (hd : c.D = 1/1000)
    (hr : c.R = 10000) (hg : c.G ∈ Icc (16/5:ℝ) 12) :
    let U := wallConstant * c.R ^ ((1:ℝ)/8) * √(c.G/c.D)
    U ∈ Ioo (30:ℝ) 76 ∧ 64*U/c.R < 1/2 ∧ (1:ℝ)/2 < (29/30:ℝ)^15 ∧
    1 + U*(64*U/c.R)^((1:ℝ)/15) < U ∧
    1 + c.coupledBound/(c.D*c.G) < c.equalBound :=
  Proofs.coupled_improvement c he hd hr hg

/-- Unequal benchmark, Theorem 6(2). The smallness test is satisfied.
The transport ceiling is rounded upwards. -/
theorem perturbative_example (c : Params) (hm : c.μ = 1/1000) (hd : c.D = 11/10000)
    (ha : c.α = 10) (hg : c.G = 16/5) (hy : c.Ly = 2*π) :
    c.η ∈ Ioo (7017455/100000000:ℝ) (7017465/100000000) ∧ c.η < 1 ∧
    Example.upward c.perturbBound (7191142/1000000) ∧
    ∀ u : Fields, Solution c u .stressFree →
      Upper (c.nu (avg (flux c u))) (7191142/1000000) :=
  Proofs.perturbative_example c hm hd ha hg hy

/-- Unequal benchmark, Theorem 7. The upper bound includes the
additive one even when the mismatch is small. -/
theorem general_example (c : Params) (hm : c.μ = 1/1000) (hd : c.D = 11/10000)
    (ha : c.α = 10) (hg : c.G = 16/5) (hy : c.Ly = 2*π) :
    Example.upward c.generalBound (44180709/1000000) ∧
    ∀ u : Fields, Solution c u .stressFree →
      Upper (c.nu (avg (flux c u))) (44180709/1000000) :=
  Proofs.general_example c hm hd ha hg hy

/-- Table of normalized coefficients. The rational pre-transfer drive is used. -/
theorem weights_B1 :
    B1.den = 253/25 ∧ B1.cφ = 1 ∧ B1.floor = 689/703 ∧
    |B1.aE/B1.den - 674/1000| < 1/2000 ∧ |B1.aQ/B1.den - 498/1000| < 1/2000 ∧
    |B1.cζ/B1.den - 323/1000000| < 1/2000000 ∧
    |B1.γ/B1.den - 278/100000000000| < 1/200000000000 :=
  Proofs.weights_B1

/-- Normalized coefficients at B2. The enstrophy coefficient vanishes. -/
theorem weights_B2 :
    B2.den = 16/5 ∧ B2.cφ = 1 ∧ B2.floor = 10/101 ∧
    |B2.aE/B2.den - 2074/1000| < 1/2000 ∧ |B2.aQ/B2.den - 1662/1000| < 1/2000 ∧
    B2.cζ/B2.den = 0 ∧ |B2.γ/B2.den - 126/100000000000| < 1/200000000000 :=
  Proofs.weights_B2

/-- Normalized coefficients and certified lower bound on the variance weight at B3. -/
theorem weights_B3 :
    B3.den = 10 ∧ B3.cφ = 1 ∧ |B3.floor - 50/1000| < 1/2000 ∧
    |B3.aE/B3.den - 110/1000| < 1/2000 ∧ |B3.aQ/B3.den - 674/100000| < 1/200000 ∧
    |B3.cζ/B3.den - 262/100000| < 1/200000 ∧
    |B3.γ/B3.den - 559/100000| < 1/200000 :=
  Proofs.weights_B3

/-- Normalized coefficients at B4. All five balance coefficients are positive. -/
theorem weights_B4 :
    B4.den = 2 ∧ B4.cφ = 1 ∧ |B4.floor - 252/1000| < 1/2000 ∧
    |B4.aE/B4.den - 936/1000| < 1/2000 ∧ |B4.aQ/B4.den - 646/1000| < 1/2000 ∧
    |B4.cζ/B4.den - 606/10000| < 1/20000 ∧ |B4.γ/B4.den - 235/100000| < 1/200000 ∧
    0 < B4.aE ∧ 0 < B4.aE*B4.cφ ∧ 0 < B4.aQ ∧ 0 < B4.cζ ∧ 0 < B4.γ :=
  Proofs.weights_B4

/-- Normalized coefficients at B5. Both the density and kinetic coefficients vanish. -/
theorem weights_B5 :
    B5.den = 2 ∧ B5.cφ = 0 ∧ B5.floor = 1 ∧ B5.aE = 0 ∧ B5.aE*B5.cφ = 0 ∧
    B5.aE/B5.den = 0 ∧ B5.aQ/B5.den = 500/1000 ∧ B5.cζ/B5.den = 250/1000 ∧
    B5.γ/B5.den = 3213/1000000 ∧
    B5.objective = 16507070211357/2000000000000 ∧ B5.objective ≤ 8253536/1000000 :=
  Proofs.weights_B5

/-- Energy and PV are the two largest listed multipliers at B1 and B2. -/
theorem weights_order :
    (B1.cζ/B1.den < B1.aQ/B1.den ∧ B1.γ/B1.den < B1.aQ/B1.den ∧
      B1.aQ/B1.den < B1.aE/B1.den) ∧
    (B2.cζ/B2.den < B2.aQ/B2.den ∧ B2.γ/B2.den < B2.aQ/B2.den ∧
      B2.aQ/B2.den < B2.aE/B2.den) :=
  Proofs.weights_order

/-- The two mismatch terms cross when d times the square root of the
wall contribution reaches four. This includes equality and d = 0. -/
theorem correction_branches (c : Params) (ha : 0 < c.α) :
    let U := Growth.wall c
    (√U*c.d ≤ 4 → Growth.correction c = U*√U*c.d) ∧
    (4 ≤ √U*c.d → Growth.correction c = Growth.twoThirdsCoefficient c*c.G^((2:ℝ)/3)) :=
  Proofs.correction_branches c ha

/-- At fixed positive coupling the mismatch correction is asymptotically
linear in the absolute viscosity difference. The additive one remains. -/
theorem small_mismatch (c : Params) (ha : 0 < c.α) :
    let U := Growth.wall (Growth.atViscosity c c.D)
    0 < U ∧ 0 < U*√U/(c.κ*c.D) ∧
    Tendsto (fun v => Growth.wall (Growth.atViscosity c v)) (𝓝 c.D) (𝓝 U) ∧
    Tendsto (fun v => Growth.correction (Growth.atViscosity c v) / |v-c.D|)
      (𝓝[≠] c.D) (𝓝 (U*√U/(c.κ*c.D))) ∧
    Tendsto (fun v => (Growth.atViscosity c v).generalBound) (𝓝 c.D) (𝓝 (1+U)) :=
  Proofs.small_mismatch c ha

/-- The first growth rate of the abstract, for `μ = D` and `α > 0`. Let `G → ∞` with the other parameters fixed. For all large `G` the bound of Theorem 5 is `C
G^(1/2)` with the positive constant `C = C_D (α/D)^(1/8) D^(-1/2)`. -/
theorem equal_growth (c : Params) (he : c.μ = c.D) (ha : 0 < c.α) :
    Growth.squareRootCoefficient c = wallConstant * (c.α/c.D) ^ ((1:ℝ)/8) / √c.D ∧
    0 < Growth.squareRootCoefficient c ∧
    (∀ᶠ g : ℝ in atTop, (Growth.atDrop c g).equalBound = Growth.squareRootCoefficient c*√g) ∧
    Tendsto (fun g => (Growth.atDrop c g).equalBound / √g)
      atTop (𝓝 (Growth.squareRootCoefficient c)) :=
  Proofs.equal_growth c he ha

/-- The second growth rate of the abstract, for `μ ≠ D` and `α > 0`. Let `G → ∞` with the other parameters fixed. The bound of Theorem 7 divided by `G^(2/3)`
tends to the positive constant `C = C_≠ R^(1/6) (d/D)^(2/3)`. For all large `G` its mismatch correction is `C G^(2/3)`, and the whole bound is smaller than the
bound of Theorem 6(1). -/
theorem unequal_growth (c : Params) (hne : c.μ ≠ c.D) (ha : 0 < c.α) :
    0 < Growth.twoThirdsCoefficient c ∧
    (∀ᶠ g : ℝ in atTop, Growth.correction (Growth.atDrop c g) =
      Growth.twoThirdsCoefficient c*g^((2:ℝ)/3)) ∧
    Tendsto (fun g => (Growth.atDrop c g).generalBound / g^((2:ℝ)/3))
      atTop (𝓝 (Growth.twoThirdsCoefficient c)) ∧
    (∀ᶠ g : ℝ in atTop, (Growth.atDrop c g).generalBound < (Growth.atDrop c g).linearBound) :=
  Proofs.unequal_growth c hne ha

/-- For fixed drop, period and diffusivities the cap is eventually
strictly smaller as the coupling to viscosity ratio grows. -/
theorem large_ratio_cap (c : Params) :
    Tendsto (fun R => (Neutral.atRatio c R).generalBound) atTop atTop ∧
    ∀ᶠ R : ℝ in atTop, (Neutral.atRatio c R).linearBound <
      (Neutral.atRatio c R).generalBound :=
  Proofs.large_ratio_cap c

/-- Sine coordinates form a Hilbert basis of the full complex radial space. -/
theorem radial_sine_basis :
    ∃ B : HilbertBasis ℕ ℂ RadialL2.Space,
      (∀ i, (B i : ℝ → ℂ) =ᵐ[RadialL2.measure] RadialL2.sine i) ∧
      ∀ (v : RadialL2.Space) (i : ℕ), B.repr v i = Onset.sineCoeff v i :=
  Proofs.radial_sine_basis

/-- The exact residual norm and density of finite sine sums, with no trace requirement. -/
theorem radial_sine_density (v : ℝ → ℂ) (hv : MemLp v 2 RadialL2.measure) :
    let error := fun N => ∫ x in (0:ℝ)..1, ‖v x - RadialL2.truncation v N x‖^2
    (∀ N, error N = (∫ x in (0:ℝ)..1, ‖v x‖^2) -
      ∑ i ∈ Finset.range N, ‖Onset.sineCoeff v i‖^2) ∧ Tendsto error atTop (𝓝 0) :=
  Proofs.radial_sine_density v hv

/-- The radial weight defines a unique bounded operator on equivalence classes. -/
theorem radial_multiplier (p : ℝ → ℝ) (hp : Weight.Admissible p) :
    ∃! P : RadialL2.Operator, RadialL2.Multiplies p P :=
  Proofs.radial_multiplier p hp

/-- Almost-everywhere equality preserves the operator. The real part
of the inner product is the physical weighted square integral. -/
theorem radial_multiplier_form (p : ℝ → ℝ) (hp : Weight.Admissible p)
    (P : RadialL2.Operator) (hP : RadialL2.Multiplies p P) :
    IsSelfAdjoint P ∧
    (∀ B : ℝ, 0 ≤ B → (∀ᵐ x ∂RadialL2.measure, p x ≤ B) → ‖P‖ ≤ B) ∧
    (∀ q : ℝ → ℝ, p =ᵐ[RadialL2.measure] q → RadialL2.Multiplies q P) ∧
    ∀ v : RadialL2.Space, 0 ≤ (inner ℂ v (P v)).re ∧
      (inner ℂ v (P v)).re = RadialL2.quadratic p v :=
  Proofs.radial_multiplier_form p hp P hP

/-- The weighted square integrals converge for all admissible weights. -/
theorem radial_weighted_limit (p : ℝ → ℝ) (hp : Weight.Admissible p)
    (v : ℝ → ℂ) (hv : MemLp v 2 RadialL2.measure) :
    Integrable (fun x => p x * ‖v x‖^2) RadialL2.measure ∧
    Tendsto (fun N => RadialL2.quadratic p (RadialL2.truncation v N))
      atTop (𝓝 (RadialL2.quadratic p v)) :=
  Proofs.radial_weighted_limit p hp v hv

/-- The diagonal envelope acts on every mode of the radial L² space. -/
theorem radial_diagonal :
    ∃! D : RadialL2.Operator, RadialL2.Diagonal Weight.envelope D :=
  Proofs.radial_diagonal

/-- The envelope is a positive self-adjoint contraction and its form is
the convergent diagonal series. -/
theorem radial_diagonal_form (D : RadialL2.Operator) (hD : RadialL2.Diagonal Weight.envelope D) :
    IsSelfAdjoint D ∧ ‖D‖ ≤ 1 ∧
    ∀ v : RadialL2.Space, 0 ≤ (inner ℂ v (D v)).re ∧
      HasSum (RadialL2.term Weight.envelope v) (inner ℂ v (D v)).re :=
  Proofs.radial_diagonal_form D hD

/-- For any nonnegative diagonal, testing every finite section is
equivalent to the full complex L² comparison. -/
theorem radial_test_iff (p : ℝ → ℝ) (hp : Weight.Admissible p)
    (γ : ℝ) (d : ℕ → ℝ) (hd : ∀ j : ℕ, 1 ≤ j → 0 ≤ d j) :
    Weight.Dominates p γ d ↔ RadialL2.Comparison p γ d :=
  Proofs.radial_test_iff p hp γ d hd

/-- Theorem 2, the operator inequality. Let `p` be an admissible weight and `f` real, let `P` be multiplication by `p` and `D` the diagonal operator with the
entries `D_j` on complex `L²(0,1)`. Then `f P - D ≥ 0` holds if and only if it holds on all finite sine sums. -/
theorem radial_operator_iff (p : ℝ → ℝ) (hp : Weight.Admissible p) (f : ℝ)
    (P D : RadialL2.Operator) (hP : RadialL2.Multiplies p P)
    (hD : RadialL2.Diagonal Weight.envelope D) :
    Weight.Dominates p f Weight.envelope ↔
      ∀ v : RadialL2.Space, (inner ℂ v (D v)).re ≤ f*(inner ℂ v (P v)).re :=
  Proofs.radial_operator_iff p hp f P D hP hD

/-- The first physical mode has cost one, giving the necessary inequality
for every complex L² input, including functions with nonzero traces. -/
theorem radial_first_test (p : ℝ → ℝ) (hp : Weight.Admissible p) (f : ℝ)
    (hd : Weight.Dominates p f Weight.envelope)
    (v : ℝ → ℂ) (hv : MemLp v 2 RadialL2.measure) :
    ‖∫ x in (0:ℝ)..1, (↑(√2*Real.sin (π*x)):ℂ) * v x‖^2 ≤
      f * ∫ x in (0:ℝ)..1, p x * ‖v x‖^2 :=
  Proofs.radial_first_test p hp f hd v hv

/-- A.3. The two explicit factors apply to arbitrary L² tests by density. -/
theorem radial_cosines :
    RadialL2.Comparison (Weight.cosine 1) (17/20) Weight.envelope ∧
    RadialL2.Comparison (Weight.cosine 8) (8283/10000) Weight.envelope :=
  Proofs.radial_cosines

/-- At period 2π the full diagonal comparison also holds for each actual
frequency-dependent price, with the same constant f times B. -/
theorem radial_prices (c : Params) (ha : 0 < c.α) (p : ℝ → ℝ)
    (hp : Weight.Admissible p) (f : ℝ) (hd : Weight.Dominates p f Weight.envelope)
    (k : ℕ) (hk : 1 ≤ k) :
    RadialL2.Comparison p (f * Weight.B c) (fun j => Weight.d c j k) :=
  Proofs.radial_prices c ha p hp f hd k hk

/-- Appendix A.5. Young's inequality absorbs the absolute wall flux
into the squared lifted PV gradient and the projected enstrophy. -/
theorem pv_layer_absorb (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (δ : ℝ) (hδ : layer δ) (t : ℝ) (ht : 0 ≤ t) :
    let q := u.ζ-u.n
    let g := Lifted.slope (-c.G) (Edge.derivative (-c.G) δ)
    Edge.band δ (fun x => |zonal c (fluct c q * (-dy u.φ)) t x|) / (c.D*c.G*δ) ≤
      Lifted.gradient c q g t/c.G^2 + δ^2/(π^4*c.D^2)*normSq c (fluct c u.ζ) t :=
  Proofs.pv_layer_absorb c u hu δ hδ t ht

/-- Appendix A.5. With the PV lift, both time endpoints are kept. Here `μ = D`. -/
theorem pv_layer_estimate (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (δ : ℝ) (hδ : layer δ) (T : ℝ) (hT : 0 < T) :
    let q := u.ζ-u.n
    let b := Lifted.offset (-c.G) (Edge.profile (-c.G) δ)
    c.nu (avg (flux c u)) T ≤ 1/(2*δ) +
      δ^2/(π^4*c.D^2)*avg (normSq c (fluct c u.ζ)) T +
      (Lifted.endpoint c q b T-Lifted.endpoint c q b 0)/(T*c.D*c.G^2) :=
  Proofs.pv_layer_estimate c u hu he δ hδ T hT

/-- The fixed-width estimate for any admissible width. Here `μ = D` and `α > 0`. -/
theorem wirtinger_fixed (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) (δ : ℝ) (hδ : layer δ) :
    Upper (c.nu (avg (flux c u))) (1/(2*δ) + δ^2*(c.G/c.D)^2/(4*π^4)) :=
  Proofs.wirtinger_fixed c u hu he ha δ hδ

/-- Theorem 4. Minimizer above the stated threshold, including equality. -/
theorem wirtinger_optimal_width (g : ℝ) (hg : 2*√2*π^2 ≤ g) :
    let d := π ^ ((4:ℝ)/3) / g ^ ((2:ℝ)/3)
    let F := fun δ : ℝ => 1/(2*δ) + δ^2*g^2/(4*π^4)
    layer d ∧ F d = 3/(4*π^((4:ℝ)/3))*g^((2:ℝ)/3) ∧
    ∀ δ > 0, F d ≤ F δ ∧ (F d = F δ ↔ δ = d) :=
  Proofs.wirtinger_optimal_width g hg

/-- Theorem 4. Below that threshold the transport tends to one. Here `μ = D`. -/
theorem wirtinger_low_drive (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (hg : c.G/c.D < 2*√2*π^2) :
    Tendsto (c.nu (avg (flux c u))) atTop (𝓝 1) :=
  Proofs.wirtinger_low_drive c u hu he hg

/-- Appendix A.7. The joint energy cost, the product estimate and the
intermediate projected PV bound on each positive time window. -/
theorem perturbative_joint (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (ha : 0 < c.α) (T : ℝ) (hT : 0 < T) :
    let w := √(avg (normSq c (Lifted.w c u)) T)
    let v := √(avg (gradSq c u.n) T)
    let E := c.α*w^2 + c.D*v^2
    E ≤ c.G*avg (flux c u) T + energy c u 0/T ∧
    w*v ≤ E/(2*√(c.α*c.D)) ∧
    √(avg (normSq c (fluct c (u.pv c))) T) ≤
      c.G/2 + c.d*v + √(normSq c (u.pv c) 0/T/c.μ)/c.κ :=
  Proofs.perturbative_joint c u hu ha T hT

/-- Appendix A.7. The explicit error in the perturbative estimate
vanishes along the entire positive time axis. -/
theorem perturbative_window (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (ha : 0 < c.α) :
    let F := avg (flux c u)
    let E := fun T => c.G*F T + energy c u 0/T
    let e := fun T => skewConstant*√(E T/c.α)*(√(normSq c (u.pv c) 0/T/c.μ)/c.κ)
    Tendsto e atTop (𝓝 0) ∧ ∀ T > 0,
      F T ≤ skewConstant*c.G/(2*√c.α)*√(E T) +
        c.η*(F T + energy c u 0/(c.G*T)) + e T :=
  Proofs.perturbative_window c u hu ha

/-- Appendix A.7. The perturbative inequality for the limiting flux
and its solution when the mismatch parameter is less than one. -/
theorem perturbative_limit (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (ha : 0 < c.α) :
    let L := limsup (avg (flux c u)) atTop
    0 ≤ L ∧ (1-c.η)*L ≤ skewConstant*c.G^((3:ℝ)/2)/(2*√c.α)*√L ∧
    (c.η < 1 → L ≤ skewConstant^2*c.G^3/(4*c.α*(1-c.η)^2)) :=
  Proofs.perturbative_limit c u hu ha

/-- A.6 and A.8. Exact wall-strain optimum when the critical width fits. -/
theorem strain_width_high (m : ℝ) (hm : √40 ≤ m) :
    let d := (5/2:ℝ)^((1:ℝ)/4)/√m
    let F := fun δ : ℝ => 1/(2*δ) + δ^3*m^2/15
    layer d ∧ F d = layerConstant*√m ∧
    ∀ δ > 0, F d ≤ F δ ∧ (F d = F δ ↔ δ = d) :=
  Proofs.strain_width_high m hm

/-- With smaller strain the half-width choice bounds convective excess.
The result includes the case of zero strain. -/
theorem strain_width_low (m : ℝ) (hm : m ∈ Ico (0:ℝ) (√40)) :
    1/(2*(1/2:ℝ)) + (1/2:ℝ)^3*m^2/15 - 1 = m^2/120 ∧
    m^2/120 ≤ layerConstant*√m :=
  Proofs.strain_width_low m hm

/-- At any strain the width comparison bounds the excess. For large
strain the same expression bounds the full normalized transport. -/
theorem strain_width_bound (m X : ℝ) (hm : 0 ≤ m)
    (h : ∀ δ, layer δ → 1+X ≤ 1/(2*δ)+δ^3*m^2/15) :
    X ≤ layerConstant*√m ∧ (√40 ≤ m → 1+X ≤ layerConstant*√m) :=
  Proofs.strain_width_bound m X hm h

/-- Appendix A.6. Substitution of the limiting enstrophy estimates into
the wall strain, and the equal-diffusivity constant. -/
theorem strain_substitution (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (Z P : ℝ) (hz : Z ∈ Icc (0:ℝ) (c.G^2/4))
    (hp : 0 ≤ P) (hP : c.D*P ≤ c.α*c.G^2/16) :
    let C := 1/(3*π)
    let m := √(2*C)*(Z*P)^((1:ℝ)/4)/c.D
    let M := √C/2*(c.G/c.D)*c.R^((1:ℝ)/4)
    m ≤ M ∧ layerConstant*√M = Growth.wall c ∧
    wallConstant = layerConstant * (2*√(3*π))^(-(1:ℝ)/2) :=
  Proofs.strain_substitution c he ha Z P hz hp hP

/-- The small-strain condition for equal diffusivities. -/
theorem strain_threshold (c : Params) (ha : 0 < c.α) :
    let g := c.G/c.D
    let M := √(1/(3*π))/2*g*c.R^((1:ℝ)/4)
    (M < √40 ↔ lowDrive c) ∧
    (lowDrive c ↔ g*c.R^((1:ℝ)/4) < √(480*π)) ∧
    (lowDrive c → 1 < c.R → g < √(480*π)) ∧ √(480*π) < 4*π^2 :=
  Proofs.strain_threshold c ha

/-- The radial and poloidal mode inequalities used on the small-ratio branch. -/
theorem strain_mode_margin (j : ℕ) (hj : 1 ≤ j) (k : ℝ) :
    let s := spectrum j k
    27/4*π^4*k^2 ≤ s^3 ∧
    480*π*k^2 + 4 ≤ (1920/(27*π^3)+4/π^6)*s^3 ∧
    (1920/(27*π^3)+4/π^6)*s^3 < 230/100*s^3 :=
  Proofs.strain_mode_margin j hj k

/-- Appendix A.6. The scalar test at the square of the coupling to viscosity ratio, valid at any period in the small-ratio branch. Here `μ = D` and `α > 0`. -/
theorem strain_small_test (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (hl : lowDrive c) (hr : c.R ≤ 1) :
    let g := c.G/c.D
    c.R^2*g^2 ≤ 480*π ∧
    allModes c (fun s k => c.R^2*g^2*k^2 + (1+c.R^2)^2 < 4*(s+c.R)*(s^2+c.R)) ∧
    smallTest c (c.R^2) :=
  Proofs.strain_small_test c he ha hl hr

/-- Below the strain threshold the disturbance decays on both ratio branches. Here `μ = D` and `α > 0`. -/
theorem strain_low_decay (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) (hl : lowDrive c) : Decay c u :=
  Proofs.strain_low_decay c u hu he ha hl

/-- The projected gradient equals the actual gradient of the fluctuation.
Both are controlled by the unprojected gradient. -/
theorem wall_projected_gradient (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 ≤ t) :
    gradSq c (fluct c u.ζ) t = projectedGrad c u.ζ t ∧
    projectedGrad c u.ζ t ≤ gradSq c u.ζ t :=
  Proofs.wall_projected_gradient c u hu t ht

/-- A.6. Two-sided Parseval identities for the non-zonal vorticity
and its projected gradient in terms of the physical potential. -/
theorem wall_projected_moments (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 ≤ t) :
    let a := WallStrain.modePower c u t
    (∀ i, a (0,i) = 0) ∧
    HasSum (fun z => SkewFlux.eigenvalue c z ^ 2 * a z) (normSq c (fluct c u.ζ) t) ∧
    HasSum (fun z => SkewFlux.eigenvalue c z ^ 3 * a z) (projectedGrad c u.ζ t) :=
  Proofs.wall_projected_moments c u hu t ht

/-- The radial sine estimate uses the distance to the nearer wall. -/
theorem wall_distance_sine (n : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    |Real.sin ((n:ℝ)*π*x)| ≤ (n:ℝ)*π*WallStrain.distance x :=
  Proofs.wall_distance_sine n x hx

/-- A.6. The intermediate radial Cauchy estimate for each signed frequency. -/
theorem wall_velocity_mode (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 ≤ t) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (m : ℤ) :
    Summable (fun i => WallStrain.halfTerm c u t (m,i)) ∧
    ‖SkewFlux.yCoeff c (-dy u.φ) t m x‖^2 ≤
      2 * WallStrain.distance x ^ 2 * WallStrain.strainTermAt c u t m :=
  Proofs.wall_velocity_mode c u hu t ht x hx m

/-- The common s^(5/2) moment is bounded by the product of the
projected vorticity and projected gradient norms. -/
theorem wall_interpolation (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 ≤ t) :
    Summable (WallStrain.halfTerm c u t) ∧
    (∑' z, WallStrain.halfTerm c u t z) ≤
      √(normSq c (fluct c u.ζ) t)*√(projectedGrad c u.ζ t) ∧
    Summable (WallStrain.strainTermAt c u t) ∧
    2*(∑' m, WallStrain.strainTermAt c u t m) ≤ WallStrain.X c u t ^ 2 :=
  Proofs.wall_interpolation c u hu t ht

/-- A.6 and A.8. Pointwise velocity bound through the actual double
sum and the square root form used in the wall integral. -/
theorem wall_projected_speed (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 ≤ t) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    let V := WallStrain.slice c (-dy u.φ) t x
    let d := WallStrain.distance x
    V^2 ≤ 2*d^2*(∑' m, WallStrain.strainTermAt c u t m) ∧
    2*d^2*(∑' m, WallStrain.strainTermAt c u t m) ≤ d^2 * WallStrain.X c u t ^ 2 ∧
    V ≤ d * WallStrain.X c u t :=
  Proofs.wall_projected_speed c u hu t ht x hx

/-- From the value trace at either wall to the integral of the
poloidal norm of the radial derivative. -/
theorem wall_slice_trace (c : Params) (f : Field) (hf : smooth f)
    (hw : ∀ t ≥ 0, ∀ x ∈ ({0,1} : Set ℝ), ∀ y, f t x y = 0)
    (t : ℝ) (ht : 0 ≤ t) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    let F := WallStrain.slice c (fluct c f) t
    let R := WallStrain.slice c (fluct c (dx f)) t
    F x ≤ (∫ r in (0:ℝ)..x, R r) ∧ F x ≤ (∫ r in x..1, R r) :=
  Proofs.wall_slice_trace c f hf hw t ht x hx

/-- A.6. The Fubini kernel and the exact one-wall Cauchy constant,
in the original and in the reflected radial coordinate. -/
theorem wall_radial_fubini (c : Params) (f : Field) (hf : smooth f)
    (hw : ∀ t ≥ 0, ∀ x ∈ ({0,1} : Set ℝ), ∀ y, f t x y = 0)
    (δ : ℝ) (hδ : layer δ) (t : ℝ) (ht : 0 ≤ t) :
    ∀ e ∈ ({id, fun x : ℝ => 1-x} : Set (ℝ → ℝ)),
    let F := fun x => WallStrain.slice c (fluct c f) t (e x)
    let R := fun x => WallStrain.slice c (fluct c (dx f)) t (e x)
    let I := ∫ r in (0:ℝ)..δ, (δ^2-r^2)/2 * R r
    (∫ x in (0:ℝ)..δ, x * F x) ≤ I ∧
    I = (∫ x in (0:ℝ)..δ, x * (∫ r in (0:ℝ)..x, R r)) ∧
    I ≤ √(2*δ^5/15) * √(∫ r in (0:ℝ)..δ, (R r)^2) :=
  Proofs.wall_radial_fubini c f hf hw δ hδ t ht

/-- Summing the two disjoint walls, also when their endpoints meet. -/
theorem wall_radial_pair (c : Params) (f : Field) (hf : smooth f)
    (hw : ∀ t ≥ 0, ∀ x ∈ ({0,1} : Set ℝ), ∀ y, f t x y = 0)
    (δ : ℝ) (hδ : layer δ) (t : ℝ) (ht : 0 ≤ t) :
    Edge.band δ (fun x => WallStrain.distance x * WallStrain.slice c (fluct c f) t x) ≤
      √(4*δ^5/15)*√(normSq c (fluct c (dx f)) t) :=
  Proofs.wall_radial_pair c f hf hw δ hδ t ht

/-- The absolute value is inside the radial integral. The lift can be
any admissible H¹ profile with the specified signed drop. -/
theorem wall_strain_layer (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (f : Field) (hf : smooth f)
    (hw : ∀ t ≥ 0, ∀ x ∈ ({0,1} : Set ℝ), ∀ y, f t x y = 0)
    (A : ℝ) (τ d : ℝ → ℝ) (h : Lifted.Trace A τ d)
    (δ : ℝ) (hδ : layer δ) (t : ℝ) (ht : 0 ≤ t) :
    |Edge.convection c u f δ t| ≤ WallStrain.absoluteFlux c u f δ t ∧
    WallStrain.absoluteFlux c u f δ t / δ ≤
      2/√15 * δ^((3:ℝ)/2) * WallStrain.X c u t *
        √(Lifted.gradient c f (Lifted.slope A d) t) :=
  Proofs.wall_strain_layer c u hu f hf hw A τ d h δ hδ t ht

/-- A.6. Projected potential vorticity with the opposite-drop lift. -/
theorem wall_strain_pv (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (δ : ℝ) (hδ : layer δ) (t : ℝ) (ht : 0 ≤ t) :
    let f := u.ζ-u.n
    let g := Lifted.slope (-c.G) (Edge.derivative (-c.G) δ)
    |Edge.convection c u f δ t| / δ ≤ WallStrain.absoluteFlux c u f δ t / δ ∧
    WallStrain.absoluteFlux c u f δ t / δ ≤
      2/√15 * δ^((3:ℝ)/2) * WallStrain.X c u t * √(Lifted.gradient c f g t) :=
  Proofs.wall_strain_pv c u hu δ hδ t ht

/-- A.8. Projected density with the two-layer density lift. -/
theorem wall_strain_density (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (δ : ℝ) (hδ : layer δ) (t : ℝ) (ht : 0 ≤ t) :
    let g := Lifted.slope c.G (Edge.derivative c.G δ)
    WallStrain.absoluteFlux c u u.n δ t / δ ≤
      2/√15 * δ^((3:ℝ)/2) * WallStrain.X c u t * √(Lifted.gradient c u.n g t) :=
  Proofs.wall_strain_density c u hu δ hδ t ht

/-- Time Cauchy first uses the projected gradient, then the full P moment. -/
theorem wall_strain_time (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (T : ℝ) (hT : 0 < T) :
    let Z := avg (normSq c (fluct c u.ζ)) T
    let P := avg (gradSq c u.ζ) T
    let W := WallStrain.W c u T
    ContinuousOn (WallStrain.X c u) (Ici 0) ∧
    W^2 = avg (fun t => WallStrain.X c u t ^ 2) T ∧
    W^2 ≤ 2/(3*π)*√(Z * avg (projectedGrad c u.ζ) T) ∧
    2/(3*π)*√(Z * avg (projectedGrad c u.ζ) T) ≤ 2/(3*π)*√(Z*P) :=
  Proofs.wall_strain_time c u hu T hT

/-- A.6. Equal coefficients, with the exact two time endpoints in the PV estimate. Here `μ = D`. -/
theorem strain_pv_window (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (δ : ℝ) (hδ : layer δ) (T : ℝ) (hT : 0 < T) :
    let q := u.ζ-u.n
    let b := Lifted.offset (-c.G) (Edge.profile (-c.G) δ)
    c.nu (avg (flux c u)) T ≤ 1/(2*δ) + δ^3*(WallStrain.W c u T/c.D)^2/15 +
      (Lifted.endpoint c q b T-Lifted.endpoint c q b 0)/(T*c.D*c.G^2) :=
  Proofs.strain_pv_window c u hu he δ hδ T hT

/-- A.8. The corresponding estimate from the density lift at arbitrary diffusivities. -/
theorem strain_density_window (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (δ : ℝ) (hδ : layer δ) (T : ℝ) (hT : 0 < T) :
    let b := Lifted.offset c.G (Edge.profile c.G δ)
    avg (flux c u) T/(c.D*c.G) ≤ 1/(2*δ) - 1 + δ^3*(WallStrain.W c u T/c.D)^2/15 +
      (c.G^2-Lifted.densityEnd c u b 0)/(T*c.D*c.G^2) :=
  Proofs.strain_density_window c u hu δ hδ T hT

/-- A.6. The projected vorticity and full gradient moments have
the stated limiting ceilings at equal diffusivities. -/
theorem strain_equal_moments (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) :
    Upper (avg (normSq c (fluct c u.ζ))) (c.G^2/4) ∧
    Upper (avg (gradSq c u.ζ)) (c.α*c.G^2/(16*c.D)) :=
  Proofs.strain_equal_moments c u hu he ha

/-- A.6. The actual time average is controlled by the two separate upper limits. Here `μ = D` and `α > 0`. -/
theorem strain_equal_limit (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) :
    let Z := limsup (avg (normSq c (fluct c u.ζ))) atTop
    let P := limsup (avg (gradSq c u.ζ)) atTop
    let W := √(2/(3*π))*(Z*P)^((1:ℝ)/4)
    Upper (WallStrain.W c u) W ∧
    W/c.D ≤ √(1/(3*π))/2*(c.G/c.D)*c.R^((1:ℝ)/4) ∧
    ∀ δ, layer δ → Upper (c.nu (avg (flux c u))) (1/(2*δ)+δ^3*(W/c.D)^2/15) :=
  Proofs.strain_equal_limit c u hu he ha

/-- A.6. The projected work pairing and the energy cost bound the full vorticity dissipation before taking the upper limit. Here `μ = D` and `α > 0`. -/
theorem strain_coupled_window (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) (T : ℝ) (hT : 0 < T) :
    let Z := avg (normSq c (fluct c u.ζ)) T
    let P := avg (gradSq c u.ζ) T
    let E := c.G*avg (flux c u) T + energy c u 0/T
    let B := -c.α*avg (mean c (Lifted.w c u * fluct c u.ζ)) T
    c.α*avg (normSq c (Lifted.w c u)) T ≤ E ∧
    c.D*P ≤ B + normSq c u.ζ 0/(2*T) ∧ B ≤ √c.α*√E*√Z :=
  Proofs.strain_coupled_window c u hu he ha T hT

/-- A.6. Coupling before solving the power inequality, including zero flux. Here `μ = D` and `α > 0`. -/
theorem strain_coupled_limit (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) :
    let Z := limsup (avg (normSq c (fluct c u.ζ))) atTop
    let P := limsup (avg (gradSq c u.ζ)) atTop
    let L := limsup (avg (flux c u)) atTop
    let D := layerConstant * (2/(3*π))^((1:ℝ)/4)
    c.D*P ≤ √(c.α*c.G*L*Z) ∧ √(c.α*c.G*L*Z) ≤ 1/2*√c.α*c.G^((3:ℝ)/2)*√L ∧
    L ≤ D*c.G*√c.D*(Z*P)^((1:ℝ)/8) ∧
    D*c.G*√c.D*(Z*P)^((1:ℝ)/8) ≤
      D*2^(-(3:ℝ)/8)*c.D^((3:ℝ)/8)*c.α^((1:ℝ)/16)*c.G^((23:ℝ)/16)*L^((1:ℝ)/16) :=
  Proofs.strain_coupled_limit c u hu he ha

/-- A.8. The per-window strain bound has an error tending to zero. -/
theorem strain_error (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (ha : 0 < c.α) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ T > 0, 0 ≤ e T ∧
      WallStrain.W c u T ≤ 1/√(3*π)*c.R^((1:ℝ)/4)*√(Variant.Q c u T) + e T :=
  Proofs.strain_error c u hu ha

/-- A.8. Use the same maximizing windows for the two upper limits.
Finiteness is explicit for the conditionally complete real line. -/
theorem strain_common_sequence (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (ha : 0 < c.α) (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) (hT : Tendsto t atTop atTop)
    (hf : Tendsto (avg (flux c u) ∘ t) atTop (𝓝 (limsup (avg (flux c u)) atTop))) :
    let L := limsup (avg (flux c u)) atTop
    let W := limsup (WallStrain.W c u ∘ t) atTop
    let Q := limsup (Variant.Q c u ∘ t) atTop
    IsBoundedUnder (· ≤ ·) atTop (Variant.Q c u ∘ t) ∧
    IsBoundedUnder (· ≤ ·) atTop (WallStrain.W c u ∘ t) ∧
    0 ≤ W ∧ 0 ≤ Q ∧ √Q ≤ c.G/2 + c.d*√(c.G*L/c.D) ∧
    W ≤ 1/√(3*π)*c.R^((1:ℝ)/4)*√Q ∧
    (∀ δ, layer δ → 1+L/(c.D*c.G) ≤ 1/(2*δ)+δ^3*(W/c.D)^2/15) ∧
    L ≤ layerConstant*c.G*√(c.D*W) ∧ L^2 ≤ c.a^2+c.b^2*√L :=
  Proofs.strain_common_sequence c u hu ha t ht hT hf

/-- The strain summand is the restriction of the even real profile to π times
the positive integers. The two inverse powers use a positive scale. -/
theorem strain_profile (k : ℝ) (hk : 0 < k) :
    StrainTransform.profile k 0 = 0 ∧
    (∀ x, StrainTransform.profile k (-x) = StrainTransform.profile k x) ∧
    (∀ x, StrainTransform.profile k x = k^2*x^2 / (x^2+k^2)^((5:ℝ)/2) ∧
      StrainTransform.profile k x = k^2*StrainTransform.kernel 1 k x -
        k^4*StrainTransform.kernel 2 k x) ∧
    HasSum (fun i : ℕ => StrainTransform.profile k (↑(i+1)*π)) (strainSum k) :=
  Proofs.strain_profile k hk

/-- The elementary estimate for small poloidal frequencies. -/
theorem strain_small_frequency (k : ℝ) (hk : k ∈ Ioc (0:ℝ) 1) :
    HasSum (fun i : ℕ => 1 / (↑(i+1):ℝ)^3) StrainTransform.zetaThree ∧
    StrainTransform.zetaThree < 3/2 ∧
    strainSum k ≤ k^2*StrainTransform.zetaThree/π^3 ∧
    k^2*StrainTransform.zetaThree/π^3 < 3/(2*π^3) ∧
    3/(2*π^3) < 1/(3*π) :=
  Proofs.strain_small_frequency k hk

/-- Convergence and positivity for the three orders in the transform. -/
theorem strain_bessel_integral (n : ℕ) (hn : n ≤ 2) (z : ℝ) (hz : 0 < z) :
    IntegrableOn (StrainTransform.integrand n z) (Ioi (0:ℝ)) ∧
    0 < StrainTransform.K n z :=
  Proofs.strain_bessel_integral n hn z hz

/-- Integration of the hyperbolic derivative, including the vanishing boundary term. -/
theorem strain_bessel_parts (z : ℝ) (hz : 0 < z) :
    let E := fun v => Real.exp (-z*Real.cosh v)
    Tendsto (fun v => Real.sinh v * E v) atTop (𝓝 0) ∧
    IntegrableOn (fun v => E v * Real.sinh v ^ 2) (Ioi (0:ℝ)) ∧
    (∫ v in Ioi (0:ℝ), E v * Real.sinh v ^ 2) = StrainTransform.K 1 z / z :=
  Proofs.strain_bessel_parts z hz

/-- The order-two recurrence in the normalization of the paper. -/
theorem strain_bessel_recurrence (z : ℝ) (hz : 0 < z) :
    StrainTransform.K 2 z = StrainTransform.K 0 z + 2/z*StrainTransform.K 1 z :=
  Proofs.strain_bessel_recurrence z hz

/-- The intermediate bounds leading to the strict sign of the correction. -/
theorem strain_bessel_sign (z : ℝ) (hz : 0 < z) :
    (∀ v ≥ (0:ℝ), Real.cosh v - 1 ≤ 1/2 * Real.sinh v ^ 2) ∧
    StrainTransform.K 1 z - StrainTransform.K 0 z ≤ StrainTransform.K 1 z / (2*z) ∧
    (1/2 < z → StrainTransform.K 1 z ≤ 2*z*StrainTransform.K 0 z / (2*z-1)) ∧
    (3/2 < z → StrainTransform.K 1 z < z * StrainTransform.K 0 z) :=
  Proofs.strain_bessel_sign z hz

/-- The real kernels and their oscillatory integrands are integrable at
every angular frequency. -/
theorem strain_transform_integrable (k : ℝ) (hk : 0 < k) :
    ∀ f ∈ ({StrainTransform.kernel 1 k, StrainTransform.kernel 2 k,
      StrainTransform.profile k} : Set (ℝ → ℝ)), Integrable f ∧
      ∀ ω, Integrable (fun x : ℝ => (f x:ℂ)*StrainTransform.oscillation ω x) :=
  Proofs.strain_transform_integrable k hk

/-- Angular Fourier transform of the inverse three-halves power. -/
theorem strain_transform_three (k ω : ℝ) (hk : 0 < k) (hω : ω ≠ 0) :
    StrainTransform.transform (StrainTransform.kernel 1 k) ω =
      Complex.ofReal (2*|ω|/k*StrainTransform.K 1 (k*|ω|)) :=
  Proofs.strain_transform_three k ω hk hω

/-- Angular Fourier transform of the inverse five-halves power. -/
theorem strain_transform_five (k ω : ℝ) (hk : 0 < k) (hω : ω ≠ 0) :
    StrainTransform.transform (StrainTransform.kernel 2 k) ω =
      Complex.ofReal (2*ω^2/(3*k^2)*StrainTransform.K 2 (k*|ω|)) :=
  Proofs.strain_transform_five k ω hk hω

/-- The nonzero Fourier values of the complete strain profile. -/
theorem strain_transform_profile (k ω : ℝ) (hk : 0 < k) (hω : ω ≠ 0) :
    let z := k*|ω|
    StrainTransform.transform (StrainTransform.profile k) ω =
      Complex.ofReal ((2:ℝ)/3*z*(StrainTransform.K 1 z - z*StrainTransform.K 0 z)) :=
  Proofs.strain_transform_profile k ω hk hω

/-- The zero-frequency mass and the positive half-line integral. -/
theorem strain_transform_zero (k : ℝ) (hk : 0 < k) :
    StrainTransform.transform (StrainTransform.profile k) 0 = (2:ℂ)/3 ∧
    (∫ x in Ioi (0:ℝ), StrainTransform.profile k x) = 1/3 :=
  Proofs.strain_transform_zero k hk

/-- Sign at the sampled nonzero frequencies, in the large-scale regime. -/
theorem strain_sample_sign (k : ℝ) (hk : 1 ≤ k) (l : ℕ) (hl : 1 ≤ l) :
    (StrainTransform.transform (StrainTransform.profile k) (2*l)).re < 0 :=
  Proofs.strain_sample_sign k hk l hl

/-- Poisson summation on the π lattice. The correction is absolutely
summable for every fixed positive k, with both signs paired. -/
theorem strain_poisson (k : ℝ) (hk : 0 < k) :
    let F := StrainTransform.transform (StrainTransform.profile k)
    let a := fun i : ℕ => F (2*↑(i+1))
    Summable (fun i => ‖a i‖) ∧
    (↑(strainSum k):ℂ) = (1/(2*(π:ℂ)))*F 0 + (1/(π:ℂ))*(∑' i, a i) ∧
    strainSum k = 1/(3*π) + 1/π*(∑' i, (a i).re) :=
  Proofs.strain_poisson k hk

/-- The strict Poisson correction for k at least one. -/
theorem strain_poisson_strict (k : ℝ) (hk : 1 ≤ k) :
    (∑' i : ℕ, (StrainTransform.transform (StrainTransform.profile k) (2*↑(i+1))).re) < 0 ∧
    strainSum k < 1/(3*π) :=
  Proofs.strain_poisson_strict k hk

/-- Rescaling the summand and identifying the limiting real integral. -/
theorem strain_scaled_limit :
    let g := fun y : ℝ => y^2/(1+y^2)^((5:ℝ)/2)
    (∀ k : ℝ, 0 < k → strainSum k = 1/k * ∑' i : ℕ, g (↑(i+1)*π/k)) ∧
    IntegrableOn g (Ioi (0:ℝ)) ∧
    Tendsto strainSum atTop (𝓝 (1/π * ∫ y in Ioi (0:ℝ), g y)) ∧
    1/π * (∫ y in Ioi (0:ℝ), g y) = 1/(3*π) :=
  Proofs.strain_scaled_limit

/-- Dirichlet Poincaré on the unit interval for a continuous representative
with square-integrable weak derivative. -/
theorem weak_poincare (f g : ℝ → ℝ) (hf : Lifted.Trace 0 f g) :
    π^2 * Lifted.cost f ≤ Lifted.cost g :=
  Proofs.weak_poincare f g hf

/-- The same comparison for the shifted field. The radial derivative
of the offset is weak, and the radial traces agree at both ends. -/
theorem shifted_poincare (c : Params) (f : Field) (hf : smooth f)
    (hw : ∀ t ≥ 0, ∀ x ∈ ({0,1} : Set ℝ), ∀ y, f t x y = 0)
    (A : ℝ) (τ d : ℝ → ℝ) (h : Lifted.Trace A τ d) (t : ℝ) (ht : 0 ≤ t) :
    let b := Lifted.offset A τ
    let g := Lifted.slope A d
    π^2 * normSq c (Lifted.shifted f b) t ≤ normSq c (dx f - Lifted.radial g) t ∧
    normSq c (dx f - Lifted.radial g) t ≤ Lifted.gradient c f g t :=
  Proofs.shifted_poincare c f hf hw A τ d h t ht

/-- A.1, step 2. The one-end Wirtinger estimate on the two layers for
the full lifted density, including the case of meeting layers. -/
theorem density_one_end (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (δ : ℝ) (hδ : layer δ) (t : ℝ) (ht : 0 ≤ t) :
    let b := Lifted.offset c.G (Edge.profile c.G δ)
    let g := Lifted.slope c.G (Edge.derivative c.G δ)
    let θ := Lifted.shifted u.n b
    let q := dx u.n - Lifted.radial g
    Edge.band δ (zonal c (θ*θ) t) ≤ 4*δ^2/π^2*Edge.band δ (zonal c (q*q) t) ∧
    Edge.band δ (zonal c (q*q) t) ≤ normSq c q t :=
  Proofs.density_one_end c u hu δ hδ t ht

/-- A.1, step 2. The intermediate radial derivative estimates and the
Young inequality on the actual density-layer drift. -/
theorem density_layer_young (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (δ : ℝ) (hδ : layer δ) (t : ℝ) (ht : 0 ≤ t) :
    let d := Edge.derivative c.G δ
    let b := Lifted.offset c.G (Edge.profile c.G δ)
    let g := Lifted.slope c.G d
    let H := Lifted.gradient c u.n g t
    let I := c.G/(2*δ)*(4*δ^2/π^2) * √(normSq c (dx (dy u.φ)) t) *
      √(normSq c (dx u.n - Lifted.radial g) t)
    let J := c.G*δ/π^2 * √(normSq c u.ζ t) * √H
    |Lifted.drift c u u.n d b t| ≤ I ∧ I ≤ J ∧
    J ≤ c.D/4*H + c.G^2*δ^2/(π^4*c.D)*normSq c u.ζ t :=
  Proofs.density_layer_young c u hu δ hδ t ht

/-- A.1. Explicit bound from the differential inequality at the specified width. -/
theorem layer_gronwall (c : Params) (u : Fields) (hu : Solution c u .stressFree) :
    let δ := min (1/2) (π^2*√(c.D*c.μ)/(√2*c.G))
    let b := Lifted.offset c.G (Edge.profile c.G δ)
    let θ := Lifted.shifted u.n b
    let E := fun t => (normSq c θ t + gradSq c u.φ t)/2
    let a := min c.D c.μ * π^2
    let B := c.D*c.G^2/(2*δ)/a
    0 < a ∧ ∀ t ≥ 0,
      π^2*gradSq c u.φ t ≤ normSq c u.ζ t ∧
      E t ≤ B + (E 0-B)*Real.exp (-a*t) ∧
      energy c u t ≤ 2*max (E 0) B + Lifted.cost b :=
  Proofs.layer_gronwall c u hu

/-- A.1. Enstrophy control using the projected density pairing. -/
theorem enstrophy_young (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 ≤ t) :
    π^2*normSq c u.ζ t ≤ gradSq c u.ζ t ∧
    c.α*|mean c (fluct c u.ζ*fluct c u.n) t| ≤
      c.μ*π^2/2*normSq c u.ζ t + c.α^2/(2*c.μ*π^2)*normSq c u.n t :=
  Proofs.enstrophy_young c u hu t ht

/-- A.1. Feed any uniform energy bound into the enstrophy balance. -/
theorem enstrophy_gronwall (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (M : ℝ) (hM : ∀ t ≥ 0, energy c u t ≤ M) :
    let a := c.μ*π^2
    let B := 2*c.α^2*M/a^2
    ∀ t ≥ 0, normSq c u.ζ t ≤ B + (normSq c u.ζ 0-B)*Real.exp (-a*t) :=
  Proofs.enstrophy_gronwall c u hu M hM

/-- A.1. The pointwise decomposition into the clipped part and the two
excursions. Even their closed supports in the channel are disjoint. -/
theorem clipped_decomposition (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 ≤ t) :
    let a := Lifted.above c u
    let b := Lifted.below c u
    let q := Excursions.clipped c u
    (∀ x ∈ Icc (0:ℝ) 1, ∀ y, q t x y ∈ Icc (-c.G) 0 ∧
      u.pv c t x y = q t x y + (a t x y - b t x y)) ∧
    (∀ x ∈ ({0,1} : Set ℝ), ∀ y, a t x y = 0 ∧ b t x y = 0) ∧
    Disjoint (Excursions.supportCell a t) (Excursions.supportCell b t) :=
  Proofs.clipped_decomposition c u hu t ht

/-- A.1. Popoviciu's inequality for each poloidal slice and its integrated
version for an essentially bounded radial probability density. -/
theorem clipped_variance (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (p : ℝ → ℝ) (hp : Weight.Admissible p) (t : ℝ) (ht : 0 ≤ t) :
    let v := fluct c (Excursions.clipped c u)
    (∀ x ∈ Icc (0:ℝ) 1, zonal c (v*v) t x ≤ c.G^2/4) ∧
    IntegrableOn (fun x => p x*zonal c (v*v) t x) (Icc (0:ℝ) 1) ∧
    mean c (radialWeight p (v*v)) t ≤ c.G^2/4 :=
  Proofs.clipped_variance c u hu p hp t ht

/-- A.1. The two excursions have zero radial trace in the H¹ sense
and their weak gradients have zero pairing. -/
theorem excursion_derivatives (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 ≤ t) :
    let q := u.pv c
    let a := Excursions.upperPart c u
    let b := Excursions.lowerPart c u
    let r := Excursions.residualPart c u
    Excursions.ZeroTrace c t (Lifted.above c u) (a (dx q)) (a (dy q)) ∧
    Excursions.ZeroTrace c t (Lifted.below c u) (b (dx q)) (b (dy q)) ∧
    Excursions.ZeroTrace c t (Excursions.residual c u) (r (dx q)) (r (dy q)) ∧
    mean c (a (dx q)*b (dx q) + a (dy q)*b (dy q)) t = 0 ∧
    Excursions.loss c u Excursions.residualPart t =
      Excursions.loss c u Excursions.upperPart t + Excursions.loss c u Excursions.lowerPart t :=
  Proofs.excursion_derivatives c u hu t ht

/-- A.1. Testing the advection and diffusion against the exact excursions. -/
theorem excursion_tests (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 ≤ t) :
    let q := u.pv c
    let a := Lifted.above c u
    let b := Lifted.below c u
    let r := Excursions.residual c u
    mean c (jac u.φ q * a) t = 0 ∧ mean c (jac u.φ q * b) t = 0 ∧
    mean c (jac u.φ q * r) t = 0 ∧
    mean c (a*lap q) t = -Excursions.loss c u Excursions.upperPart t ∧
    mean c (b*lap q) t = Excursions.loss c u Excursions.lowerPart t ∧
    mean c (r*lap q) t = -Excursions.loss c u Excursions.residualPart t :=
  Proofs.excursion_tests c u hu t ht

/-- The exact loss rates of the two excursions for equal diffusivities. -/
theorem excursion_rates (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => normSq c (Lifted.above c u) s/2)
      (-c.D*Excursions.loss c u Excursions.upperPart t) t ∧
    HasDerivAt (fun s => normSq c (Lifted.below c u) s/2)
      (-c.D*Excursions.loss c u Excursions.lowerPart t) t :=
  Proofs.excursion_rates c u hu he t ht

/-- A.1. The storage derivative and instantaneous forcing estimate
for arbitrary positive viscosity and diffusivity. -/
theorem excursion_rate (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 < t) :
    let H := Excursions.loss c u Excursions.residualPart
    let S := mean c (Excursions.residual c u * lap u.n)
    HasDerivAt (Excursions.stored c u) (-c.μ*H t + (c.μ-c.D)*S t) t ∧
    |S t| ≤ √(H t)*√(gradSq c u.n t) :=
  Proofs.excursion_rate c u hu t ht

/-- A.1. Average with the actual initial excursion storage. The last
inequality is valid also at a zero gradient moment. -/
theorem excursion_window (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (T : ℝ) (hT : 0 < T) :
    let H := Excursions.loss c u Excursions.residualPart
    let X := √(avg H T)
    let Y := √(avg (gradSq c u.n) T)
    let C := Excursions.stored c u 0
    ContinuousOn H (Ici 0) ∧ X^2 = avg H T ∧
    c.μ*X^2 ≤ |c.μ-c.D| * avg (fun s => √(H s)*√(gradSq c u.n s)) T + C/T ∧
    c.μ*X^2 ≤ |c.μ-c.D| * Y*X + C/T ∧ X ≤ |c.μ-c.D| * Y/c.μ + √(C/(c.μ*T)) :=
  Proofs.excursion_window c u hu T hT

/-- A.1. Non-zonal Poincaré on the residual and contraction of its gradient. -/
theorem excursion_projection (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 ≤ t) :
    c.κ^2 * normSq c (fluct c (Excursions.residual c u)) t ≤ Excursions.projectedLoss c u t ∧
    Excursions.projectedLoss c u t ≤ Excursions.loss c u Excursions.residualPart t :=
  Proofs.excursion_projection c u hu t ht

/-- Projected excursion estimate and Minkowski with the exact storage. -/
theorem excursion_ceiling (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (T : ℝ) (hT : 0 < T) :
    let R := √(avg (normSq c (fluct c (Excursions.residual c u))) T)
    let C := Excursions.stored c u 0
    let B := c.d*√((c.G*avg (flux c u) T + energy c u 0/T)/c.D) + √(C/(c.μ*T))/c.κ
    R ≤ B ∧ √(Variant.Q c u T) ≤ c.G/2 + R ∧ √(Variant.Q c u T) ≤ c.G/2 + B :=
  Proofs.excursion_ceiling c u hu T hT

/-- Appendix A.2. The normalized square converges at each positive frequency. Here `μ = D`. -/
theorem dome_modal_limit (c : Params) (he : c.μ = c.D) (r k : ℝ)
    (hr : r ∈ Ioo (0:ℝ) 1) (hk : 0 < k) :
    let s := π^2+k^2
    Tendsto (fun R => (modeNL (Neutral.atRatio c R) r s k/√(R*c.D*c.D))^2)
      atTop (𝓝 (Neutral.squareLimit r (k^2))) ∧
    Neutral.squareLimit r (k^2) =
      (1+s)^3/k^2*(1-((1+(2*r-1)*s)/(1+s))^2) :=
  Proofs.dome_modal_limit c he r k hr hk

/-- Location of the continuous linear minimum, the matching weight and
the strict increase above the minimum in the factored identity. -/
theorem dome_stationary :
    let T := Neutral.stationary
    let s := π^2+T
    let r := Neutral.matching s
    let L := fun t : ℝ => (1+π^2+t)^3/t
    s = (3*π^2+1)/2 ∧ 1+s = 3/2*(1+π^2) ∧
    r = (3*π^2-1)/(2*(3*π^2+1)) ∧
    (∀ t > 0, 1+(2*r-1)*(π^2+t) = -(t-T)/s) ∧
    (∀ t > 0, t ≠ T → L T < L t ∧ Neutral.squareLimit r T < Neutral.squareLimit r t) :=
  Proofs.dome_stationary

/-- The discrete matching weight and the positive-coefficient expansion of F. -/
theorem dome_discrete_formula :
    let r := Neutral.matching (π^2+4)
    let d := r/(1-r)
    r = (π^2+3)/(2*(π^2+4)) ∧ d = (π^2+3)/(π^2+5) ∧
    1+(2*r-1)*(π^2+4) = 0 ∧
    (∀ t > 0, let s := π^2+t
      Dome.F t = 4*s*(1+d*(1+s))*(1+s)/((1+d)^2*t)) ∧
    ∃ a b c d : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      ∀ t > 0, Dome.F t = a/t+b+c*t+d*t^2 :=
  Proofs.dome_discrete_formula

/-- Both comparison functions are strictly convex on their full domains. -/
theorem dome_convex :
    StrictConvexOn ℝ (Ioi (0:ℝ)) Dome.F ∧ StrictConvexOn ℝ (Ioi (0:ℝ)) Dome.H :=
  Proofs.dome_convex

/-- The rational margins for the matching weight. -/
theorem dome_discrete_margins :
    π^2 ∈ Ioo (986/100:ℝ) (988/100) ∧
    1400 < Dome.F 1 ∧ Dome.F 4 = (5+π^2)^3/4 ∧ Dome.F 4 < 830 ∧ 850 < Dome.F 9 ∧
    (∀ k : ℕ, 1 ≤ k → k ≠ 2 → Dome.F 4 < Dome.F ((k:ℝ)^2)) ∧
    ∀ j : ℕ, 2 ≤ j → ∀ k : ℝ, 0 < k → Dome.F (k^2) <
      Neutral.coupled (Neutral.matching (π^2+4)) (spectrum j k) k ^ 2 :=
  Proofs.dome_discrete_margins

/-- The 6/13 comparison increases with s and dominates the rational function H. Here `μ = D`, `α > 0` and `R ≤ 50`. -/
theorem dome_ray_bound (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (hR : c.R ≤ 50) (k : ℝ) (hk : 0 < k) :
    let Q := fun s => (modeNL c (6/13) s k / √(c.α*c.D))^2
    (6/13:ℝ)/(1-6/13) = 6/7 ∧ 197/20 < π^2 ∧
    StrictMonoOn Q (Ioi 0) ∧ ∀ j : ℕ, 1 ≤ j → Dome.H (k^2) ≤ Q (spectrum j k) :=
  Proofs.dome_ray_bound c he ha hR k hk

/-- The exact discrete minimum of H, including its strict margin over the ray. -/
theorem dome_ray_margins :
    1500 < Dome.H 1 ∧ Dome.H 4 ∈ Ioo (1025:ℝ) 1040 ∧ 1100 < Dome.H 9 ∧
    32^2 < Dome.H 4 ∧ IsLeast (Set.range (fun i : ℕ => Dome.H ((↑(i+1):ℝ)^2))) (Dome.H 4) ∧
    ∀ k : ℕ, 1 ≤ k → k ≠ 2 → Dome.H 4 < Dome.H ((k:ℝ)^2) :=
  Proofs.dome_ray_margins

/-- Theorem 1(1), second consequence. Let `μ = D = ν`, `α > 0`, `R ≤ 50` and `G = 32√(αν)`, at period `2π`. For every smooth global solution with stress-free
walls the energy decays exponentially, and the normalized transport tends to one. -/
theorem dome_ray_decay (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) (hL : c.Ly = 2*π) (hR : c.R ≤ 50)
    (hG : c.G = 32*√(c.α*c.D)) : Decay c u :=
  Proofs.dome_ray_decay c u hu he ha hL hR hG

/-- The real neutral-root equations, including both squared identities. Here `μ = D` and `α > 0`. -/
theorem dome_neutral_squares (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (s k ω : ℝ) (hs : 0 < s) (hk : 0 < k)
    (hz : Neutral.Eigen c s k (Complex.I*(ω:ℂ))) :
    ω = -(k*c.G*c.α)/(2*c.D*s^2+c.α*(1+s)) ∧
    ω^2 = c.D*c.α*(1+s+s^2/c.R) ∧
    c.G^2*k^2 = c.D*c.α*(1+s+2*s^2/c.R)^2*(1+s+s^2/c.R) :=
  Proofs.dome_neutral_squares c he ha s k ω hs hk hz

/-- The continuous comparison used in the small-ratio integer minimum. -/
theorem dome_small_order :
    StrictMonoOn (fun k : ℝ => (π^2+k^2)^3/k) (Ioi (π/√5)) ∧
    π/√5 < 2 ∧ (π^2+1)^3 < (π^2+4)^3/2 ∧
    ∀ k : ℝ, 0 < k → ∀ j : ℕ, 1 < j →
      Neutral.small (spectrum 1 k) k < Neutral.small (spectrum j k) k :=
  Proofs.dome_small_order

/-- First-mode limit before passing to the small-ratio infimum. Here `μ = D`. -/
theorem dome_small_first (c : Params) (he : c.μ = c.D) :
    Tendsto (fun R => R/c.D * modeLinear (Neutral.atRatio c R) (π^2+1) 1)
      (𝓝[>] 0) (𝓝 (2*(1+π^2)^3)) :=
  Proofs.dome_small_first c he

/-- Decimal enclosures for the two limiting linear coefficients, the
continuous matching weight and the small-ratio obstruction. -/
theorem dome_decimals :
    (5+π^2)*√(5+π^2)/2 ∈ Ioo (2866943446/100000000:ℝ) (2866943447/100000000) ∧
    2*(1+π^2)^3 ∈ Ioo (2568445/1000:ℝ) (2568455/1000) ∧
    Neutral.matching (π^2+Neutral.stationary) ∈ Ioo (4673295/10000000:ℝ) (4673305/10000000) ∧
    Neutral.scalarLimit ∈ Ioo (95945/100000:ℝ) (95955/100000) :=
  Proofs.dome_decimals

/-- The fractional-power condition for adjacent ties and the two incompatible weights. -/
theorem dome_tie_formula (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 0 < h) :
    let s := π^2+((m:ℝ)*h)^2
    let t := π^2+(((m:ℝ)+1)*h)^2
    (Neutral.tie m h ↔ (1+t)/(1+s) = (((m:ℝ)+1)/m)^((2:ℝ)/3)) ∧
    Neutral.matching s ≠ Neutral.matching t ∧
    (Neutral.tie m h → ((m:ℝ)*h)^2 < Neutral.stationary ∧
      Neutral.stationary < (((m:ℝ)+1)*h)^2) :=
  Proofs.dome_tie_formula m hm h hh

/-- Exact individual-mode optimum and six-place upward enclosures at `R = 50` and period `10π/11`, for `μ = D` and `α > 0`. -/
theorem dome_short_optimum (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (hL : c.Ly = 10*π/11) (hR : c.R = 50) :
    let k := wave c 1
    let s := spectrum 1 k
    let f := fun r => modeNL c r s k / √(c.α*c.D)
    let r := Neutral.matching s
    k = 11/5 ∧ r ∈ Ioo (0:ℝ) 1 ∧
    (∀ w ∈ Ioo (0:ℝ) 1, f w ≤ f r ∧ (f w = f r ↔ w = r)) ∧
    f (6/13) ∈ Ioc (31962760/1000000:ℝ) (31962761/1000000) ∧
    f r ∈ Ioc (31963880/1000000:ℝ) (31963881/1000000) :=
  Proofs.dome_short_optimum c he ha hL hR

/-- The two-mode maximum is attained and remains uniformly below one near a tie. -/
theorem dome_tie_max (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 0 < h) (ht : Neutral.tie m h) :
    ∃ q ∈ Ioo (0:ℝ) 1, ∀ᶠ L : ℝ in 𝓝 (2*π/h), 0 < L ∧ ∀ c : Params, c.Ly = L →
      let g := fun (j : ℕ) (r : ℝ) => Neutral.coupled r (spectrum 1 (wave c j)) (wave c j)
      let f := fun r => min (g m r) (g (m+1) r) / threshold c Neutral.lead
      ∃ r ∈ Icc (0:ℝ) 1, IsMaxOn f (Icc 0 1) r ∧ f r < q :=
  Proofs.dome_tie_max m hm h hh ht

/-- A uniform inverse-square bound on the discriminant ratio and finiteness
of the exceptional set before any strict mode inequalities are imposed. -/
theorem dome_ratio_tail (c : Params) (ε : ℝ) (hε : 0 < ε) :
    (∃ C : ℝ, 0 < C ∧ allModes c (fun s k =>
      k^2 ≤ s ∧ 0 ≤ Dome.ratio c ε s k ∧ Dome.ratio c ε s k ≤ C/s^2)) ∧
    {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      1/2 < Dome.ratio c ε (spectrum p.1 (wave c p.2)) (wave c p.2)}.Finite :=
  Proofs.dome_ratio_tail c ε hε

/-- Both intermediate bounds in the explicit small-coupling estimate. -/
theorem dome_ratio_explicit (c : Params) (ha : 0 < c.α) (hu : c.α ≤ √(c.D*c.μ))
    (hG : c.G ≤ c.D*c.μ/c.α) :
    let ε := c.α^2/(c.D*c.μ)
    ε ∈ Ioc (0:ℝ) 1 ∧ 1/(2*π^4) < 1 ∧ allModes c (fun s k =>
      Dome.ratio c ε s k ≤ (k^2+4)/(4*s^3) ∧ (k^2+4)/(4*s^3) ≤ 1/(2*π^4)) :=
  Proofs.dome_ratio_explicit c ha hu hG

/-- The exact scaled scalar inequalities for all positive integer modes at j = 1. Here `μ = D`, `α > 0` and the period is `2π`. -/
theorem dome_scalar_mode (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (hL : c.Ly = 2*π) (ε : ℝ) (hε : 0 < ε) (hs : smallTest c ε) (m : ℕ) (hm : 1 ≤ m) :
    let b := Dome.beta c ε
    let s := π^2+(m:ℝ)^2
    Dome.scaledDrive c ^ 2 * (m:ℝ)^2 + (b+c.R^2)^2 ≤ 4*b*(s+c.R)*(s^2+c.R) :=
  Proofs.dome_scalar_mode c he ha hL ε hε hs m hm

/-- Selection of the limiting pair when the weights vary with the parameters. -/
theorem dome_scalar_subsequence (c : ℕ → Params) (ε : ℕ → ℝ)
    (he : ∀ n, (c n).μ = (c n).D) (ha : ∀ n, 0 < (c n).α)
    (hL : ∀ n, (c n).Ly = 2*π) (hε : ∀ n, 0 < ε n)
    (hs : ∀ n, smallTest (c n) (ε n)) (hR : Tendsto (fun n => (c n).R) atTop (𝓝 0)) :
    let g := fun n => Dome.scaledDrive (c n)
    let B := fun n => Dome.beta (c n) (ε n)
    let G := limsup g atTop
    (∃ C : ℝ, ∀ n, g n ≤ C ∧ B n ≤ C) ∧
    ∃ b : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (g ∘ φ) atTop (𝓝 G) ∧
      Tendsto (B ∘ φ) atTop (𝓝 b) ∧ 0 ≤ G ∧ 0 ≤ b ∧ (G ≠ 0 → 0 < b) ∧
      (G/(π^2+1)^3)^2 ≤
        let x := b/(π^2+1)^3
        min (4*x-x^2) ((4*Neutral.scalarRatio*x-x^2)/4) :=
  Proofs.dome_scalar_subsequence c ε he ha hL hε hs hR

/-- Crossing and monotonicity of the two limiting quadratic bounds. -/
theorem dome_scalar_crossing :
    let h := Neutral.scalarRatio
    let z := Neutral.crossing
    let f := fun x : ℝ => 4*x-x^2
    let g := fun x : ℝ => (4*h*x-x^2)/4
    h ∈ Ioo (206/100:ℝ) (210/100) ∧ z ∈ Ioo 2 (2*h) ∧
    f z = g z ∧ StrictMonoOn g (Icc 0 z) ∧ StrictAntiOn f (Ici z) ∧
    (∀ x ∈ Icc 0 z, g x ≤ f x) ∧ (∀ x ∈ Ici z, f x ≤ g x) ∧
    IsGreatest ((fun x => min (f x) (g x)) '' Ici 0) (4*z-z^2) :=
  Proofs.dome_scalar_crossing

/-- Modal inversion, cancellation of the cross term and the shape identity. -/
theorem dome_coordinates (c : Params) (r s : ℝ) (hs : 0 < s) (n φ : ℂ) :
    let q := -(s:ℂ)*φ-n
    let w := n-φ
    n = ((s:ℂ)*w-q)/(1+s) ∧ φ = -(q+w)/(1+s) ∧
    Dome.diagonal c r s q w = (1-r)*(c.D*s*‖n‖^2+c.D*s^2*‖φ‖^2+c.α*‖w‖^2) +
      r*c.D*s*‖q‖^2 ∧
    4*(1-r)*s*(1+r*s) = (1+s)^2*(1-((1+(2*r-1)*s)/(1+s))^2) :=
  Proofs.dome_coordinates c r s hs n φ

/-- Exact coercivity criterion for the coupled mode with a common relative margin. Here `μ = D` and `α > 0`. -/
theorem dome_coercivity (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (r s k : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (hs : 0 < s) (hk : 0 < k) :
    let A := ((1-r)/(1+s)+r)*c.D*s
    let B := (1-r)*(c.α+c.D*s^2/(1+s))
    ((∃ ρ ∈ Ico (0:ℝ) 1, ∀ q w : ℂ,
      |c.G*k/(1+s)*(star w*q).im| ≤ ρ*Dome.diagonal c r s q w) ↔
      c.G^2*k^2/(1+s)^2 < 4*A*B) ∧
    (c.G^2*k^2/(1+s)^2 < 4*A*B ↔ c.G < modeNL c r s k) :=
  Proofs.dome_coercivity c he ha r s k hr hs hk

/-- Pointwise sharp mixed-term fraction and its bound by the full lattice fraction. Here `μ = D` and `α > 0`. -/
theorem dome_fraction (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
    allModes c (fun s k => c.G / modeNL c r s k ≤ c.G / Neutral.energy c r ∧
      ∀ q w : ℂ, |c.G*k/(1+s)*(star w*q).im| ≤
        c.G / modeNL c r s k * Dome.diagonal c r s q w) :=
  Proofs.dome_fraction c he ha r hr

/-- The actual signed Fourier series for the flux and the derivative of the coupled functional, with the zonal remainder specified in physical space. Here `μ =
D`. -/
theorem dome_balance (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (t : ℝ) (ht : 0 < t) :
    HasSum (fun z : SkewFlux.Index =>
      -SkewFlux.waveNumber c z.1 / (1+SkewFlux.eigenvalue c z) *
      (star (SkewFlux.coeff c (Lifted.w c u) t z)*SkewFlux.coeff c (SkewFlux.q c u) t z).im)
      (flux c u t) ∧
    0 ≤ Dome.zonalLoss c u r t ∧ Summable (Dome.loss c u r t) ∧
    HasDerivAt (Dome.coupled c u r)
      (c.G*flux c u t - (∑' z, Dome.loss c u r t z) - Dome.zonalLoss c u r t) t :=
  Proofs.dome_balance c u hu he r hr t ht

/-- The explicit Poincaré decay rate in the coupled differential inequality. Here `μ = D` and `α > 0`. -/
theorem dome_rate (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1)
    (hG : c.G < Neutral.energy c r) (t : ℝ) (ht : 0 < t) :
    deriv (Dome.coupled c u r) t ≤
      -2*c.D*π^2*(1-c.G/Neutral.energy c r)*Dome.coupled c u r t :=
  Proofs.dome_rate c u hu he ha r hr hG t ht

/-- Exact derivative with the scalar weight and no advective terms. -/
theorem dome_weighted_balance (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (ε t : ℝ) (hε : 0 < ε) (ht : 0 < t) :
    HasDerivAt (Dome.weighted c u ε)
      (ε*c.G*flux c u t - ε*c.D*gradSq c u.n t - c.μ*normSq c u.ζ t +
        c.α*mean c ((fluct c u.φ - ε • fluct c u.n)*Lifted.w c u) t) t :=
  Proofs.dome_weighted_balance c u hu ε t hε ht

/-- Scalar weighted modal form and exact squared modulus of the mixed coefficient. -/
theorem dome_weighted_mode (c : Params) (ε s k : ℝ) (n φ : ℂ) :
    let a : ℂ := ↑(c.α*(1+ε))-Complex.I*↑(ε*c.G*k)
    ‖a‖^2 = ε^2*c.G^2*k^2+c.α^2*(1+ε)^2 ∧
    ε*c.G*(-(star n*(Complex.I*k*φ)).re) - ε*c.D*s*‖n‖^2 - c.μ*s^2*‖φ‖^2 +
      c.α*(star (φ-(ε:ℂ)*n)*(n-φ)).re =
      (star n*(a*φ)).re - ε*(c.D*s+c.α)*‖n‖^2 - (c.μ*s^2+c.α)*‖φ‖^2 :=
  Proofs.dome_weighted_mode c ε s k n φ

/-- Reality of the physical field pairs the two signs of each frequency. -/
theorem dome_signed_pairs (c : Params) (f : Field) (t : ℝ) (m : ℤ) (i : ℕ) :
    SkewFlux.coeff c f t (-m,i) = star (SkewFlux.coeff c f t (m,i)) ∧
    ‖SkewFlux.coeff c f t (m,i)‖^2 + ‖SkewFlux.coeff c f t (-m,i)‖^2 =
      2*‖SkewFlux.coeff c f t (m,i)‖^2 :=
  Proofs.dome_signed_pairs c f t m i

/-- A uniform differential inequality for the scalar functional itself. -/
theorem dome_weighted_rate (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (ε : ℝ) (hε : 0 < ε) (hs : smallTest c ε) :
    ∃ ρ ∈ Ico (0:ℝ) 1, ∀ t > 0, deriv (Dome.weighted c u ε) t ≤
      -2*min c.D c.μ*π^2*(1-ρ)*Dome.weighted c u ε t :=
  Proofs.dome_weighted_rate c u hu ε hε hs

/-- Each scalar curve uses the infimum over the full lattice. It certifies
all strictly smaller positive drives, and any certified drive is at most it. -/
theorem dome_scalar_threshold (c : Params) (ε : ℝ) (hε : 0 < ε) :
    (c.G < threshold c (Dome.scalarMode c ε) → smallTest c ε) ∧
    (smallTest c ε → c.G ≤ threshold c (Dome.scalarMode c ε)) :=
  Proofs.dome_scalar_threshold c ε hε

/-- Figure 1(a). The scalar maximum is attained among the 122 weights and the unrounded sufficient threshold certifies decay at each sample. Here `μ = D =
0.001` and the period is `2π`. -/
theorem dome_figure_samples (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (hd : c.D = 1/1000) (hL : c.Ly = 2*π)
    (i : Fin 150) (hR : c.R = Dome.sampleR i) :
    (∃ j : Fin 122, IsGreatest (Set.range (fun l => threshold c (Dome.scalarMode c
      (Dome.sampleWeight l)))) (threshold c (Dome.scalarMode c (Dome.sampleWeight j)))) ∧
    (c.G < Dome.solid c → Decay c u) ∧
    (Neutral.linear c < c.G → Solution c ⟨0,0⟩ .stressFree ∧
      ∃ j m : ℕ, 1 ≤ j ∧ 1 ≤ m ∧ ∃ z : ℂ,
        Neutral.Eigen c (spectrum j (wave c m)) (wave c m) z ∧ 0 < z.re) :=
  Proofs.dome_figure_samples c u hu he hd hL i hR

/-- Figure 1(b). The dashed onset value is attained by mode (1,2), and both illustrated drives are above it. Here `μ = D = 0.001`, `R = 10000` and the period is
`2π`. -/
theorem dome_figure_onset (c : Params) (he : c.μ = c.D) (hd : c.D = 1/1000)
    (hL : c.Ly = 2*π) (hR : c.R = 10000) :
    Neutral.UniqueMin c (modeLinear c) 1 2 ∧
    Neutral.linear c ∈ Ioo (2876215/1000000:ℝ) (2876225/1000000) ∧
    Neutral.linear c < 16/5 ∧ Neutral.linear c < 10 :=
  Proofs.dome_figure_onset c he hd hL hR

/-- A.1. Passage of the two-wall Poincaré estimate to each weak gradient. -/
theorem excursion_poincare (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 ≤ t) :
    π^2 * normSq c (Lifted.above c u) t ≤ Excursions.loss c u Excursions.upperPart t ∧
    π^2 * normSq c (Lifted.below c u) t ≤ Excursions.loss c u Excursions.lowerPart t ∧
    normSq c (Excursions.residual c u) t = 2*Excursions.stored c u t :=
  Proofs.excursion_poincare c u hu t ht

/-- The exponential and its square are integrable on the positive time axis. -/
theorem excursion_integrals (c : Params) :
    let a := c.D*π^2
    let e := fun t => Real.exp (-a*t)
    MemLp e 1 (volume.restrict (Ioi 0)) ∧ MemLp e 2 (volume.restrict (Ioi 0)) ∧
    (∫ t in Ioi (0:ℝ), e t) = 1/a ∧ (∫ t in Ioi (0:ℝ), e t^2) = 1/(2*a) :=
  Proofs.excursion_integrals c

/-- A.1. Separate the two errors in the weighted variance. The factor on the mixed term includes the two equal cross terms. Here `μ = D`. -/
theorem excursion_errors (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (p : ℝ → ℝ) (hp : Weight.Admissible p) :
    let a := c.D*π^2
    let q := fluct c (u.pv c)
    let v := fluct c (Excursions.clipped c u)
    let w := fluct c (Excursions.residual c u)
    let A := mean c (radialWeight p (v*v))
    let B := mean c (radialWeight p (w*w))
    let J := mean c (radialWeight p (v*w))
    ∃ M : ℝ, 0 ≤ M ∧ (∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), p x ≤ M) ∧
      let K := 2*M*Excursions.stored c u 0
      ∀ t ≥ 0, mean c (radialWeight p (q*q)) t = A t + 2*J t + B t ∧
        J t ^ 2 ≤ A t * B t ∧ 0 ≤ B t ∧
        B t ≤ K*Real.exp (-(2*a)*t) ∧ 2*|J t| ≤ c.G*√K*Real.exp (-a*t) :=
  Proofs.excursion_errors c u hu he p hp

/-- A.1. The two time-averaged errors are separately of order one over T. Here `μ = D`. -/
theorem excursion_averages (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (p : ℝ → ℝ) (hp : Weight.Admissible p) :
    let a := c.D*π^2
    let q := fluct c (u.pv c)
    let v := fluct c (Excursions.clipped c u)
    let w := fluct c (Excursions.residual c u)
    let B := mean c (radialWeight p (w*w))
    let J := mean c (radialWeight p (v*w))
    ∃ M : ℝ, 0 ≤ M ∧ (∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), p x ≤ M) ∧
      let K := 2*M*Excursions.stored c u 0
      ∀ T > 0, avg B T ≤ K/(2*a*T) ∧
        2*avg (fun t => |J t|) T ≤ c.G*√K/(a*T) ∧
        avg (mean c (radialWeight p (q*q))) T ≤ c.G^2/4 + (c.G*√K+K/2)/(a*T) :=
  Proofs.excursion_averages c u hu he p hp

/-- Section 6. An initial derivative criterion implies monotone initial
potential vorticity and confinement for subsequent equal-diffusion evolution. -/
theorem initial_pv_monotone (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D)
    (hi : ∀ x ∈ Ioo (0:ℝ) 1, ∀ y, |dx (u.ζ-u.n) 0 x y| < c.G) :
    (∀ y, StrictMonoOn (fun x => u.pv c 0 x y) (Icc (0:ℝ) 1)) ∧
    ∀ t ≥ 0, ∀ x ∈ Icc (0:ℝ) 1, ∀ y, u.pv c t x y ∈ Icc (-c.G) 0 :=
  Proofs.initial_pv_monotone c u hu he hi

/-- Section 5.1. Integration of the finite slopes gives the required
traces with the correct signs on the left wall. -/
theorem master_traces (c : Params) (P : Profile) (h : P.Valid) :
    Lifted.Trace c.G (Combination.profile c.G P.a) (P.densitySlope c) ∧
    Lifted.Trace (-c.G) (Combination.profile (-c.G) P.b) (P.pvSlope c) ∧
    Lifted.offset c.G (Combination.profile c.G P.a) = Combination.offset P.a ∧
    Lifted.offset (-c.G) (Combination.profile (-c.G) P.b) = Combination.offset P.b :=
  Proofs.master_traces c P h

/-- The radial derivative of a shifted zonal field and the orthogonal
decompositions of its mass and gradient. -/
theorem master_zonal (c : Params) (f : Field) (hf : smooth f)
    (pf : ∀ t ≥ 0, ∀ x ∈ Icc (0:ℝ) 1, Function.Periodic (f t x) c.Ly)
    (a : Harmonics) (t : ℝ) (ht : 0 ≤ t) :
    let v := Lifted.shifted f (Combination.offset a)
    (∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt (zonal c v t)
      (zonal c (dx f) t x - cosSeries a x) (Icc 0 1) x) ∧
    normSq c f t = normSq c (fluct c f) t + Lifted.cost (zonal c f t) ∧
    gradSq c v t = projectedGrad c f t + Combination.zonalGradient c f a t :=
  Proofs.master_zonal c f hf pf a t ht

/-- The signed kinetic multiplier is allowed even when negative. Combining the resistive terms gives the factor in the physical form. Here `μ = D`. -/
theorem master_kinetic (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (P : Profile) (t : ℝ) (ht : 0 < t) :
    let n := fluct c u.n
    let φ := fluct c u.φ
    let w := Lifted.w c u
    let b := P.aE*(P.cφ-1)
    HasDerivAt (fun s => b*Variant.K c u s)
      (b*(-c.D*normSq c u.ζ t + c.α*mean c (φ*w) t)) t ∧
    P.aE+b = P.aE*P.cφ ∧
    P.aE*c.α*normSq c w t - b*c.α*mean c (φ*w) t =
      P.aE*c.α*mean c ((n-P.cφ • φ)*w) t ∧
    P.aE*c.G + P.aQ*c.G - P.lam = P.den c :=
  Proofs.master_kinetic c u hu he P t ht

/-- The full instantaneous identity before bounding variance and dropping the zonal terms. Here `μ = D`. -/
theorem master_balance (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (P : Profile) (h : P.Valid) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (Combination.B c u P)
      (P.den c * flux c u t + Combination.Z c u P t + P.form c u t -
        (c.D*P.cost + P.γ*P.variance c u t)) t :=
  Proofs.master_balance c u hu he P h t ht

/-- Nonnegativity of the zonal terms, continuity at time zero and
uniform absolute boundedness of the endpoint combination. -/
theorem master_endpoint (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (P : Profile) (h : P.Valid) :
    ContinuousOn (Combination.Z c u P) (Ici 0) ∧
    (∀ t ≥ 0, 0 ≤ Combination.Z c u P t) ∧
    ContinuousOn (Combination.B c u P) (Ici 0) ∧
    ∃ M : ℝ, 0 ≤ M ∧ (∀ t ≥ 0, |Combination.B c u P t| ≤ M) ∧
      ∀ T > 0, |(Combination.B c u P T - Combination.B c u P 0)/T| ≤ 2*M/T :=
  Proofs.master_endpoint c u hu P h

/-- The integrated balance with the actual endpoint difference, followed by the weighted variance bound. The zonal part is still present. Here `μ = D`. -/
theorem master_full_window (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (P : Profile) (h : P.Valid) :
    let B := Combination.B c u P
    let Z := Combination.Z c u P
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T > 0,
      let L := P.den c * avg (flux c u) T + avg Z T + avg (P.form c u) T
      L = c.D*P.cost + P.γ*avg (P.variance c u) T + (B T-B 0)/T ∧
      L ≤ c.D*P.cost + P.γ*c.G^2/4 + (B T-B 0)/T + C/T :=
  Proofs.master_full_window c u hu he P h

/-- The normalized finite-time inequality with the time-averaged sum over all positive modes and an explicit inverse-time error. Here `μ = D`. -/
theorem master_normalized (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (P : Profile) (h : P.Valid) (hd : 0 < P.den c) :
    Combination.numerator c P / P.den c = P.objective c ∧
    ∃ Q : ℕ → ℝ → ℝ, ∃ C : ℝ, 0 ≤ C ∧ (∀ m, ContinuousOn (Q m) (Ici 0)) ∧
      (∀ t ≥ 0, ∀ m : ℕ,
        let v := fun f i => SkewFlux.coeff c f t ((m:ℤ)+1,i)
        Tendsto (fun N => P.block c (wave c (m+1)) N (v u.n) (v (u.ζ-u.n))) atTop (𝓝 (Q m t))) ∧
      ∀ T > 0, HasSum (fun m => 2*avg (Q m) T) (avg (P.form c u) T) ∧
        P.den c * c.nu (avg (flux c u)) T ≤ Combination.numerator c P -
          (∑' m, 2*avg (Q m) T)/(c.D*c.G) + C/T :=
  Proofs.master_normalized c u hu he P h hd

/-- Strict radial growth and finiteness of the set below twice the critical square. Here `μ = D` and `α > 0`. -/
theorem onset_finite_modes (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
    StrictMonoOn (dissDet c.D c.α r) (Ioi 0) ∧
    (∀ B : ℝ, ∃ N : ℝ, ∀ j m : ℕ, 1 ≤ j → 1 ≤ m → N ≤ j+wave c m →
      B < Onset.modeDrive c r j m ^ 2) ∧
    {z : ℕ × ℕ | 1 ≤ z.1 ∧ 1 ≤ z.2 ∧
      Onset.modeDrive c r z.1 z.2 ^ 2 ≤ 2*Onset.critical c r ^ 2}.Finite :=
  Proofs.onset_finite_modes c he ha r hr

/-- Cosine matrix entry, scaled drift and complex diagonal entry. -/
theorem onset_entries (c : Params) (r h η k : ℝ) (hh : 0 < h) (n φ : ℕ → ℂ) :
    let P := Onset.profile c r h η
    (∀ i j : ℕ, cosEntry [(2,1)] i j =
      if i=0 ∧ j=0 then -1/2 else if i+2=j ∨ j+2=i then 1/2 else 0) ∧
    (∀ x, h*(P.aQ*P.pvSlope c x - (P.aE*P.densitySlope c x + P.lam/2)) =
      c.G+η*Real.cos (2*π*x)-(c.G-h)/2) ∧
    ∀ i : ℕ,
      let s := spectrum (i+1) k
      let z := Onset.mixed c r s k (Onset.effective c h η i)
      Onset.diagonal c r h η k n φ i =
        Onset.a c r s*‖n i‖^2 + Onset.b c r s*‖φ i‖^2 + 2*(star (n i)*z*φ i).re :=
  Proofs.onset_entries c r h η k hh n φ

/-- The normalized dissipation ratio is continuous and positive. -/
theorem onset_chi_continuous (c : Params) (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
    ContinuousOn (Onset.chi c r) (Ici (π^2)) ∧
    ∀ s ≥ π^2, 0 < Onset.chi c r s ∧ Onset.sigma c r ≤ Onset.chi c r s :=
  Proofs.onset_chi_continuous c r hr

/-- Squared mixed entry, exact normalized determinant and least eigenvalue. Here `μ = D` and `α > 0`. -/
theorem onset_unit_block (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1)
    (s k g : ℝ) (hs : 0 < s) (hk : 0 < k) :
    let z := Onset.unitEntry c r s k g
    let d := 1-‖z‖^2
    ‖Onset.mixed c r s k g‖^2 = (r*c.D*s^2-(1-r)*c.α)^2 + k^2*g^2/4 ∧
    d = Onset.chi c r s * (1-g^2/(modeNL c r s k)^2) ∧
    IsLeast (Onset.eigenvalues 1 1 z) (1-√(1-d)) :=
  Proofs.onset_unit_block c he ha r hr s k g hs hk

/-- The two fractional bounds on the non-critical set. Here `μ = D` and `α > 0`. -/
theorem onset_fractions (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (δ K₀ : ℝ) (gap : Onset.Gap c r δ K₀)
    (h : ℝ) (hh : h ∈ Ioc (0:ℝ) (Onset.radius c r δ K₀))
    (hg : c.G = Onset.critical c r + h)
    (m : ℕ) (hm : 1 ≤ m) :
    let η := Onset.root (Onset.K8 c r δ K₀) h
    let E := Onset.critical c r
    Onset.effective c h η 0 = E-(η-2*h) ∧
    (∀ i : ℕ, 1 ≤ i → Onset.effective c h η i = E+2*h ∧
      Onset.effective c h η i ^ 2 / Onset.modeDrive c r (i+1) m ^ 2 ≤
        (1+δ/5)^2/(1+δ)) ∧
    (1+δ/5)^2/(1+δ) ≤ 1-δ/4 ∧
    (K₀ < wave c m → Onset.effective c h η 0 ^ 2 / Onset.modeDrive c r 1 m ^ 2 ≤ 1/2) :=
  Proofs.onset_fractions c he ha r hr δ K₀ gap h hh hg m hm

/-- Normalized determinant, eigenvalue and quadratic lower bounds away from the critical set. Here `μ = D` and `α > 0`. -/
theorem onset_noncritical (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (δ K₀ : ℝ) (gap : Onset.Gap c r δ K₀)
    (h : ℝ) (hh : h ∈ Ioc (0:ℝ) (Onset.radius c r δ K₀))
    (hg : c.G = Onset.critical c r + h)
    (i m : ℕ) (hm : 1 ≤ m) (hn : i ≠ 0 ∨ K₀ < wave c m) :
    let η := Onset.root (Onset.K8 c r δ K₀) h
    let k := wave c m
    let s := spectrum (i+1) k
    let z := Onset.unitEntry c r s k (Onset.effective c h η i)
    let d := 1-‖z‖^2
    Onset.sigma c r*δ/4 ≤ d ∧ Onset.kappa c r δ ≤ 1-√(1-d) ∧
    ∀ n φ : ℕ → ℂ, Onset.kappa c r δ *
      (Onset.a c r s*‖n i‖^2 + Onset.b c r s*‖φ i‖^2) ≤
        Onset.diagonal c r h η k n φ i :=
  Proofs.onset_noncritical c he ha r hr δ K₀ gap h hh hg i m hm hn

/-- Actual pair contribution with radial indices j=i+1 and j+2. -/
theorem onset_pair (r η k : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (he : 0 ≤ η) (hk : 0 < k)
    (n φ : ℕ → ℂ) (i : ℕ) :
    let s := spectrum (i+1) k
    let t := spectrum (i+3) k
    Onset.edge r η k n φ i = 2*(Complex.I*↑(k*η/2) *
      (star (n i)*φ (i+2) + star (n (i+2))*φ i +
        ↑(r*(s-t))*star (φ i)*φ (i+2))).re ∧
    |Onset.edge r η k n φ i| ≤ k*η*(‖n i * φ (i+2)‖ + ‖n (i+2)*φ i‖ +
      4*π^2*r*((i:ℝ)+2)*‖φ i*φ (i+2)‖) :=
  Proofs.onset_pair r η k hr he hk n φ i

/-- Auxiliary lower bounds on the spectrum and diagonal entries. -/
theorem onset_pair_floors (c : Params) (r k : ℝ) (hr : r ∈ Ioo (0:ℝ) 1)
    (hk : 0 < k) (j : ℕ) (hj : 1 ≤ j) :
    let s := spectrum j k
    let t := spectrum (j+2) k
    c.D*s ≤ Onset.a c r s ∧ r*c.D*s^3 ≤ Onset.b c r s ∧
    2*π*j*k ≤ s ∧ π^2*(j:ℝ)^2 ≤ s ∧ 2*π^5*(j:ℝ)^5*k ≤ s^3 ∧
    √(s*t^3) = √(s*t)*t ∧ 2*π^3*k ≤ √(s*t)*t :=
  Proofs.onset_pair_floors c r k hr hk j hj

/-- The two normalized cross ratios and the commutator estimate. -/
theorem onset_pair_ratios (c : Params) (r k : ℝ) (hr : r ∈ Ioo (0:ℝ) 1)
    (hk : 0 < k) (j : ℕ) (hj : 1 ≤ j) :
    let s := spectrum j k
    let t := spectrum (j+2) k
    let a := Onset.a c r
    let b := Onset.b c r
    let x := 2*((j:ℝ)+1)/(π^3*c.D*((j:ℝ)*(j+2:ℝ))^((5:ℝ)/2))
    max (k/√(a s*b t)) (k/√(a t*b s)) ≤ 1/(2*π^3*c.D*√r) ∧
    4*π^2*r*((j:ℝ)+1)*k / √(b s*b t) ≤ x ∧ x ≤ 2/(π^3*c.D) :=
  Proofs.onset_pair_ratios c r k hr hk j hj

/-- The two consecutive per-pair bounds, before counting neighbors. -/
theorem onset_pair_budget (c : Params) (r δ η k : ℝ) (hr : r ∈ Ioo (0:ℝ) 1)
    (hd : δ ∈ Ioc (0:ℝ) 1) (he : η ∈ Icc 0 (Onset.etaMax c r δ)) (hk : 0 < k)
    (n φ : ℕ → ℂ) (i : ℕ) :
    let κ := Onset.kappa c r δ
    let U := Onset.U c r k n
    let V := Onset.V c r k φ
    let T := κ/4*(U i*V (i+2)+U (i+2)*V i+V i*V (i+2))
    |Onset.edge r η k n φ i| ≤ T ∧
    T ≤ κ/8*(U i^2+U (i+2)^2+2*V i^2+2*V (i+2)^2) :=
  Proofs.onset_pair_budget c r δ η k hr hd he hk n φ i

/-- Ordinary pairs consume at most half the non-critical coercivity, for
every finite cutoff, whether or not the first block is reserved. -/
theorem onset_half_reserve (c : Params) (r δ K₀ η k : ℝ) (hr : r ∈ Ioo (0:ℝ) 1)
    (hd : δ ∈ Ioc (0:ℝ) 1) (he : η ∈ Icc 0 (Onset.etaMax c r δ)) (hk : 0 < k)
    (n φ : ℕ → ℂ) (N : ℕ) :
    let J : ℕ := if k ≤ K₀ then 1 else 0
    (∑ i ∈ Finset.Ico J (N-2), |Onset.edge r η k n φ i|) ≤
      Onset.kappa c r δ/2 *
        ∑ i ∈ Finset.Ico J N, (Onset.U c r k n i ^ 2 + Onset.V c r k φ i ^ 2) :=
  Proofs.onset_half_reserve c r δ K₀ η k hr hd he hk n φ N

/-- Young's three allocations for the first and third blocks and the
combined charge on the first block. -/
theorem onset_third_reserve (c : Params) (r δ η k : ℝ) (hr : r ∈ Ioo (0:ℝ) 1)
    (hd : δ ∈ Ioc (0:ℝ) 1) (he : 0 ≤ η) (hk : 0 < k) (n φ : ℕ → ℂ) :
    let κ := Onset.kappa c r δ
    let U := Onset.U c r k n 2
    let V := Onset.V c r k φ 2
    let a := Onset.a c r (spectrum 3 k)
    let b := Onset.b c r (spectrum 3 k)
    k*η*‖n 0*φ 2‖ ≤ κ/4*V^2 + k^2*η^2/(κ*b)*‖n 0‖^2 ∧
    k*η*‖n 2*φ 0‖ ≤ κ/2*U^2 + k^2*η^2/(2*κ*a)*‖φ 0‖^2 ∧
    8*π^2*r*k*η*‖φ 0*φ 2‖ ≤ κ/4*V^2 + 64*π^4*r^2*k^2*η^2/(κ*b)*‖φ 0‖^2 ∧
    |Onset.edge r η k n φ 0| ≤ κ/2*(U^2+V^2) +
      k^2*η^2*Onset.thirdCost c r/κ*(‖n 0‖^2+‖φ 0‖^2) :=
  Proofs.onset_third_reserve c r δ η k hr hd he hk n φ

/-- Monotonicity of the third-block diagonals. -/
theorem onset_third_mono (c : Params) (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
    StrictMonoOn (fun k => Onset.a c r (spectrum 3 k)) (Ici 0) ∧
    StrictMonoOn (fun k => Onset.b c r (spectrum 3 k)) (Ici 0) :=
  Proofs.onset_third_mono c r hr

/-- The first-block determinant pays for the entire residual pair via the trace bound on its smaller eigenvalue. Here `μ = D` and `α > 0`. -/
theorem onset_first_reserve (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (δ K₀ : ℝ) (gap : Onset.Gap c r δ K₀)
    (h : ℝ) (hh : h ∈ Ioc (0:ℝ) (Onset.radius c r δ K₀))
    (hg : c.G = Onset.critical c r + h)
    (m : ℕ) (hm : 1 ≤ m) (hk : wave c m ≤ K₀) :
    let k := wave c m
    let E := Onset.critical c r
    let η := Onset.root (Onset.K8 c r δ K₀) h
    let ε := η-2*h
    let s := spectrum 1 k
    let z := Onset.mixed c r s k (E-ε)
    let A := Onset.a c r s
    let B := Onset.b c r s
    let d := A*B-‖z‖^2
    let T := Onset.a c r (spectrum 1 K₀) + Onset.b c r (spectrum 1 K₀)
    k^2*(E^2-(E-ε)^2)/4 ≤ d ∧ k^2*E*ε/4 ≤ k^2*(E^2-(E-ε)^2)/4 ∧
    k^2*η^2*Onset.thirdCost c r/Onset.kappa c r δ = k^2*E*ε/(4*T) ∧
    k^2*E*ε/(4*T) ≤ d/(A+B) ∧
    (∃ l, IsLeast (Onset.eigenvalues A B z) l ∧ d/(A+B) ≤ l) ∧
    ∀ n φ : ℕ → ℂ, k^2*E*ε/(4*T)*(‖n 0‖^2+‖φ 0‖^2) ≤ Onset.diagonal c r h η k n φ 0 :=
  Proofs.onset_first_reserve c he ha r hr δ K₀ gap h hh hg m hm hk

/-- All interval restrictions used in the non-critical and critical estimates. Here `μ = D` and `α > 0`. -/
theorem onset_interval (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (δ K₀ : ℝ) (gap : Onset.Gap c r δ K₀)
    (h : ℝ) (hh : h ∈ Ioc (0:ℝ) (Onset.radius c r δ K₀))
    (hg : c.G = Onset.critical c r + h) :
    let K := Onset.K8 c r δ K₀
    let η := Onset.root K h
    let E := Onset.critical c r
    0 ≤ 1-8*K*h ∧ η = 4*h/(1+√(1-8*K*h)) ∧ η ≤ 4*h ∧
    η ≤ Onset.etaMax c r δ ∧ 0 < η-2*h ∧ η-2*h = K*η^2 ∧
    η-2*h ≤ 2*h ∧ 2*h ≤ δ*E/5 ∧ 2*h ≤ E ∧ c.G+h-η = E-(η-2*h) :=
  Proofs.onset_interval c he ha r hr δ K₀ gap h hh hg

/-- Profile slopes, coefficients and both squared integrals. -/
theorem onset_slope_costs (c : Params) (r h η : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (hh : 0 < h) :
    let P := Onset.profile c r h η
    P.aE+P.aQ = 1/h ∧ P.lam = c.G/h-1 ∧ P.den c = 1 ∧
    (∀ x, P.densitySlope c x = -c.G-η*Real.cos (2*π*x) ∧
      P.pvSlope c x = c.G+η*Real.cos (2*π*x)) ∧
    (∫ x in (0:ℝ)..1, (P.densitySlope c x)^2) = c.G^2+η^2/2 ∧
    (∫ x in (0:ℝ)..1, (P.pvSlope c x)^2) = c.G^2+η^2/2 ∧
    P.cost = (P.aE+P.aQ)*η^2/2 :=
  Proofs.onset_slope_costs c r h η hr hh

/-- Evaluation at π² gives a linear upper order for the determinant,
a two-sided quadratic order for the diagonal product, and a bound on κ. -/
theorem onset_large_ratio (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : Params, c.μ = c.D → 1 ≤ c.R →
      let s := π^2
      let A := Onset.a c r s * Onset.b c r s
      0 < dissDet c.D c.α r s ∧ dissDet c.D c.α r s ≤ C*c.D^2*c.R ∧
      (1-r)^2*c.D^2*c.R^2 ≤ A ∧ A ≤ C*c.D^2*c.R^2 ∧
      Onset.sigma c r ≤ Onset.chi c r s ∧ Onset.chi c r s ≤ C/c.R ∧
      ∀ δ ∈ Ioc (0:ℝ) 1, Onset.kappa c r δ ≤ δ*Onset.sigma c r/4 :=
  Proofs.onset_large_ratio r hr

/-- With the matching weight the gap has a positive normalized limit, and every interval provided by this construction eventually stops short. Here `μ = D` and
the period is `2π`. -/
theorem onset_width_separation (c : Params) (he : c.μ = c.D) (hL : c.Ly = 2*π) :
    let s := π^2+4
    let r := Neutral.matching s
    let C := Neutral.atRatio c
    Tendsto (fun R => (Neutral.linear (C R)-Neutral.energy (C R) r)/(c.D/√R))
      atTop (𝓝 (s^2*√(1+s))) ∧
    ∀ᶠ R : ℝ in atTop, ∀ δ K₀, Onset.Gap (C R) r δ K₀ →
      Neutral.energy (C R) r + Onset.radius (C R) r δ K₀ < Neutral.linear (C R) :=
  Proofs.onset_width_separation c he hL

/-- A nonmatching weight has a strictly positive gap on the larger scale. Here `μ = D` and the period is `2π`. -/
theorem onset_unmatched (c : Params) (he : c.μ = c.D) (hL : c.Ly = 2*π)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (hne : r ≠ Neutral.matching (π^2+4)) :
    let C := Neutral.atRatio c
    let d := threshold c Neutral.lead - threshold c (Neutral.coupled r)
    0 < d ∧ Tendsto (fun R => (Neutral.linear (C R)-Neutral.energy (C R) r)/(c.D*√R))
      atTop (𝓝 d) :=
  Proofs.onset_unmatched c he hL r hr hne

/-- The right slope of the actual ceiling at zero excess drive. -/
theorem onset_initial_slope (E K : ℝ) (he : 0 < E) (hk : 0 < K) :
    Onset.ceiling E K 0 = 1 ∧
    Tendsto (fun h => (Onset.ceiling E K h-1)/h) (𝓝[>] 0) (𝓝 (2/E)) :=
  Proofs.onset_initial_slope E K he hk

/-- The archived normalization of the interpolation certificate. -/
theorem drive_parameters :
    (B2.aQ:ℝ)/B2.aE ∈ Ioo (4/5:ℝ) (401/500) ∧ 6 < (B2.aE:ℝ) ∧
    B2.cφ = 1 ∧ B2.cζ = 0 ∧ B2.γ = 101101/25000000000000 ∧
    B2.γ ∈ Ioo (0:ℚ) (5/1000000000) ∧
    (∀ x, (B2.profile 1).weight x = 1-91/101*Real.cos (2*π*x) ∧
      (B2.profile 1).weight x ∈ Ioo (0:ℝ) 2) ∧
    B2.exactValue = 298813656625050346524228917/220592028108955450000000000 ∧
    B2.exactValue ≤ 1354599/1000000 :=
  Proofs.drive_parameters

/-- The exact lower comparison function after dropping the finite-ratio term. -/
theorem drive_modal_floor (c : Params) (hc : B2.At c c.G) (j m : ℕ)
    (hj : 1 ≤ j) (hm : 1 ≤ m) :
    let k := wave c m
    let s := spectrum j k
    let r := Drive.ratio
    k = m ∧ Drive.L (k^2) ≤ 4*(1-r)*s*(1+r*s)*(1+s)/k^2 ∧
    4*(1-r)*s*(1+r*s)*(1+s)/k^2 ≤ (modeNL c r s k / √(c.α*c.D))^2 :=
  Proofs.drive_modal_floor c hc j m hj hm

/-- Strict convexity, rational margins and the exact discrete minimum of L. -/
theorem drive_lattice :
    StrictConvexOn ℝ (Ioi (0:ℝ)) Drive.L ∧
    1400 < Drive.L 1 ∧ Drive.L 4 ∈ Ioo (816:ℝ) 830 ∧ 850 < Drive.L 9 ∧
    IsLeast (Set.range (fun i : ℕ => Drive.L ((↑(i+1):ℝ)^2))) (Drive.L 4) ∧
    (57/2:ℝ)^2 < 816 ∧ 1/500 ≤ 1-(57/2)/√816 :=
  Proofs.drive_lattice

/-- Lower endpoint with zero denominator. No division by the denominator is used. -/
theorem drive_lower_identity (c : Params) (hc : B2.At c c.G)
    (u : Fields) (hu : SpatialTest c u) (t : ℝ) (ht : 0 ≤ t) :
    let P := Drive.blend 0
    let C := Drive.lower c
    (∀ x, P.densitySlope C x = -57/20 ∧ P.pvSlope C x = 57/20) ∧
    P.lam = Drive.total*(57/20) ∧ P.γ = 0 ∧ P.den C = 0 ∧
    P.form C u t = Drive.dissipation c u t - Drive.total*(57/20)*flux c u t :=
  Proofs.drive_lower_identity c hc u hu t ht

/-- The printed chain on the full physical non-zonal form, including the weighted variance. -/
theorem drive_variance_reserve (c : Params) (hc : B2.At c c.G)
    (u : Fields) (hu : SpatialTest c u) (t : ℝ) (ht : 0 ≤ t) :
    let Q := (Drive.blend 0).form (Drive.lower c) u t
    let D := Drive.dissipation c u t
    let Z := normSq c (SkewFlux.q c u) t
    let W := (B2.profile 1).variance c u t
    (1-(57/2)/√816)*D ≤ Q ∧ D/500 ≤ (1-(57/2)/√816)*D ∧
    9/10*(B2.aE:ℝ)*c.D*Z ≤ D ∧ 54/10000*Z ≤ 9/10*(B2.aE:ℝ)*c.D*Z ∧
    1/100000*Z ≤ Q ∧ (B2.γ:ℝ)*W ≤ 1/100000*Z :=
  Proofs.drive_variance_reserve c hc u hu t ht

/-- The lower-drive form is the stated convex combination. -/
theorem drive_low_form (c : Params) (hc : B2.At c c.G) (hg : c.G ≤ 57/20)
    (u : Fields) (hu : SpatialTest c u) (t : ℝ) (ht : 0 ≤ t) :
    let w := c.G/(57/20)
    let D := Drive.dissipation c u t
    let Q := (Drive.blend 0).form (Drive.lower c) u t
    w ∈ Ioc (0:ℝ) 1 ∧ (Drive.flat c).form c u t = (1-w)*D+w*Q ∧
    D/500 ≤ (Drive.flat c).form c u t :=
  Proofs.drive_low_form c hc hg u hu t ht

/-- The full rate including zonal dissipation and exponential decay of the flux. -/
theorem drive_low_rate (c : Params) (hc : B2.At c c.G) (hg : c.G ≤ 57/20)
    (u : Fields) (hu : Solution c u .stressFree) :
    let V := Dome.coupled c u Drive.ratio
    let a := 2*c.D*π^2/500
    (∀ t > 0, deriv V t ≤ -a*V t) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ 0, |flux c u t| ≤ M*Real.exp (-a*t)) ∧
    Tendsto (c.nu (avg (flux c u))) atTop (𝓝 1) :=
  Proofs.drive_low_rate c hc hg u hu

/-- The interpolated slopes and multipliers, wall integrals and positive
denominator on the half-open upper interval. -/
theorem drive_blend_data (c : Params) (hg : c.G ∈ Ioc (57/20:ℝ) (16/5)) :
    let ρ := (c.G-57/20)/(7/20)
    let P := Drive.blend ρ
    let A := Drive.blend 0
    let B := B2.profile 1
    ρ ∈ Ioc (0:ℝ) 1 ∧ P.Valid ∧
    (∀ x, P.densitySlope c x = (1-ρ)*A.densitySlope (Drive.lower c) x +
        ρ*B.densitySlope (Drive.upper c) x ∧
      P.pvSlope c x = (1-ρ)*A.pvSlope (Drive.lower c) x +
        ρ*B.pvSlope (Drive.upper c) x ∧ P.weight x = B.weight x) ∧
    P.lam = (1-ρ)*A.lam + ρ*B.lam ∧ P.γ = ρ^2*B.γ ∧
    (∫ x in (0:ℝ)..1, P.densitySlope c x) = -c.G ∧
    (∫ x in (0:ℝ)..1, P.pvSlope c x) = c.G ∧
    P.den c = ρ*B.den (Drive.upper c) ∧ 0 < P.den c :=
  Proofs.drive_blend_data c hg

/-- Exact interpolation of the non-zonal forms with the variance correction.
The same spatial test is used at all drives. -/
theorem drive_blend_forms (c : Params) (hc : B2.At c c.G)
    (hg : c.G ∈ Ioc (57/20:ℝ) (16/5)) (u : Fields) (hu : SpatialTest c u)
    (t : ℝ) (ht : 0 ≤ t) :
    let ρ := (c.G-57/20)/(7/20)
    let Q := (Drive.blend ρ).form c u t
    let Q₀ := (Drive.blend 0).form (Drive.lower c) u t
    let Q₁ := (B2.profile 1).form (Drive.upper c) u t
    let W := (B2.profile 1).variance c u t
    Q = (1-ρ)*Q₀ + ρ*Q₁ - ρ*(1-ρ)*(B2.γ:ℝ)*W ∧
    Q = (1-ρ)*(Q₀-ρ*(B2.γ:ℝ)*W)+ρ*Q₁ ∧
    0 ≤ Q₀-ρ*(B2.γ:ℝ)*W ∧ 0 ≤ Q₁ ∧ 0 ≤ Q :=
  Proofs.drive_blend_forms c hc hg u hu t ht

/-- Exact cost, numerator and comparison with the endpoint objective. -/
theorem drive_blend_cost (c : Params) (hc : B2.At c c.G)
    (hg : c.G ∈ Ioc (57/20:ℝ) (16/5)) :
    let ρ := (c.G-57/20)/(7/20)
    let P := Drive.blend ρ
    let B := B2.profile 1
    let d := B.den (Drive.upper c)
    let V := B.cost
    P.cost = ρ^2*V ∧
    P.cost + P.γ*c.G^2/(4*c.D) = ρ^2*V + ρ^2*B.γ*c.G^2/(4*c.D) ∧
    P.objective c - 1 = ρ*(V/(c.G*d)+B.γ*c.G/(4*c.D*d)) ∧
    P.objective c - 1 ≤ ρ*((16/5)/c.G)*((B2.exactValue:ℝ)-1) ∧
    (B2.exactValue:ℝ)-1 = V/((16/5)*d)+B.γ*(16/5)/(4*c.D*d) :=
  Proofs.drive_blend_cost c hc hg

/-- A single inverse-time remainder realizes both finite-window inequalities. -/
theorem drive_blend_window (c : Params) (hc : B2.At c c.G)
    (hg : c.G ∈ Ioc (57/20:ℝ) (16/5)) (u : Fields) (hu : Solution c u .stressFree) :
    let ρ := (c.G-57/20)/(7/20)
    let B := B2.profile 1
    let d := B.den (Drive.upper c)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T > 0,
      c.nu (avg (flux c u)) T - 1 ≤ ρ*(B.cost/(c.G*d)+B.γ*c.G/(4*c.D*d))+C/T ∧
      ρ*(B.cost/(c.G*d)+B.γ*c.G/(4*c.D*d))+C/T ≤
        ρ*((16/5)/c.G)*((B2.exactValue:ℝ)-1)+C/T :=
  Proofs.drive_blend_window c hc hg u hu

/-- Figure 3. The matching energy threshold, actual separation and the
additional strict decay interval, with its upper endpoint excluded. -/
theorem drive_figure_gap (c : Params) (hc : B2.At c c.G) :
    let r := Neutral.matching (π^2+4)
    let E := Neutral.energy c r
    Neutral.UniqueMin c (modeNL c r) 1 2 ∧ E ∈ Ioo (286875/100000:ℝ) (286885/100000) ∧
    57/20 < E ∧ E < Neutral.linear c ∧
    (∀ u : Fields, Solution c u .stressFree → c.G ∈ Ioo (57/20:ℝ) E →
      Decay c u ∧ Upper (c.nu (avg (flux c u))) 1) :=
  Proofs.drive_figure_gap c hc

/-- Section 6. The derivative bound for a single potential and density mode.
The two phases can differ. -/
theorem initial_mode (j k : ℕ) (θ ψ : ℝ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    let φ := (1/100000:ℝ) • Initial.mode j k θ
    let n := (1/10000:ℝ) • Initial.mode j k ψ
    lap φ 0 x y = -spectrum j k * φ 0 x y ∧
    |dx (lap φ-n) 0 x y| ≤ j*π*(spectrum j k+10)/100000 :=
  Proofs.initial_mode j k θ ψ x hx y

/-- Section 6, spectral resolution check. The specified mode amplitudes give
a deterministic bound for all eight phases. -/
theorem initial_four (u : Fields) (θ ψ : Fin 4 → ℝ) (h : Initial.starts u θ ψ) :
    π*(18*π^2+83)/100000 < 9/1000 ∧
    ∀ x ∈ Icc (0:ℝ) 1, ∀ y, |dx (u.ζ-u.n) 0 x y| ≤ π*(18*π^2+83)/100000 :=
  Proofs.initial_four u θ ψ h

/-- The four-mode initialization on the high-ratio ray. -/
theorem initial_ray (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (hc : B1.At c (√1000)) (θ ψ : Fin 4 → ℝ) (h : Initial.starts u θ ψ) :
    9/1000 < c.G ∧ (∀ y, StrictMonoOn (fun x => u.pv c 0 x y) (Icc (0:ℝ) 1)) ∧
    ∀ t ≥ 0, ∀ x ∈ Icc (0:ℝ) 1, ∀ y, u.pv c t x y ∈ Icc (-c.G) 0 :=
  Proofs.initial_ray c u hu hc θ ψ h

/-- Figure 1(b). The long-time upper bound at B2 is at most 35.5 percent
above conduction. -/
theorem figure_one_percent (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (hc : B2.At c (16/5)) :
    Neutral.linear c < c.G ∧ Upper (c.nu (avg (flux c u))) (1355/1000) ∧
    100*(limsup (c.nu (avg (flux c u))) atTop - 1) ≤ 355/10 :=
  Proofs.figure_one_percent c u hu hc

/-- Appendix B.1. The exact real symmetric multiplication matrix,
including the constant part, the reflected entry and the bandwidth. -/
theorem modal_multiplication (b : ℝ) (a : Harmonics) (d : ℕ)
    (ha : ∀ e ∈ a, 0 < e.1 ∧ e.1 ≤ d) (i j : ℕ) :
    let M := ModalMatrix.M b a
    M i j = (∫ x in (0:ℝ)..1, (b+cosSeries a x) *
      (2*Real.sin (↑(i+1:ℕ)*π*x)*Real.sin (↑(j+1:ℕ)*π*x))) ∧
    M i j = M j i ∧ (i+d < j ∨ j+d < i → M i j = 0) :=
  Proofs.modal_multiplication b a d ha i j

/-- Section 5.1 and B.2. Inverse coordinate transformations at every
radial index and the two constant velocity multipliers. -/
theorem modal_coordinates (c : Params) (P : Profile) (h : P.Valid)
    (k : ℝ) (n φ q : ℕ → ℂ) :
    ModalMatrix.potential k n (Onset.pv k n φ) = φ ∧
    Onset.pv k n (ModalMatrix.potential k n q) = q ∧
    (∀ i, n i + q i = -(ModalMatrix.S k i:ℂ)*ModalMatrix.potential k n q i) ∧
    (∫ x in (0:ℝ)..1, P.aE*P.densitySlope c x + P.lam/2) = -P.aE*c.G+P.lam/2 ∧
    (∫ x in (0:ℝ)..1, P.aQ*P.pvSlope c x) = P.aQ*c.G :=
  Proofs.modal_coordinates c P h k n φ q

/-- The two diagonal blocks are Hermitian, and the two mixed blocks
are conjugate transposes in the full quadratic form. -/
theorem modal_hermitian (c : Params) (P : Profile) (k : ℝ)
    (n φ : ℕ → ℂ) (i j : ℕ) :
    ModalMatrix.NN P c k i j = star (ModalMatrix.NN P c k j i) ∧
    ModalMatrix.PP P c k i j = star (ModalMatrix.PP P c k j i) ∧
    ModalMatrix.term P c k n φ i j = star (ModalMatrix.term P c k n φ j i) :=
  Proofs.modal_hermitian c P k n φ i j

/-- Appendix B.1. Exact symmetrization of the PV profile contribution,
as a complex equality with a real left side. -/
theorem modal_commutator (b : ℝ) (a : Harmonics) (k w : ℝ) (N : ℕ) (n φ : ℕ → ℂ) :
    let M := ModalMatrix.M b a
    let q := Onset.pv k n φ
    let d := ModalMatrix.comm b a k w
    (↑(2*w*(∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      (star (q i)*(M i j:ℂ)*(-Complex.I*(k:ℂ)*φ j)).re)) : ℂ) =
      ↑(2*w*(∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (Complex.I*(k:ℂ)*star (n i)*(M i j:ℂ)*φ j).re)) +
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, star (φ i)*d i j*φ j :=
  Proofs.modal_commutator b a k w N n φ

/-- The first two potential coefficients 1 and i give the value `2kw(s₂-s₁)` at a unit off-diagonal multiplier, with `s₁`, `s₂` for the radial indices 1 and 2.
It is positive if `kw > 0`. -/
theorem modal_commutator_sign (b : ℝ) (a : Harmonics) (k w : ℝ)
    (h : ModalMatrix.M b a 0 1 = 1) :
    let φ := fun i : ℕ => if i = 0 then (1:ℂ) else if i = 1 then Complex.I else 0
    let d := ModalMatrix.comm b a k w
    (∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2, star (φ i)*d i j*φ j) =
      ↑(2*k*w*(spectrum 2 k-spectrum 1 k)) :=
  Proofs.modal_commutator_sign b a k w h

/-- The density and potential form is exactly the same quadratic form as
the density and PV expression at every finite radial cutoff. -/
theorem modal_matrix (c : Params) (P : Profile) (k : ℝ) (N : ℕ) (n φ : ℕ → ℂ) :
    ModalMatrix.form P c k N n φ = ↑(P.block c k N n (Onset.pv k n φ)) :=
  Proofs.modal_matrix c P k N n φ

/-- Reverse substitution and equivalence of the two positivity tests. -/
theorem modal_positive (c : Params) (P : Profile) (k : ℝ) (N : ℕ) :
    (∀ n q, ModalMatrix.form P c k N n (ModalMatrix.potential k n q) =
      ↑(P.block c k N n q)) ∧
    ((∀ n φ, 0 ≤ (ModalMatrix.form P c k N n φ).re) ↔
      ∀ n q, 0 ≤ P.block c k N n q) :=
  Proofs.modal_positive c P k N

/-- The affine energy test has zero denominator. Its drive term is
minus G times the modal flux. -/
theorem modal_energy (c : Params) (k : ℝ) (N : ℕ) (n φ : ℕ → ℂ) :
    let P := ModalMatrix.energyProfile c
    P.Valid ∧ P.den c = 0 ∧
    ModalMatrix.form P c k N n φ =
      ↑(ModalMatrix.dissipation c k N n φ - c.G*ModalMatrix.modalFlux k N n φ) :=
  Proofs.modal_energy c k N n φ

/-- The energy sign check after summing both signs of the frequencies and restoring zonal losses. Here `μ = D`. -/
theorem modal_energy_rate (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (t : ℝ) (ht : 0 < t) :
    let P := ModalMatrix.energyProfile c
    ∃ Q : ℕ → ℝ, (∀ m : ℕ,
      let v := fun f i => SkewFlux.coeff c f t ((m:ℤ)+1,i)
      Tendsto (fun N => (ModalMatrix.form P c (wave c (m+1)) N (v u.n) (v u.φ)).re)
        atTop (𝓝 (Q m))) ∧
      HasSum (fun m => 2*Q m) (P.form c u t) ∧
      -deriv (energy c u) t = Combination.Z c u P t + ∑' m, 2*Q m :=
  Proofs.modal_energy_rate c u hu he t ht

/-- The enstrophy mixed term in density and PV coordinates is indefinite
when its coefficient is positive. -/
theorem modal_indefinite (a : ℝ) (ha : 0 < a) :
    (∃ n q : ℂ, 0 < a*realPair n (n+q)) ∧
    (∃ n q : ℂ, a*realPair n (n+q) < 0) :=
  Proofs.modal_indefinite a ha

/-- Section 5.1. Positive homogeneity in the five free multipliers at
fixed kinetic ratio. The denominator becomes one under normalization. -/
theorem search_scaling (c : Params) (P : Profile) (h : P.Valid) (hd : 0 < P.den c)
    (t : ℝ) (ht : 0 < t) :
    let R := Search.scale t P
    let Q := Search.scale (P.den c)⁻¹ P
    R.Valid ∧ R.den c = t*P.den c ∧ R.objective c = P.objective c ∧
    (∀ k N n q, R.block c k N n q = t*P.block c k N n q) ∧
    (R.BlocksPositive c ↔ P.BlocksPositive c) ∧
    Q.Valid ∧ Q.den c = 1 ∧ Q.lam = (Q.aE+Q.aQ)*c.G-1 ∧
    (P.aE+P.aQ)*c.G^2-P.lam*c.G = c.G*P.den c :=
  Proofs.search_scaling c P h hd t ht

/-- The quadratic perspective at positive weight, and the convention
that a nonzero numerator at zero weight has no finite height. -/
theorem search_perspective (d : ℕ) (a : ℝ) (v : Fin d → ℝ) (r : ℝ) :
    (0 < a → (Search.Epi a v r ↔ (∑ i, v i^2)/a ≤ r)) ∧
    (Search.Epi 0 v r ↔ v = 0 ∧ 0 ≤ r) ∧
    (v ≠ 0 → ¬∃ z : ℝ, Search.Epi 0 v z) :=
  Proofs.search_perspective d a v r

/-- Convexity of the closed perspective, including both zero cases. -/
theorem search_epi_mix (d : ℕ) (a b r s : ℝ) (v w : Fin d → ℝ)
    (hv : Search.Epi a v r) (hw : Search.Epi b w s) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    Search.Epi ((1-t)*a+t*b) (fun i => (1-t)*v i+t*w i) ((1-t)*r+t*s) :=
  Proofs.search_epi_mix d a b r s v w hv hw t ht

/-- Unit normalization and correspondence of the actual objective and
every finite matrix test with their scaled versions. -/
theorem search_encode (c : Params) (b : ℝ) (d : ℕ) (x : Search.Point d)
    (he : 0 ≤ x.e) (hq : 0 ≤ x.q) :
    let P := Search.original c b x
    let y := Search.encode x
    P.den c = 1 ∧ (∀ t, Search.weight y t = x.g*P.weight t) ∧
    (∀ k N n q, Search.block c b k N y n q = P.block c k N n q) ∧
    ∀ r : ℝ, Search.height c y r ↔ P.objective c ≤ r :=
  Proofs.search_encode c b d x he hq

/-- The entries are affine in scaled variables, tested on arbitrary
complex vectors at every finite cutoff. -/
theorem search_affine (c : Params) (b : ℝ) (d : ℕ) (x y : Search.Point d) (t : ℝ) :
    let z := Search.mix t x y
    Search.lam c z = (1-t)*Search.lam c x+t*Search.lam c y ∧
    (∀ s, Search.weight z s = (1-t)*Search.weight x s+t*Search.weight y s) ∧
    ∀ k N n q, Search.block c b k N z n q =
      (1-t)*Search.block c b k N x n q + t*Search.block c b k N y n q :=
  Proofs.search_affine c b d x y t

/-- Convexity of the full finite search with fixed kinetic ratio,
margin, weight floor and set of wavenumbers. -/
theorem search_convex (c : Params) (b m δ : ℝ) (K : Finset ℝ) (N d : ℕ)
    (x y : Search.Point d) (r s : ℝ)
    (hx : Search.feasible c b m δ K N x r) (hy : Search.feasible c b m δ K N y s)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    Search.feasible c b m δ K N (Search.mix t x y) ((1-t)*r+t*s) :=
  Proofs.search_convex c b m δ K N d x y r s hx hy t ht

/-- A nonnegative scaled variance weight of integral zero has no
nonzero cosine coefficient. -/
theorem search_zero_variance (d : ℕ) (x : Search.Point d) (m : ℝ)
    (hf : Search.floor x m) (hg : x.g = 0) :
    (∫ s in (0:ℝ)..1, Search.weight x s) = 0 ∧
    (∀ s ∈ Icc (0:ℝ) 1, Search.weight x s = 0) ∧ x.p = 0 :=
  Proofs.search_zero_variance d x m hf hg

/-- Recovery of a genuine normalized profile. No positive lower bound
on any of the four free nonnegative multipliers is required. -/
theorem search_recover (c : Params) (b m : ℝ) (hb : 0 ≤ b) (hm : 0 < m)
    (d : ℕ) (x : Search.Point d) (r : ℝ) (hz : 0 ≤ x.z) (hg : 0 ≤ x.g)
    (hf : Search.floor x m) (hr : Search.height c x r) :
    let P := Search.recover c b x
    (x.e = 0 → x.a = 0) ∧ (x.q = 0 → x.b = 0) ∧
    (x.g = 0 → x.p = 0 ∧ ∀ s, P.weight s = 1) ∧
    P.Valid ∧ P.den c = 1 ∧ P.objective c ≤ r ∧
    ∀ k N n q, P.block c k N n q = Search.block c b k N x n q :=
  Proofs.search_recover c b m hb hm d x r hz hg hf hr

/-- The absolute-sum condition is convex and gives a five percent
floor on the whole radial interval. -/
theorem search_absolute (d : ℕ) (x y : Search.Point d)
    (hx : (∑ i, |x.p i|) ≤ 95/100*x.g) (hy : (∑ i, |y.p i|) ≤ 95/100*y.g)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    let z := Search.mix t x y
    Search.floor x (5/100) ∧ (∑ i, |z.p i|) ≤ 95/100*z.g ∧ Search.floor z (5/100) :=
  Proofs.search_absolute d x y hx hy t ht

/-- Sufficient uniform positive floor after rationalization. -/
theorem search_floor (p : Harmonics) (m : ℝ) (hm : 0 < m) (h : m ≤ 1-amplitude p) :
    ∀ s : ℝ, 0 < m ∧ m ≤ 1+cosSeries p s :=
  Proofs.search_floor p m hm h

/-- Appendix B.2. The resistive summand is linear in the energy
multiplier with fixed kinetic coefficient. -/
theorem modal_resistive_linear (c : Params) (b x y t : ℝ) (n φ : ℂ) :
    let L := fun a : ℝ => a*c.α*realPair (n-(b:ℂ)*φ) (n-φ)
    L (x+y) = L x + L y ∧ L (t*x) = t*L x :=
  Proofs.modal_resistive_linear c b x y t n φ

/-- The critical positive frequency is two. The neutral temporal frequency
is negative and the amplitude equations hold with potential normalized to one. -/
theorem single_neutral (c : Params) (hc : B2.At c c.G) :
    let E := Neutral.linear c
    let s := SingleMode.s
    let w := SingleMode.ω c
    let a := SingleMode.ρ c
    let L := ↑(c.D*s)+Complex.I*(w:ℂ)
    E = modeLinear c s 2 ∧ E ∈ Ioo (2876215/1000000:ℝ) (2876225/1000000) ∧
    w < 0 ∧ a.im = s*w/c.α ∧ a.im < 0 ∧
    ((s:ℂ)*L+c.α)-c.α*a = 0 ∧ (Complex.I*2*E-c.α)+(L+c.α)*a = 0 ∧
    SingleMode.polynomial c E (Complex.I*w) = 0 :=
  Proofs.single_neutral c hc

/-- The divided characteristic equation for the temporal eigenvalue. -/
theorem single_characteristic (c : Params) (hc : B2.At c c.G) (z : ℂ) :
    Neutral.Eigen c SingleMode.s 2 z ↔ SingleMode.polynomial c c.G z = 0 :=
  Proofs.single_characteristic c hc z

/-- The linear temporal root has a local differentiable continuation. -/
theorem single_crossing (c : Params) (hc : B2.At c c.G) :
    let E := Neutral.linear c
    let z := Complex.I*↑(SingleMode.ω c)
    let d := SingleMode.slope c
    0 < d.re ∧ ∃ l : ℝ → ℂ, l E = z ∧
      (∀ᶠ G in 𝓝 E, SingleMode.polynomial c G (l G) = 0) ∧ HasDerivAt l d E ∧
      HasDerivAt (fun G => (l G).re) d.re E :=
  Proofs.single_crossing c hc

/-- Every differentiable continuation through this simple root has the
same tangent, and an imaginary frequency shift leaves its real part unchanged. -/
theorem single_tangent (c : Params) (hc : B2.At c c.G) :
    let E := Neutral.linear c
    let z := Complex.I*↑(SingleMode.ω c)
    (∀ (l : ℝ → ℂ) (d : ℂ), l E = z →
      (∀ᶠ G in 𝓝 E, SingleMode.polynomial c G (l G) = 0) →
      HasDerivAt l d E → d = SingleMode.slope c) ∧
    ∀ b γ : ℝ, (SingleMode.slope c * ↑b + Complex.I*↑γ).re = 0 ↔ b = 0 :=
  Proofs.single_tangent c hc

/-- At the illustrated drive the first radial modes of frequencies two
and three grow, while every radial mode at frequency one is damped. -/
theorem single_other_modes (c : Params) (hc : B2.At c (16/5)) :
    (∀ j : ℕ, 1 ≤ j → ∀ z : ℂ, Neutral.Eigen c (spectrum j 1) 1 z → z.re < 0) ∧
    ∀ k ∈ ({2,3} : Set ℝ), ∃ z : ℂ, 0 < z.re ∧
      Neutral.Eigen c (spectrum 1 k) k z ∧ Neutral.Eigen c (spectrum 1 (-k)) (-k) (star z) :=
  Proofs.single_other_modes c hc

/-- Differentiation of the positive-frequency carrier. Pairing adds the
complex conjugate and yields a real field with the same Laplace eigenvalue. -/
theorem single_field (A : ℂ) (w t x y : ℝ) :
    let p := SingleMode.wave A w t
    let P := SingleMode.paired A w t
    deriv (fun u => p u y) x = A*↑(π*Real.cos (π*x))*SingleMode.phase w t y ∧
    deriv (p x) y = 2*Complex.I*p x y ∧
    deriv (fun u => SingleMode.wave A w u x y) t = Complex.I*w*p x y ∧
    SingleMode.laplacian p x y = -(SingleMode.s:ℂ)*p x y ∧
    P x y = ↑(2*(p x y).re) ∧
    SingleMode.laplacian P x y = -(SingleMode.s:ℂ)*P x y ∧
    P 0 y = 0 ∧ P 1 y = 0 :=
  Proofs.single_field A w t x y

/-- The vorticity bracket vanishes identically. The two like-sign
density brackets vanish, eliminating both second harmonics. -/
theorem single_brackets (a A : ℂ) (w t x y : ℝ) :
    let p := SingleMode.wave A w t
    let n := SingleMode.wave (a*A) w t
    let P := SingleMode.paired A w t
    n x y = a*p x y ∧
    SingleMode.bracket P (SingleMode.laplacian P) x y = 0 ∧
    SingleMode.bracket p n x y = 0 ∧
    SingleMode.bracket (fun x y => star (p x y)) (fun x y => star (n x y)) x y = 0 :=
  Proofs.single_brackets a A w t x y

/-- The zonal average uses the actual product of the paired fields. -/
theorem single_flux (a A : ℂ) (w t : ℝ) :
    (∀ x, SingleMode.zonalFlux a A w t x =
      2*SingleMode.quadraticFlux a A*SingleMode.f x^2) ∧
    (∫ x in (0:ℝ)..1, SingleMode.zonalFlux a A w t x) = SingleMode.quadraticFlux a A ∧
    (a.im < 0 → A ≠ 0 → 0 < SingleMode.quadraticFlux a A) :=
  Proofs.single_flux a A w t

/-- The homogeneous boundary conditions identify the unique mean density
from the constant perturbation flux, including its value and sign. -/
theorem single_mean (ν Γ : ℝ) (hν : 0 < ν) :
    let M := SingleMode.meanProfile ν Γ
    M 0 = 0 ∧ M 1 = 0 ∧
    (∀ x, HasDerivAt M (-Γ/ν*Real.cos (2*π*x)) x ∧
      ν*deriv M x = Γ*(2*SingleMode.f x^2-1)) ∧
    ∀ (N : ℝ → ℝ) (C : ℝ), ContinuousOn N (Icc 0 1) → DifferentiableOn ℝ N (Ioo 0 1) →
      N 0 = 0 → N 1 = 0 →
      (∀ x ∈ Ioo (0:ℝ) 1, 2*Γ*SingleMode.f x^2-ν*deriv N x = C) →
      C = Γ ∧ Set.EqOn N M (Icc 0 1) :=
  Proofs.single_mean ν Γ hν

/-- The projection ratio, orthogonality and the measured reduction for
an arbitrary signed second sine coefficient. -/
theorem single_projection (b : ℝ) :
    let f := SingleMode.f
    (∫ x in (0:ℝ)..1, f x^2) = 1/2 ∧
    (∫ x in (0:ℝ)..1, f x^2*Real.cos (2*π*x))/(∫ x in (0:ℝ)..1, f x^2) = -1/2 ∧
    (∫ x in (0:ℝ)..1, f x*Real.sin (3*π*x)) = 0 ∧
    (∫ x in (0:ℝ)..1, 2*f x^2*(2*π*b*Real.cos (2*π*x))) = -π*b :=
  Proofs.single_projection b

/-- Positive-frequency cubic feedback has only the fundamental and
third radial harmonics. The mean bracket has the stated sign. -/
theorem single_feedback (ν Γ G : ℝ) (hν : 0 < ν) (A : ℂ) (w t x y : ℝ) :
    let p := SingleMode.wave A w t
    let F := SingleMode.feedback ν Γ A w t
    let H := Complex.I*2*A*SingleMode.phase w t y*↑(Γ/(2*ν))
    (-SingleMode.bracket p (fun x _ => ↑(SingleMode.meanProfile ν Γ x)) x y = F x y) ∧
    F x y = H*Complex.ofReal (SingleMode.f x-Real.sin (3*π*x)) ∧
    -(G:ℂ)*deriv (p x) y + H*↑(SingleMode.f x) = -Complex.ofReal (G-Γ/(2*ν))*deriv (p x) y ∧
    deriv (SingleMode.paired A w t x) y * ↑(deriv (SingleMode.meanProfile ν Γ) x) =
      F x y + star (F x y) :=
  Proofs.single_feedback ν Γ G hν A w t x y

/-- Neutrality of the projected linear response at cubic order, allowing
an arbitrary real frequency correction. -/
theorem single_truncation (c : Params) (hc : B2.At c c.G)
    (G γ : ℝ) (hG : 0 < G) (A : ℂ) :
    let E := Neutral.linear c
    let Γ := SingleMode.quadraticFlux (SingleMode.ρ c) A
    let shift := G-E-Γ/(2*c.D)
    ((SingleMode.slope c * ↑shift + Complex.I*↑γ).re = 0 ↔ Γ = 2*c.D*(G-E)) ∧
    (Γ = 2*c.D*(G-E) → G-Γ/(2*c.D) = E ∧
      1+Γ/(c.D*G) = SingleMode.nusselt E G) :=
  Proofs.single_truncation c hc G γ hG A

/-- The algebraic amplitude law at and above onset. It specifies the
norm and allows arbitrary phase in the formal truncation. -/
theorem single_amplitude (c : Params) (hc : B2.At c c.G) :
    let E := Neutral.linear c
    let a := SingleMode.ρ c
    let C := SingleMode.amplitudeScale c
    0 < C ∧
    (∀ G ≥ E, ∀ A : ℂ, SingleMode.quadraticFlux a A = 2*c.D*(G-E) ↔
      ‖A‖ = C*SingleMode.smallParameter E G) ∧
    (∀ G > E, ∃ A : ℂ, A ≠ 0 ∧ SingleMode.quadraticFlux a A = 2*c.D*(G-E)) ∧
    Tendsto (SingleMode.smallParameter E) (𝓝[>] E) (𝓝 0) :=
  Proofs.single_amplitude c hc

/-- The slope is that of the formal extrapolation as a function of drive. -/
theorem single_slope (E : ℝ) (hE : 0 < E) :
    SingleMode.nusselt E E = 1 ∧ HasDerivAt (SingleMode.nusselt E) (2/E) E :=
  Proofs.single_slope E hE

/-- At the illustrated drive, compare only the formal excess to the
reported spectral excess, including its rounding interval. -/
theorem single_extrapolation (c : Params) (hc : B2.At c (16/5)) :
    let e := SingleMode.nusselt (Neutral.linear c) c.G - 1
    e ∈ Ioo (20235/100000:ℝ) (20245/100000) ∧
    ∀ x ∈ Icc (62065/1000000:ℝ) (62075/1000000),
      e/x ∈ Ioo (3255/1000:ℝ) (3265/1000) :=
  Proofs.single_extrapolation c hc

/-- Numerical consequences of the two printed finite-difference inputs.
The hypotheses are rounding intervals for the signed coefficient and excess. -/
theorem single_measured (b e : ℝ) :
    let share := b/(-(16/5)*e/(2*π))
    (b ∈ Icc (-3024385/100000000:ℝ) (-3024375/100000000) →
      e ∈ Icc (61741055/1000000000:ℝ) (61741065/1000000000) →
      -π*b ∈ Ioo (950135/10000000:ℝ) (950145/10000000) ∧
      share ∈ Ioo (96175/100000:ℝ) (96185/100000)) ∧
    (b ∈ Icc (-3024245/100000000:ℝ) (-3024235/100000000) →
      e ∈ Icc (61737395/1000000000:ℝ) (61737405/1000000000) →
      -π*b ∈ Ioo (950085/10000000:ℝ) (950095/10000000) ∧
      share ∈ Ioo (96175/100000:ℝ) (96185/100000)) :=
  Proofs.single_measured b e

/-- The zero shell vanishes and the paired shell contributions sum to
instantaneous excess. The final implication covers a retained finite spectrum. -/
theorem single_shells (c : Params) (hL : c.Ly = 2*π) (u : Fields)
    (hu : SpatialTest c u) (t : ℝ) (ht : 0 ≤ t) :
    let F := SingleMode.shell c u t
    F 0 = 0 ∧ HasSum F (flux c u t/(c.D*c.G)) ∧
    ∀ N : ℕ, (∀ m : ℕ, N < m → ∀ x ∈ Icc (0:ℝ) 1,
      SkewFlux.yCoeff c u.φ t m x = 0) →
      (∑ m ∈ Finset.range (N+1), F m) = flux c u t/(c.D*c.G) :=
  Proofs.single_shells c hL u hu t ht

/-- Kinetic energies of the paired shells, including the zonal component. -/
theorem single_kinetic_shells (c : Params) (hL : c.Ly = 2*π) (u : Fields)
    (hu : SpatialTest c u) (t : ℝ) (ht : 0 ≤ t) :
    let K := SingleMode.kinetic c u t
    (∀ m, 0 ≤ K m) ∧ HasSum K (gradSq c u.φ t/2) ∧
    ∀ N : ℕ, (∀ m : ℕ, N < m → ∀ x ∈ Icc (0:ℝ) 1,
      SkewFlux.yCoeff c u.φ t m x = 0) →
      (∑ m ∈ Finset.range (N+1), K m) = gradSq c u.φ t/2 :=
  Proofs.single_kinetic_shells c hL u hu t ht

/-- The rational profiles B1 to B4 have the indicated exact even supports.
The two slopes have degree eight and the variance weights have degree two or eight. -/
theorem archive_support (f : Fixture) (hf : f ∈ [B1,B2,B3,B4]) :
    Archive.support f.a [2,4,6,8] ∧ Archive.support f.b [2,4,6,8] ∧
    Archive.support f.p (if f.G = 10 then [2,4,6,8] else [2]) :=
  Proofs.archive_support f hf

/-- The denominator is the drive. The stated variance floor is exactly
one minus the sum of absolute harmonics, with no rounding. -/
theorem archive_floor (f : Fixture) (hf : f ∈ [B1,B2,B3,B4,B5,Archive.reduced]) :
    f.den = f.G ∧ 0 < f.floor ∧ f.floor = 1-(f.p.map (fun u => |u.2|)).sum :=
  Proofs.archive_floor f hf

/-- The two B5 certificates share all the mathematical data. -/
theorem archive_B5 :
    Archive.reduced = B5 ∧
    ∀ f ∈ [B5,Archive.reduced], f.aE = 0 ∧ f.cφ = 0 ∧ f.aQ = 1 ∧ f.cζ = 1/2 ∧
      f.lam = 0 ∧ f.a = [] ∧ Archive.support f.b [2,4,6,8,10,12,14,16] ∧
      (∀ x, (f.profile 1).weight x = 1) ∧
      f.objective = 16507070211357/2000000000000 ∧
      f.objective ≤ 8253536/1000000 ∧ f.objective < 8254/1000 :=
  Proofs.archive_B5

/-- The earlier B5 profile gives a larger objective and uses the energy term. -/
theorem archive_earlier :
    Archive.earlier.Arithmetic ∧ Archive.earlier.cφ = 1 ∧ 0 < Archive.earlier.aE ∧
    Archive.earlier.objective = 4015416774096689964891/407483066087500000000 ∧
    B5.objective < Archive.earlier.objective ∧
    Archive.earlier.objective ≤ 9854193/1000000 :=
  Proofs.archive_earlier

/-- Failure of the full determinant test at K = 36. The enstrophy-free
test also lacks a positive first diagonal. Neither implies indefiniteness. -/
theorem archive_diagnostic (c : Params) (hc : B5.At c 2) :
    let P := B5.profile 1
    let s := spectrum 1 37
    let t := (1:ℝ)/37
    P.tailA c s t * P.tailB c s t < P.tailC c s t ^ 2 ∧
      P.tailA c s t - P.cζ*(c.D*s+c.α) = 0 :=
  Proofs.archive_diagnostic c hc

/-- B5, exact substitution of vorticity z = n+q and the adjoint mixed term. -/
theorem reduced_form (c : Params) (hc : B5.At c 2) (k : ℝ) (N : ℕ) (n q : ℕ → ℂ) :
    (Archive.reduced.profile 1).block c k N n q =
    Reduced.diagonal k N q + ∑ i ∈ Finset.range N,
      (Reduced.C (spectrum (i+1) k)*‖n i+q i‖^2 +
        2*realPair (Reduced.adjoint k N q i) (n i+q i)) :=
  Proofs.reduced_form c hc k N n q

/-- Exact elimination of the vorticity, including attainment at the minimizer. -/
theorem reduced_minimum (c : Params) (hc : B5.At c 2) (k : ℝ) (N : ℕ) (n q : ℕ → ℂ) :
    let P := Archive.reduced.profile 1
    let z := Reduced.minimizing k N q
    P.block c k N n q = Reduced.H k N q +
      ∑ i ∈ Finset.range N, Reduced.C (spectrum (i+1) k)*‖n i+q i-z i‖^2 ∧
    P.block c k N (z-q) q = Reduced.H k N q ∧
    Reduced.H k N q ≤ P.block c k N n q :=
  Proofs.reduced_minimum c hc k N n q

/-- Norm bound on the full PV slope, and the support of the adjoint. -/
theorem reduced_support (k : ℝ) (J N : ℕ) (q : ℕ → ℂ) :
    Reduced.mass N (Reduced.mulSlope N q) ≤ Reduced.b^2 * Reduced.mass N q ∧
    ∀ i : ℕ, i+16 < J → Reduced.adjoint k N (high J q) i = 0 :=
  Proofs.reduced_support k J N q

/-- Shifted support and the loss from completing the square on a tail. -/
theorem reduced_tail (k sq sz t : ℝ) (hk : 0 < k) (hz : 0 < sz) (ht : 0 ≤ t)
    (J N : ℕ) (q : ℕ → ℂ)
    (hq : ∀ i : ℕ, J ≤ i → i < N → sq ≤ spectrum (i+1) k)
    (hs : ∀ i : ℕ, J ≤ i+16 → i < N →
      sz ≤ spectrum (i+1) k ∧ k/spectrum (i+1) k ≤ t) :
    let x := high J q
    Reduced.mass N (Reduced.adjoint k N x) ≤
      (1/40 + Reduced.b*t)^2 * Reduced.mass N x ∧
    Reduced.margin sq sz t * Reduced.mass N x ≤ Reduced.H k N x :=
  Proofs.reduced_tail k sq sz t hk hz ht J N q hq hs

/-- Uniform positive lower bound starting at poloidal frequency 37. -/
theorem reduced_outer (k : ℝ) (hk : 37 ≤ k) (N : ℕ) (q : ℕ → ℂ) :
    0 < Reduced.outer ∧ Reduced.outer * Reduced.mass N q ≤ Reduced.H k N q :=
  Proofs.reduced_outer k hk N q

/-- At the retained frequencies the radial tail starts at 65 for q and 49 for z. -/
theorem reduced_radial (k : ℝ) (hk : 0 < k) (hu : k ≤ 36) (N : ℕ) (q : ℕ → ℂ) :
    40 < Reduced.radial k ∧
    Reduced.radial k * Reduced.mass N (high 64 q) ≤ Reduced.H k N (high 64 q) :=
  Proofs.reduced_radial k hk hu N q

/-- Exact compression of the difference of reduced forms. Only 80
intermediate modes and 96 PV modes are needed at every longer cutoff. -/
theorem reduced_band (k : ℝ) (N : ℕ) (hN : 96 ≤ N) (q : ℕ → ℂ) :
    Reduced.H k N q - Reduced.H k N (high 64 q) +
      Reduced.radial k * Reduced.mass 96 (high 64 q) = Reduced.augmented k q :=
  Proofs.reduced_band k N hN q

/-- Strict finite reduced test in its augmented form, equivalent by
square completion to the lower Schur test at radial cutoff 64. -/
theorem reduced_finite (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 36) (q : ℕ → ℂ)
    (hq : ∃ i < 96, q i ≠ 0) : 0 < Reduced.augmented k q :=
  Proofs.reduced_finite k hk hu q hq

/-- All modes by the reduced test with poloidal cutoff 36. -/
theorem reduced_blocks (c : Params) (hc : B5.At c 2) :
    (Archive.reduced.profile 1).BlocksPositive c :=
  Proofs.reduced_blocks c hc

/-- The common rational objective via the reduced B5 certificate. -/
theorem reduced_transport (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (hc : B5.At c 2) :
    Upper (c.nu (avg (flux c u))) (16507070211357/2000000000000) :=
  Proofs.reduced_transport c u hu hc

/-- Earlier B5 input. Its own profile satisfies the continuous weight condition. -/
theorem earlier_valid :
    (Archive.earlier.profile 1).Valid ∧
    ∀ x ∈ Icc (0:ℝ) 1, (Archive.earlier.floor:ℝ) ≤ (Archive.earlier.profile 1).weight x :=
  Proofs.earlier_valid

/-- The superseded B5 check at its original radial and poloidal cutoffs. -/
theorem earlier_finite (c : Params) (hc : Archive.earlier.At c 2) :
    (Archive.earlier.profile 1).FiniteTests c 32 64 8 :=
  Proofs.earlier_finite c hc

/-- B5, all modes at the earlier weights and their exact continuum ceiling. -/
theorem earlier_transport (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (hc : B5.At c 2) :
    (Archive.earlier.profile 1).BlocksPositive c ∧
    Upper (c.nu (avg (flux c u))) (4015416774096689964891/407483066087500000000) :=
  Proofs.earlier_transport c u hu hc

/-- Appendix B.3. Split the actual form (B3), retaining the two profile
contributions separately. -/
theorem tail_decomposition (P : Profile) (c : Params) (k : ℝ) (N : ℕ) (x y : ℕ → ℂ) :
    P.block c k N x y =
      P.aE*c.D*TailSteps.diffusion k N x + P.aQ*c.D*TailSteps.diffusion k N y +
      TailSteps.common P c k N x y + TailSteps.resistive P c k N x y +
      TailSteps.remainder P c k N x y + P.γ*TailSteps.weighted P N y +
      TailSteps.constant k (-P.aE*c.G+P.lam/2) (P.aQ*c.G) N x y +
      TailSteps.oscillatory P k N x y :=
  Proofs.tail_decomposition P c k N x y

/-- Constant self-terms vanish. Opposite mixed pairings leave a difference. -/
theorem tail_constant_self (k u v : ℝ) (N : ℕ) (x y : ℕ → ℂ) :
    TailSteps.constant k u 0 N x 0 = 0 ∧ TailSteps.constant k 0 v N 0 y = 0 ∧
    TailSteps.constant k u v N x y =
      ∑ i ∈ Finset.range N, 2*(k/spectrum (i+1) k)*(u-v)*realPair (x i) (Complex.I*y i) :=
  Proofs.tail_constant_self k u v N x y

/-- Absolute cost of the constant mixed terms. -/
theorem tail_constant_bound (u v : ℝ) (k s t : ℝ) (J N : ℕ)
    (hz : TailSteps.Zone k s t J N) (n q : ℕ → ℂ) :
    let x := high J n
    let y := high J q
    |TailSteps.constant k u v N x y| ≤ 2*t*|u-v| * TailSteps.size N x*TailSteps.size N y :=
  Proofs.tail_constant_bound u v k s t J N hz n q

/-- Absolute cost of the nonconstant parts of both profiles. -/
theorem tail_oscillatory_bound (P : Profile) (hP : P.Valid) (k s t : ℝ) (J N : ℕ)
    (hz : TailSteps.Zone k s t J N) (n q : ℕ → ℂ) :
    let x := high J n
    let y := high J q
    let f := P.aE*amplitude P.a
    let h := P.aQ*amplitude P.b
    let X := TailSteps.size N x
    let Y := TailSteps.size N y
    |TailSteps.oscillatory P k N x y| ≤ 2*t*f*X^2 + 2*t*h*Y^2 + 2*t*(f+h)*X*Y :=
  Proofs.tail_oscillatory_bound P hP k s t J N hz n q

/-- Each separate diffusion term has the spectral floor. -/
theorem tail_diffusion (k s t : ℝ) (J N : ℕ)
    (hz : TailSteps.Zone k s t J N) (n : ℕ → ℂ) :
    s * TailSteps.size N (high J n)^2 ≤ TailSteps.diffusion k N (high J n) :=
  Proofs.tail_diffusion k s t J N hz n

/-- The common kinetic and enstrophy dissipation and both lower bounds. -/
theorem tail_common_loss (P : Profile) (c : Params) (hP : P.Valid)
    (k s t : ℝ) (J N : ℕ)
    (hz : TailSteps.Zone k s t J N) (n q : ℕ → ℂ) :
    let x := high J n
    let y := high J q
    let D := P.commonLoss c s
    0 ≤ D ∧ D * TailSteps.size N (x+y)^2 ≤ TailSteps.common P c k N x y ∧
    D * (TailSteps.size N x^2 + TailSteps.size N y^2 - 2*TailSteps.size N x*TailSteps.size N y)
      ≤ D * TailSteps.size N (x+y)^2 :=
  Proofs.tail_common_loss P c hP k s t J N hz n q

/-- The inverse-Laplacian square and the additional density self-term are nonnegative. -/
theorem tail_resistive_split (P : Profile) (c : Params) (hP : P.Valid)
    (k : ℝ) (N : ℕ) (x y : ℕ → ℂ) :
    TailSteps.resistive P c k N x y = P.aE*c.α*TailSteps.size N x^2 +
      TailSteps.self P c k N x + TailSteps.square P c k N x y + TailSteps.mixed P c k N x y ∧
    0 ≤ TailSteps.self P c k N x ∧ 0 ≤ TailSteps.square P c k N x y :=
  Proofs.tail_resistive_split P c hP k N x y

/-- The resistive cross-term cost and the resulting one-sided estimate. -/
theorem tail_resistive_bound (P : Profile) (c : Params) (hP : P.Valid)
    (k s t : ℝ) (J N : ℕ)
    (hz : TailSteps.Zone k s t J N) (n q : ℕ → ℂ) :
    let x := high J n
    let y := high J q
    let loss := P.aE*c.α*(1+P.cφ)*TailSteps.size N x*TailSteps.size N y/s
    |TailSteps.mixed P c k N x y| ≤ loss ∧
    P.aE*c.α*TailSteps.size N x^2 - loss ≤ TailSteps.resistive P c k N x y :=
  Proofs.tail_resistive_bound P c hP k s t J N hz n q

/-- Lower bound on the remainder of the enstrophy term. -/
theorem tail_enstrophy_mixed (P : Profile) (c : Params) (hP : P.Valid)
    (k : ℝ) (N : ℕ) (x y : ℕ → ℂ) :
    P.cζ*c.α*(TailSteps.size N x^2 - TailSteps.size N x*TailSteps.size N y) ≤
      TailSteps.remainder P c k N x y :=
  Proofs.tail_enstrophy_mixed P c hP k N x y

/-- The weight estimate holds with any pointwise lower bound on the profile. -/
theorem tail_weight_floor (P : Profile) (hP : P.Valid) (p : ℝ)
    (hp : ∀ r ∈ Icc (0:ℝ) 1, p ≤ P.weight r) (N : ℕ) (y : ℕ → ℂ) :
    p*TailSteps.size N y^2 ≤ TailSteps.weighted P N y :=
  Proofs.tail_weight_floor P hP p hp N y

/-- Appendix B.3, (B4). The two-variable lower bound before the determinant test. -/
theorem tail_quadratic (P : Profile) (c : Params) (hP : P.Valid)
    (p : ℝ) (hp : P.γ = 0 ∨ ∀ r ∈ Icc (0:ℝ) 1, p ≤ P.weight r)
    (k s t : ℝ) (J N : ℕ)
    (hz : TailSteps.Zone k s t J N) (n q : ℕ → ℂ) :
    let x := high J n
    let y := high J q
    let X := TailSteps.size N x
    let Y := TailSteps.size N y
    P.tailA c s t * X^2 + TailSteps.coeffB P c s t p * Y^2 -
      2*P.tailC c s t * X * Y ≤ P.block c k N x y :=
  Proofs.tail_quadratic P c hP p hp k s t J N hz n q

/-- The uniform tail margin for an arbitrary certified weight floor. -/
theorem tail_general_margin (P : Profile) (c : Params) (hP : P.Valid)
    (p : ℝ) (hp : P.γ = 0 ∨ ∀ r ∈ Icc (0:ℝ) 1, p ≤ P.weight r)
    (k s t : ℝ) (J N : ℕ)
    (hz : TailSteps.Zone k s t J N) (htest : TailSteps.Test P c s t p) (n q : ℕ → ℂ) :
    let x := high J n
    let y := high J q
    0 < TailSteps.margin P c s t p ∧
    TailSteps.margin P c s t p * modeMass N x y ≤ P.block c k N x y :=
  Proofs.tail_general_margin P c hP p hp k s t J N hz htest n q

/-- Exact square completion for the secondary enstrophy estimate. -/
theorem tail_enstrophy_square (ν α s : ℝ) (n z : ℂ) (hs : 0 < s) (hν : 0 < ν) :
    ν*s*‖z‖^2 + α*realPair n z =
      ν*s*‖z + (↑(α/(2*ν*s)):ℂ)*n‖^2 - α^2/(4*ν*s)*‖n‖^2 :=
  Proofs.tail_enstrophy_square ν α s n z hs hν

/-- Comparison with the same form at zero enstrophy weight.
The first inequality charges only the density. The second transfers any floor. -/
theorem tail_secondary (P : Profile) (c : Params) (hP : P.Valid)
    (k s t : ℝ) (J N : ℕ)
    (hz : TailSteps.Zone k s t J N) (n q : ℕ → ℂ) :
    let x := high J n
    let y := high J q
    let base := (TailSteps.withoutEnstrophy P).block c k N x y
    let loss := P.cζ*c.α^2/(4*c.D*s)
    base - loss*TailSteps.size N x^2 ≤ P.block c k N x y ∧
    ∀ δ : ℝ, δ * modeMass N x y ≤ base → (δ-loss) * modeMass N x y ≤ P.block c k N x y :=
  Proofs.tail_secondary P c hP k s t J N hz n q

/-- The outer test at K+1 covers every larger poloidal frequency. -/
theorem tail_poloidal_margin (P : Profile) (c : Params) (hP : P.Valid)
    (p : ℝ) (hp : P.γ = 0 ∨ ∀ r ∈ Icc (0:ℝ) 1, p ≤ P.weight r)
    (K : ℕ) (htest : TailSteps.Test P c (spectrum 1 (↑(K+1))) (1/↑(K+1)) p)
    (k : ℕ) (hk : K < k) (N : ℕ) (n q : ℕ → ℂ) :
    let δ := TailSteps.margin P c (spectrum 1 (↑(K+1))) (1/↑(K+1)) p
    0 < δ ∧ δ * modeMass N n q ≤ P.block c k N n q :=
  Proofs.tail_poloidal_margin P c hP p hp K htest k hk N n q

/-- At fixed positive frequency the radial test applies from J+1 onward. -/
theorem tail_radial_margin (P : Profile) (c : Params) (hP : P.Valid)
    (p : ℝ) (hp : P.γ = 0 ∨ ∀ r ∈ Icc (0:ℝ) 1, p ≤ P.weight r)
    (k : ℝ) (hk : 0 < k) (J : ℕ)
    (htest : TailSteps.Test P c (spectrum (J+1) k) (k/spectrum (J+1) k) p)
    (N : ℕ) (n q : ℕ → ℂ) :
    let δ := TailSteps.margin P c (spectrum (J+1) k) (k/spectrum (J+1) k) p
    0 < δ ∧ δ * modeMass N (high J n) (high J q) ≤ P.block c k N (high J n) (high J q) :=
  Proofs.tail_radial_margin P c hP p hp k hk J htest N n q

/-- Deleting the pure tail leaves only the low block and the coupling.
Extending the tail past its first d indices does not change either. -/
theorem tail_coupling_band (P : Profile) (c : Params) (k : ℝ)
    (J d N : ℕ) (hb : P.Band d) (hN : J+d ≤ N) (n q : ℕ → ℂ) :
    P.block c k N n q - P.block c k N (high J n) (high J q) =
      P.block c k (J+d) n q - P.block c k (J+d) (high J n) (high J q) :=
  Proofs.tail_coupling_band P c k J d N hb hN n q

/-- The finite replacement by the margin times the identity bounds the full
form from below, keeping the mass beyond the coupling band. -/
theorem tail_augmented_lower (P : Profile) (c : Params) (k : ℝ)
    (J d N : ℕ) (hb : P.Band d) (hN : J+d ≤ N) (δ : ℝ) (hδ : 0 < δ)
    (n q : ℕ → ℂ)
    (ht : δ * modeMass N (high J n) (high J q) ≤ P.block c k N (high J n) (high J q)) :
    let x := high J n
    let y := high J q
    P.augmented c k J d δ n q ≤
      P.augmented c k J d δ n q + δ*(modeMass N x y - modeMass (J+d) x y) ∧
    P.augmented c k J d δ n q + δ*(modeMass N x y - modeMass (J+d) x y) ≤
      P.block c k N n q :=
  Proofs.tail_augmented_lower P c k J d N hb hN δ hδ n q ht

/-- Schur comparison on a real inner product space, for fixed low vector
and coupling vector w. The original tail infimum need not be attained. -/
theorem tail_schur_variational {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (L δ : ℝ) (hδ : 0 < δ) (w : Y) (T : Y → ℝ) (hT : ∀ y, δ * ‖y‖^2 ≤ T y) :
    (⨅ y : Y, L + 2 * inner ℝ w y + δ * ‖y‖^2) = L - δ⁻¹ * ‖w‖^2 ∧
    L - δ⁻¹ * ‖w‖^2 ≤ ⨅ y : Y, L + 2 * inner ℝ w y + T y :=
  Proofs.tail_schur_variational L δ hδ w T hT

/-- Real matrix form of the Schur comparison. The tail floor gives
invertibility, and the matrix order is tested on all low vectors. -/
theorem tail_schur_matrix (m n : ℕ) (L : Matrix (Fin m) (Fin m) ℝ)
    (E : Matrix (Fin m) (Fin n) ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    (δ : ℝ) (hδ : 0 < δ)
    (hT : ∀ y : Fin n → ℝ, δ * dotProduct y y ≤ dotProduct y (T.mulVec y)) :
    IsUnit T ∧ ∀ x : Fin m → ℝ,
      dotProduct x ((L - δ⁻¹ • (E * E.transpose)).mulVec x) ≤
      dotProduct x ((L - E * T⁻¹ * E.transpose).mulVec x) :=
  Proofs.tail_schur_matrix m n L E T δ hδ hT

/-- Strict augmented tests at the full radial cutoffs. The stronger
finite claim includes vectors supported entirely in the coupling band. -/
theorem archive_strict (f : Fixture) (J d : ℕ)
    (hf : (f ∈ [B1,B2,B3,B4,Archive.earlier] ∧ J = 32 ∧ d = 8) ∨
      (f = B5 ∧ J = 64 ∧ d = 16)) (c : Params) (hc : f.At c f.G)
    (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 64) (n q : ℕ → ℂ)
    (hz : ∃ i < J+d, n i ≠ 0 ∨ q i ≠ 0) :
    let s := spectrum (J+1) k
    let P := f.profile 1
    0 < P.augmented c k J d (P.tailMargin c s (k/s)) n q :=
  Proofs.archive_strict f J d hf c hc k hk hu n q hz

/-- Every nonzero finite section at each positive frequency is positive
at the drive used for the archive tests. -/
theorem archive_strict_blocks (f : Fixture) (hf : f ∈ [B1,B2,B3,B4,B5,Archive.earlier])
    (c : Params) (hc : f.At c f.G) (k : ℕ) (hk : 1 ≤ k) (N : ℕ) (n q : ℕ → ℂ)
    (hz : ∃ i < N, n i ≠ 0 ∨ q i ≠ 0) :
    0 < (f.profile 1).block c k N n q :=
  Proofs.archive_strict_blocks f hf c hc k hk N n q hz

/-- For any unequal diffusivities and prescribed positive time there are
smooth global stress-free solutions whose PV starts between its wall
values and takes an arbitrary prescribed value at the midpoint. -/
theorem unequal_pv_example (c : Params) (hne : c.μ ≠ c.D) (T r : ℝ) (hT : 0 < T) :
    ∃ u : Fields, Solution c u .stressFree ∧
      (∀ x ∈ Icc (0:ℝ) 1, ∀ y, u.pv c 0 x y = -c.G*(1-x) ∧ u.pv c 0 x y ∈ Icc (-c.G) 0) ∧
      ∀ y, u.pv c T (1/2) y = r :=
  Proofs.unequal_pv_example c hne T r hT

/-- The upper and lower wall values can each be crossed. -/
theorem unequal_pv_escape (c : Params) (hne : c.μ ≠ c.D) (T : ℝ) (hT : 0 < T) :
    let ok := fun u : Fields => Solution c u .stressFree ∧
      ∀ x ∈ Icc (0:ℝ) 1, ∀ y, u.pv c 0 x y ∈ Icc (-c.G) 0
    (∃ u : Fields, ok u ∧ 0 < u.pv c T (1/2) 0) ∧
    (∃ v : Fields, ok v ∧ v.pv c T (1/2) 0 < -c.G) :=
  Proofs.unequal_pv_escape c hne T hT

/-- The non-zonal linearized generator has the stated eigenvectors. Here `μ = D`. -/
theorem onset_generator (c : Params) (he : c.μ = c.D)
    (s k : ℝ) (hs : 0 < s) (z : ℂ) :
    let A := Neutral.generator c s k
    Neutral.Eigen c s k z ↔ ∃ v : ℂ × ℂ, v ≠ 0 ∧ A v = z • v :=
  Proofs.onset_generator c he s k hs z

/-- At onset a positive poloidal mode has negative temporal frequency and nonzero phase speed. Its generator is not symmetric for any complex inner product, of
which only scaling and positivity on the diagonal are used. Here `μ = D` and `α > 0`. -/
theorem onset_travelling (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (hc : c.G = Neutral.linear c) :
    ∃ m : ℕ, 1 ≤ m ∧
      let k := wave c m
      let s := spectrum 1 k
      let ω := Neutral.frequency c s k
      let A := Neutral.generator c s k
      ω < 0 ∧ 0 < -ω/k ∧ Neutral.Eigen c s k (Complex.I*ω) ∧
      ∀ B : (ℂ × ℂ) → (ℂ × ℂ) → ℂ, (∀ v ≠ 0, 0 < (B v v).re) →
        (∀ z : ℂ, ∀ v, B (z • v) v = star z * B v v ∧ B v (z • v) = z * B v v) →
        ¬ ∀ x y, B (A x) y = B x (A y) :=
  Proofs.onset_travelling c he ha hc

/-- Appendix B.4. At any positive target drive the two slopes and the
flux multiplier scale together. Neither the variance profile nor its multiplier changes. -/
theorem transfer_slopes (P : Profile) (c₀ c : Params) (h : P.Valid) :
    let t := c.G/c₀.G
    let R := DriveTransfer.profile t P
    0 < t ∧ (t ≤ 1 ↔ c.G ≤ c₀.G) ∧ R.Valid ∧
    R.lam = t*P.lam ∧ R.γ = P.γ ∧ R.weight = P.weight ∧
    (∀ x, R.densitySlope c x = t*P.densitySlope c₀ x ∧ R.pvSlope c x = t*P.pvSlope c₀ x) :=
  Proofs.transfer_slopes P c₀ c h

/-- The two wall integrals and the squared norms of the new slopes. -/
theorem transfer_integrals (P : Profile) (c₀ c : Params) (h : P.Valid) :
    let t := c.G/c₀.G
    let R := DriveTransfer.profile t P
    (∫ x in (0:ℝ)..1, R.densitySlope c x) = -c.G ∧
    (∫ x in (0:ℝ)..1, R.pvSlope c x) = c.G ∧
    Lifted.cost (R.densitySlope c) = t^2*Lifted.cost (P.densitySlope c₀) ∧
    Lifted.cost (R.pvSlope c) = t^2*Lifted.cost (P.pvSlope c₀) :=
  Proofs.transfer_integrals P c₀ c h

/-- Each term inside the numerator of the master bound scales quadratically.
The numerator after division by G scales linearly, as does the denominator. -/
theorem transfer_cost (P : Profile) (c₀ c : Params) (h : P.Valid)
    (hD : c.D = c₀.D) (hd : 0 < P.den c₀) :
    let t := c.G/c₀.G
    let R := DriveTransfer.profile t P
    R.den c = t*P.den c₀ ∧ 0 < R.den c ∧ c.G*R.den c = t^2*(c₀.G*P.den c₀) ∧
    R.aE*Lifted.cost (R.densitySlope c) = t^2*(P.aE*Lifted.cost (P.densitySlope c₀)) ∧
    R.aQ*Lifted.cost (R.pvSlope c) = t^2*(P.aQ*Lifted.cost (P.pvSlope c₀)) ∧
    R.lam*c.G = t^2*(P.lam*c₀.G) ∧
    R.γ*c.G^2/(4*c.D) = t^2*(P.γ*c₀.G^2/(4*c₀.D)) ∧
    R.cost = t^2*P.cost ∧ Combination.numerator c R = t*Combination.numerator c₀ P ∧
    R.objective c = P.objective c₀ :=
  Proofs.transfer_cost P c₀ c h hD hd

/-- The real-coefficient operation specializes to the rational archive profiles. -/
theorem transfer_fixture (f : Fixture) (t : ℝ) :
    DriveTransfer.profile t (f.profile 1) = f.profile t :=
  Proofs.transfer_fixture f t

/-- The two matrix representations give (B2) and (B3) on every finite section. -/
theorem transfer_coordinates (P : Profile) (c : Params) (k : ℝ) (N : ℕ) (n φ q : ℕ → ℂ) :
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      DriveTransfer.cell P c k i j (n i) (φ i) (n j) (φ j)) = ModalMatrix.form P c k N n φ ∧
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      DriveTransfer.pvCell P c k i j (n i) (q i) (n j) (q j)) = ↑(P.block c k N n q) :=
  Proofs.transfer_coordinates P c k N n φ q

/-- Entrywise real and imaginary parts and exact interpolation in both coordinate
systems. Arbitrary real vectors include the two coordinate vectors on each side. -/
theorem transfer_entries (P : Profile) (c₀ c : Params)
    (hD : c.D = c₀.D) (hα : c.α = c₀.α) (k : ℝ) (i j : ℕ) (a b x y : ℝ) :
    let t := c.G/c₀.G
    let R := DriveTransfer.profile t P
    DriveTransfer.Interpolates t
      (DriveTransfer.cell P c₀ k i j a b x y) (DriveTransfer.cell R c k i j a b x y) ∧
    DriveTransfer.Interpolates t
      (DriveTransfer.pvCell P c₀ k i j a b x y) (DriveTransfer.pvCell R c k i j a b x y) :=
  Proofs.transfer_entries P c₀ c hD hα k i j a b x y

/-- The conjugated matrix is evaluated by conjugating the test vector in (B2). -/
theorem transfer_potential (P : Profile) (c₀ c : Params)
    (hD : c.D = c₀.D) (hα : c.α = c₀.α) (k : ℝ) (N : ℕ) (n φ : ℕ → ℂ) :
    let t := c.G/c₀.G
    let R := DriveTransfer.profile t P
    ModalMatrix.form R c k N n φ =
      ((1+(t:ℂ))/2)*ModalMatrix.form P c₀ k N n φ +
      ((1-(t:ℂ))/2)*ModalMatrix.form P c₀ k N (fun i => star (n i)) (fun i => star (φ i)) :=
  Proofs.transfer_potential P c₀ c hD hα k N n φ

/-- Equation (B5) in density and PV coordinates, for arbitrary complex test vectors. -/
theorem transfer_pv (P : Profile) (c₀ c : Params)
    (hD : c.D = c₀.D) (hα : c.α = c₀.α) (k : ℝ) (N : ℕ) (n q : ℕ → ℂ) :
    let t := c.G/c₀.G
    let R := DriveTransfer.profile t P
    R.block c k N n q =
      (1+t)/2*P.block c₀ k N n q +
      (1-t)/2*P.block c₀ k N (fun i => star (n i)) (fun i => star (q i)) :=
  Proofs.transfer_pv P c₀ c hD hα k N n q

/-- The conjugate combination preserves every common lower margin, including zero. -/
theorem transfer_margin (P : Profile) (c₀ c : Params)
    (hD : c.D = c₀.D) (hα : c.α = c₀.α) (hG : c.G ≤ c₀.G)
    (k : ℝ) (N : ℕ) (δ : ℝ)
    (hp : ∀ n q, δ*modeMass N n q ≤ P.block c₀ k N n q) :
    let R := DriveTransfer.profile (c.G/c₀.G) P
    ∀ n q, δ*modeMass N n q ≤ R.block c k N n q :=
  Proofs.transfer_margin P c₀ c hD hα hG k N δ hp

/-- Either coordinate test for nonnegativity transfers at each fixed frequency. -/
theorem transfer_positive (P : Profile) (c₀ c : Params)
    (hD : c.D = c₀.D) (hα : c.α = c₀.α) (hG : c.G ≤ c₀.G) (k : ℝ) (N : ℕ) :
    let R := DriveTransfer.profile (c.G/c₀.G) P
    ((∀ n q, 0 ≤ P.block c₀ k N n q) → ∀ n q, 0 ≤ R.block c k N n q) ∧
    ((∀ n φ, 0 ≤ (ModalMatrix.form P c₀ k N n φ).re) →
      ∀ n φ, 0 ≤ (ModalMatrix.form R c k N n φ).re) :=
  Proofs.transfer_positive P c₀ c hD hα hG k N

/-- At a common period the same positive poloidal frequencies are admissible. -/
theorem transfer_blocks (P : Profile) (c₀ c : Params)
    (hD : c.D = c₀.D) (hα : c.α = c₀.α) (hG : c.G ≤ c₀.G)
    (hL : c.Ly = c₀.Ly) (hp : P.BlocksPositive c₀) :
    (DriveTransfer.profile (c.G/c₀.G) P).BlocksPositive c :=
  Proofs.transfer_blocks P c₀ c hD hα hG hL hp

/-- The old objective bounds transport for every compatible smooth global solution at the lower drive. No solution at the reference drive is required. Here `μ =
D`. -/
theorem transfer_continuum (P : Profile) (c₀ c : Params)
    (hD : c.D = c₀.D) (hα : c.α = c₀.α) (hG : c.G ≤ c₀.G)
    (hL : c.Ly = c₀.Ly) (h : P.Valid) (hd : 0 < P.den c₀) (hp : P.BlocksPositive c₀)
    (he : c.μ = c.D) (u : Fields) (hu : Solution c u .stressFree) :
    let R := DriveTransfer.profile (c.G/c₀.G) P
    R.Positive c ∧ Upper (c.nu (avg (flux c u))) (P.objective c₀) :=
  Proofs.transfer_continuum P c₀ c hD hα hG hL h hd hp he u hu

/-- Analytical comparison table, skew PV. Both displayed factors bound total transport. The excess is at most a constant times G²/(αD). Here `μ = D`, `α > 0`
and the period is `2π`. -/
theorem table_skew (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) (hL : c.Ly = 2*π) :
    ∀ f ∈ ([17/20,8283/10000] : List ℝ),
      Upper (c.nu (avg (flux c u))) (1+f*c.G^2*Weight.B c/(4*c.D)) ∧
      f*c.G^2*Weight.B c/(4*c.D) ≤ f/(16*(1+π^2))*(c.G^2/(c.α*c.D)) :=
  Proofs.table_skew c u hu he ha hL

/-- Analytical comparison table, kinetic PV. The bound on the excess is uniform in the period and has the stated dependence on the parameters. Here `μ = D` and
`α > 0`. -/
theorem table_kinetic (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) :
    let e := c.α*c.G/(8*c.D)*Weight.factor c (Weight.maximumAt c)
    Upper (c.nu (avg (flux c u))) (1+e) ∧
    Upper (fun T => c.nu (avg (flux c u)) T-1) e ∧
    e ≤ 9/(128*√3*π^3)*(c.α*c.G/c.D^2) :=
  Proofs.table_kinetic c u hu he ha

/-- Both cosine improvements of the viscosity-only kinetic estimate, in total transport units at an arbitrary positive period. Here `μ = D` and `α > 0`. -/
theorem table_kinetic_factors (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) :
    ∀ f ∈ ([17/20,8283/10000] : List ℝ),
      Upper (c.nu (avg (flux c u))) (1+f*(9/(128*√3*π^3))*(c.α*c.G/c.D^2)) :=
  Proofs.table_kinetic_factors c u hu he ha

/-- The projected coupling is the difference of the two projected fields. -/
theorem projected_coupling (c : Params) (u : Fields) (wall : Wall) (hu : Solution c u wall)
    (t : ℝ) (ht : 0 ≤ t) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    fluct c (u.φ-u.n) t x y = fluct c u.φ t x y - fluct c u.n t x y :=
  Proofs.projected_coupling c u wall hu t ht x hx y

/-- The radial background cancels the explicit drive from the equation
for the total density. Both wall conditions permit this identity. -/
theorem total_density_equation (c : Params) (u : Fields) (wall : Wall) (hu : Solution c u wall)
    (t : ℝ) (ht : 0 < t) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) (y : ℝ) :
    let N := u.totalDensity c
    dt N t x y + jac u.φ N t x y = c.α*fluct c (u.φ-u.n) t x y + c.D*lap N t x y :=
  Proofs.total_density_equation c u wall hu t ht x hx y

/-- Exact minimum of the potential terms in the kinetic comparison. -/
theorem kinetic_price_minimum (c : Params) (β k : ℝ) (hβ : 0 < β) (j : ℕ) (hj : 1 ≤ j)
    (q φ : ℂ) :
    let a := β*Weight.M c (spectrum j k)
    let r := (↑(β*c.α) + Complex.I*(k:ℂ))*q
    let z := -r/(↑(2*a):ℂ)
    0 < a ∧
    a*‖φ‖^2 + realPair r φ =
      a*‖φ-z‖^2 - Weight.price c β k j*‖q‖^2 :=
  Proofs.kinetic_price_minimum c β k hβ j hj q φ

/-- The Schur test in Appendix A.4 is equivalent to nonnegativity of
the original form on all finite sine polynomials. -/
theorem kinetic_schur_iff (c : Params) (β γ k : ℝ) (hβ : 0 < β) (p : ℝ → ℝ) :
    Weight.Dominates p γ (Weight.price c β k) ↔
      ∀ (N : ℕ) (q φ : ℕ → ℂ),
      0 ≤ (∑ i ∈ Finset.range N,
        (β*Weight.M c (spectrum (i+1) k)*‖φ i‖^2 +
          realPair ((↑(β*c.α)+Complex.I*(k:ℂ))*q i) (φ i))) +
        γ * ∫ x in (0:ℝ)..1, p x * ‖Weight.polynomial N q x‖^2 :=
  Proofs.kinetic_schur_iff c β γ k hβ p

/-- Both steps of the short-period price estimate, including the first frequency. -/
theorem kinetic_short_chain (c : Params) (ha : 0 < c.α) (hl : c.Ly = π/√(1+π^2)) :
    let u := √(1+π^2)
    wave c 1 = 2*u ∧ (∀ m : ℕ, 1 ≤ m → 2*u ≤ wave c m) ∧
    ∀ k : ℝ, 2*u ≤ |k| → ∀ j : ℕ, 1 ≤ j →
      Weight.thinPrice c (2*u/c.α) k j ≤ (4*u^2+k^2)/(8*u*(u^2+k^2)) ∧
      (4*u^2+k^2)/(8*u*(u^2+k^2)) ≤ 1/(5*u) :=
  Proofs.kinetic_short_chain c ha hl

/-- Optimizer after dropping the resistive term alone. -/
theorem kinetic_viscous_maximum (ν : ℝ) (hν : 0 < ν) :
    let F := fun t : ℝ => √t/(ν*(π^2+t)^2)
    F (π^2/3) = 9/(16*√3*π^3*ν) ∧ IsGreatest (F '' Ici 0) (F (π^2/3)) :=
  Proofs.kinetic_viscous_maximum ν hν

/-- Actual unit-weight comparison before applying a cosine improvement. Here `μ = D`, `α > 0` and the period is `2π`. -/
theorem unweighted_pv (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) (hL : c.Ly = 2*π) :
    Weight.Dominates (fun _ => 1) 1 Weight.envelope ∧
    Upper (avg (flux c u)) (c.G^3*Weight.B c/4) ∧
    Upper (c.nu (avg (flux c u))) (1+c.G^2*Weight.B c/(4*c.D)) :=
  Proofs.unweighted_pv c u hu he ha hL

/-- Continuous frequency comparison after omitting viscosity in H only. -/
theorem unweighted_continuous (α : ℝ) (ha : 0 < α) :
    let d := fun (j : ℕ) (k : ℝ) => k^2/((1+spectrum j k)^2*α)
    let b := 1/(4*(1+π^2)*α)
    d 1 (√(1+π^2)) = b ∧ ∀ j : ℕ, 1 ≤ j → ∀ k : ℝ, d j k ≤ b :=
  Proofs.unweighted_continuous α ha

/-- Appendix A.2. The residuals vanish exactly for solutions among
smooth periodic fields with the stress-free traces. -/
theorem variation_residuals (c : Params) (u : Fields) :
    Solution c u .stressFree ↔ SpatialTest c u ∧
      ∀ t > 0, ∀ x ∈ Ioo (0:ℝ) 1, ∀ y,
        Variation.vorticity c u t x y = 0 ∧ Variation.density c u t x y = 0 :=
  Proofs.variation_residuals c u

/-- Exact expansions about conduction. The only quadratic terms are the two Jacobians. -/
theorem variation_scale (c : Params) (u : Fields)
    (hφ : smooth u.φ) (hn : smooth u.n) (a : ℝ)
    (t x y : ℝ) (ht : 0 < t) (hx : x ∈ Ioo (0:ℝ) 1) :
    let v := Variation.scale a u
    v.ζ t x y = a*u.ζ t x y ∧
    fluct c (v.φ-v.n) t x y = a*fluct c (u.φ-u.n) t x y ∧
    Variation.vorticity c v t x y = a*Variation.firstV c u t x y + a^2*jac u.φ u.ζ t x y ∧
    Variation.density c v t x y = a*Variation.firstN c u t x y + a^2*jac u.φ u.n t x y :=
  Proofs.variation_scale c u hφ hn a t x y ht hx

/-- Directional derivatives of both full residuals at zero amplitude. -/
theorem variation_first (c : Params) (u : Fields)
    (hφ : smooth u.φ) (hn : smooth u.n)
    (t x y : ℝ) (ht : 0 < t) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun a => Variation.vorticity c (Variation.scale a u) t x y)
      (Variation.firstV c u t x y) 0 ∧
    HasDerivAt (fun a => Variation.density c (Variation.scale a u) t x y)
      (Variation.firstN c u t x y) 0 :=
  Proofs.variation_first c u hφ hn t x y ht hx

/-- Pointwise characterization of the first variation on the open channel. -/
theorem variation_linearized (c : Params) (u : Fields)
    (hφ : smooth u.φ) (hn : smooth u.n) :
    Variation.Linearized c u ↔ ∀ t > 0, ∀ x ∈ Ioo (0:ℝ) 1, ∀ y,
      Variation.firstV c u t x y = 0 ∧ Variation.firstN c u t x y = 0 :=
  Proofs.variation_linearized c u hφ hn

/-- The normalized real carrier is smooth with the indicated temporal, poloidal and Laplacian actions. -/
theorem variation_carrier (j : ℕ) (k : ℝ) (z A : ℂ) (t x y : ℝ)
    (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) :
    let f := Variation.carrier j k z A
    smooth f ∧ dt f t x y = Variation.carrier j k z (z*A) t x y ∧
    dy f t x y = Variation.carrier j k z (Complex.I*k*A) t x y ∧
    lap f t x y = -spectrum j k * f t x y :=
  Proofs.variation_carrier j k z A t x y ht hx

/-- Both signed non-zonal frequencies are periodic, have zero mean and
are unchanged by the non-zonal projection. -/
theorem variation_projection (c : Params) (j : ℕ) (m : ℤ) (hm : m ≠ 0)
    (z A : ℂ) (t x y : ℝ) :
    let k := SkewFlux.waveNumber c m
    let f := Variation.carrier j k z A
    k ≠ 0 ∧ Function.Periodic (f t x) c.Ly ∧ zonal c f t x = 0 ∧
    fluct c f t x y = f t x y ∧ f t 0 y = 0 ∧ f t 1 y = 0 :=
  Proofs.variation_projection c j m hm z A t x y

/-- A real carrier vanishes on the open channel at all positive times
exactly when its complex amplitude vanishes. -/
theorem variation_nonzero (j : ℕ) (hj : 1 ≤ j) (k : ℝ) (hk : k ≠ 0)
    (z A : ℂ) :
    (∀ t > 0, ∀ x ∈ Ioo (0:ℝ) 1, ∀ y, Variation.carrier j k z A t x y = 0) ↔ A = 0 :=
  Proofs.variation_nonzero j hj k hk z A

/-- The paired direction satisfies the stress-free spatial tests and retains nontriviality. -/
theorem variation_admissible (c : Params) (j : ℕ) (hj : 1 ≤ j) (m : ℤ) (hm : m ≠ 0)
    (z a b : ℂ) :
    let k := SkewFlux.waveNumber c m
    let u := Variation.mode j k z a b
    SpatialTest c u ∧
    ((∃ t > 0, ∃ x ∈ Ioo (0:ℝ) 1, ∃ y, u.φ t x y ≠ 0 ∨ u.n t x y ≠ 0) ↔ a ≠ 0 ∨ b ≠ 0) :=
  Proofs.variation_admissible c j hj m hm z a b

/-- The projected coupling and the two linearized residuals on the same
mode. The vorticity residual carries a minus sign. -/
theorem variation_modal (c : Params) (j : ℕ) (m : ℤ) (hm : m ≠ 0)
    (z a b : ℂ) (t x y : ℝ) (ht : 0 < t) (hx : x ∈ Ioo (0:ℝ) 1) :
    let k := SkewFlux.waveNumber c m
    let s := spectrum j k
    let u := Variation.mode j k z a b
    fluct c (u.φ-u.n) t x y = Variation.carrier j k z (a-b) t x y ∧
    Variation.firstV c u t x y =
      Variation.carrier j k z (-(((s:ℂ)*(z+↑(c.μ*s))+c.α)*a-c.α*b)) t x y ∧
    Variation.firstN c u t x y =
      Variation.carrier j k z ((Complex.I*k*c.G-c.α)*a+(z+↑(c.D*s)+c.α)*b) t x y :=
  Proofs.variation_modal c j m hm z a b t x y ht hx

/-- The two equations of Appendix A.2 are necessary and sufficient for vanishing first variation. Here `μ = D`. -/
theorem variation_equations (c : Params) (he : c.μ = c.D) (j : ℕ) (hj : 1 ≤ j) (m : ℤ) (hm : m ≠ 0)
    (z a b : ℂ) :
    let k := SkewFlux.waveNumber c m
    let s := spectrum j k
    let L := z + (↑(c.D*s):ℂ)
    Variation.Linearized c (Variation.mode j k z a b) ↔
      ((s:ℂ)*L+c.α)*a-c.α*b = 0 ∧ (Complex.I*k*c.G-c.α)*a+(L+c.α)*b = 0 :=
  Proofs.variation_equations c he j hj m hm z a b

/-- The amplitude eigenvalue criterion is equivalent to a nontrivial real mode of the linearized equations on the channel. Here `μ = D`. -/
theorem variation_eigen (c : Params) (he : c.μ = c.D) (j : ℕ) (hj : 1 ≤ j) (m : ℤ) (hm : m ≠ 0)
    (z : ℂ) :
    let k := SkewFlux.waveNumber c m
    Neutral.Eigen c (spectrum j k) k z ↔
      ∃ a b : ℂ, let u := Variation.mode j k z a b
        SpatialTest c u ∧ Variation.Linearized c u ∧
        ∃ t > 0, ∃ x ∈ Ioo (0:ℝ) 1, ∃ y, u.φ t x y ≠ 0 ∨ u.n t x y ≠ 0 :=
  Proofs.variation_eigen c he j hj m hm z

/-- Strict modal decrease of the scalar functional off zero is equivalent
to the strict discriminant test. -/
theorem scalar_strict_iff (c : Params) (ε s k : ℝ) (hε : 0 < ε) (hs : 0 < s) :
    (∀ n φ : ℂ, (n ≠ 0 ∨ φ ≠ 0) → Variation.rate c ε s k n φ < 0) ↔
      ε^2*c.G^2*k^2+c.α^2*(1+ε)^2 < 4*ε*(c.D*s+c.α)*(c.μ*s^2+c.α) :=
  Proofs.scalar_strict_iff c ε s k hε hs

/-- The closed modal test includes the case of a zero determinant. -/
theorem scalar_nonpositive_iff (c : Params) (ε s k : ℝ) (hε : 0 < ε) (hs : 0 < s) :
    (∀ n φ : ℂ, Variation.rate c ε s k n φ ≤ 0) ↔
      ε^2*c.G^2*k^2+c.α^2*(1+ε)^2 ≤ 4*ε*(c.D*s+c.α)*(c.μ*s^2+c.α) :=
  Proofs.scalar_nonpositive_iff c ε s k hε hs

/-- A nonpositive modal derivative at the original drive gives the strict
test at every smaller positive drive, with the same weight. -/
theorem scalar_smaller (c : Params) (ε : ℝ) (hε : 0 < ε) (h : Variation.Nonpositive c ε)
    (g : ℝ) (hg : g ∈ Ioo 0 c.G) :
    (Growth.atDrop c g).G = g ∧ smallTest (Growth.atDrop c g) ε :=
  Proofs.scalar_smaller c ε hε h g hg

/-- The small-coupling obstruction holds even for the closed test with
varying scalar weights. It concerns only this family of modal tests. -/
theorem scalar_closed_obstruction (ξ : ℝ) (hξ : 0 < ξ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : Params, c.μ = c.D → c.Ly = 2*π →
      c.R ∈ Ioo (0:ℝ) δ → ∀ ε : ℝ, 0 < ε → Variation.Nonpositive c ε →
      c.G ≤ (Neutral.scalarLimit+ξ)*Neutral.linear c :=
  Proofs.scalar_closed_obstruction ξ hξ

/-- The two physical drives on the 32 ray use a common diffusivity.
B1 here is at the true drive, before any upward rational approximation. -/
theorem physical_drive_ratio (x y : Params)
    (hx : B2.At x (16/5)) (hy : B1.At y (√(512/5))) :
    x.D = y.D ∧ x.G = 32*√(x.α*x.D) ∧ y.G = 32*√(y.α*y.D) ∧
    y.G / x.G = √10 :=
  Proofs.physical_drive_ratio x y hx hy

/-- Parameter conversion for the four resolution tests on the 100 ray. Here `μ = D = 0.001` and the period is `2π`. -/
theorem resolution_drives (c : Params) (he : c.μ = c.D) (hd : c.D = 1/1000)
    (hL : c.Ly = 2*π) (hg : c.G = 100*√(c.α*c.D)) :
    (c.R = 100 → c.α = 1/10 ∧ c.G = 1) ∧
    (c.R = 1000 → c.α = 1 ∧ c.G = √10) ∧
    (c.R = 10000 → c.α = 10 ∧ c.G = 10 ∧ B3.At c B3.G) ∧
    (c.R = 100000 → c.α = 100 ∧ c.G = √1000 ∧ B1.At c (√1000) ∧
      c.G ∈ Ioo (31615/1000:ℝ) (31625/1000)) :=
  Proofs.resolution_drives c he hd hL hg

/-- The two constant slopes and the individual cosine costs in the search. -/
theorem search_tone_cost (P : Profile) (c : Params) (j : ℕ) (hj : 1 ≤ j) :
    (P.aE+P.aQ)*c.G^2-P.lam*c.G = c.G*P.den c ∧
    (∫ x in (0:ℝ)..1, Real.cos ((j:ℝ)*π*x)^2) = 1/2 :=
  Proofs.search_tone_cost P c j hj

/-- Radial velocity in the signed Fourier convention, including the zonal coefficient. -/
theorem velocity_coefficient (c : Params) (u : Fields) (hu : SpatialTest c u)
    (t : ℝ) (ht : 0 ≤ t) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    zonal c (-dy u.φ) t x = 0 ∧
    ∀ m : ℤ, SkewFlux.yCoeff c (-dy u.φ) t m x =
      -Complex.I * ↑(SkewFlux.waveNumber c m) * SkewFlux.yCoeff c u.φ t m x :=
  Proofs.velocity_coefficient c u hu t ht x hx

/-- Radial sine coefficients with arbitrary continuous complex profiles.
The two squared norms and the signed flux are preserved. -/
theorem radial_flux_coordinates (v w : ℝ → ℂ)
    (hv : ContinuousOn v (Icc 0 1)) (hw : ContinuousOn w (Icc 0 1)) (k : ℝ) :
    let a := Onset.sineCoeff v
    let b := Onset.sineCoeff w
    HasSum (fun i => ‖a i‖^2) (∫ x in (0:ℝ)..1, ‖v x‖^2) ∧
    HasSum (fun i => ‖b i‖^2) (∫ x in (0:ℝ)..1, ‖w x‖^2) ∧
    HasSum (fun i => (star (a i)*(-Complex.I*(k:ℂ)*b i)).re)
      (∫ x in (0:ℝ)..1, star (v x)*(-Complex.I*(k:ℂ)*w x)).re :=
  Proofs.radial_flux_coordinates v w hv hw k

/-- Appendix B.1. Sine coordinates of the physical mode of frequency m+1. -/
theorem fixed_mode_flux (c : Params) (u : Fields) (hu : SpatialTest c u)
    (t : ℝ) (ht : 0 ≤ t) (m : ℕ) :
    let l := (m:ℤ)+1
    let k := SkewFlux.waveNumber c l
    let v := SkewFlux.yCoeff c u.n t l
    let w := SkewFlux.yCoeff c u.φ t l
    let a := Onset.sineCoeff v
    let b := Onset.sineCoeff w
    HasSum (fun i => ‖a i‖^2) (∫ x in (0:ℝ)..1, ‖v x‖^2) ∧
    HasSum (fun i => ‖b i‖^2) (∫ x in (0:ℝ)..1, ‖w x‖^2) ∧
    HasSum (fun i => (star (a i)*(-Complex.I*(k:ℂ)*b i)).re)
      (SkewFlux.modalFlux c u t m) :=
  Proofs.fixed_mode_flux c u hu t ht m

/-- At each nonzero low vector, strict positivity of the augmented
form is equivalent to the strict Schur inequality. The minimizing
tail vector is explicit. -/
theorem strict_schur_minimum {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (L δ : ℝ) (hδ : 0 < δ) (w : Y) :
    let F := fun y : Y => L + 2*inner ℝ w y + δ*‖y‖^2
    F (-(δ⁻¹ • w)) = L - δ⁻¹*‖w‖^2 ∧
    ((∀ y, 0 < F y) ↔ 0 < L - δ⁻¹*‖w‖^2) :=
  Proofs.strict_schur_minimum L δ hδ w

/-- Appendix B.1. The sample is a smooth stress-free spatial test with a zonal density mode and a mode of frequency one. -/
theorem exchange_spatial (c : Params) (hL : c.Ly = 2*π) :
    let u := Exchange.sample
    SpatialTest c u ∧ fluct c u.n = Exchange.high ∧ u.n - fluct c u.n = Exchange.low ∧
    (∀ t x y, zonal c u.n t x = Exchange.low t x y) ∧
    (∀ t ≥ 0, ∀ x ∈ Icc (0:ℝ) 1, ∀ y, u.ζ t x y = -(π^2+1)*u.φ t x y) :=
  Proofs.exchange_spatial c hL

/-- The two raw density pairings have opposite signs. Their sum and the total nonlinear kinetic contribution vanish. -/
theorem exchange_pairings (c : Params) (hL : c.Ly = 2*π) :
    let u := Exchange.sample
    let J := jac u.φ u.n
    mean c (Exchange.low * J) 0 = -π/8 ∧ mean c (Exchange.high * J) 0 = π/8 ∧
    mean c (u.n * J) 0 = 0 ∧ mean c (u.φ * jac u.φ u.ζ) 0 = 0 :=
  Proofs.exchange_pairings c hL

/-- Energy derivatives along the nonlinear density direction at the sample.
The minus sign in front of the Jacobian increases the zonal energy and
decreases the non-zonal energy by the same amount. -/
theorem exchange_derivatives (c : Params) (hL : c.Ly = 2*π) :
    let n := Exchange.displaced
    n 0 = Exchange.sample.n ∧ 0 < π/8 ∧
    HasDerivAt (fun a => normSq c (n a - fluct c (n a)) 0 / 2) (π/8) 0 ∧
    HasDerivAt (fun a => normSq c (fluct c (n a)) 0 / 2) (-π/8) 0 ∧
    HasDerivAt (fun a => normSq c (n a) 0 / 2) 0 0 :=
  Proofs.exchange_derivatives c hL

/-- Appendix A.9. First radial block before choosing the small root. Every reduction ε between zero and the critical drive, excluding zero, gives the same
determinant and trace bounds. Here `μ = D` and `α > 0`. -/
theorem onset_general_reserve (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (K₀ : ℝ)
    (m : ℕ) (hm : 1 ≤ m) (hk : wave c m ≤ K₀)
    (ε : ℝ) (hε : ε ∈ Ioc 0 (Onset.critical c r)) :
    let k := wave c m
    let E := Onset.critical c r
    let s := spectrum 1 k
    let z := Onset.mixed c r s k (E-ε)
    let A := Onset.a c r s
    let B := Onset.b c r s
    let d := A*B-‖z‖^2
    let T := Onset.a c r (spectrum 1 K₀) + Onset.b c r (spectrum 1 K₀)
    k^2*(E^2-(E-ε)^2)/4 ≤ d ∧ k^2*E*ε/4 ≤ k^2*(E^2-(E-ε)^2)/4 ∧
    0 < A+B ∧ A+B ≤ T ∧ 0 < k^2*E*ε/(4*T) ∧ k^2*E*ε/(4*T) ≤ d/(A+B) ∧
    ∃ l, IsLeast (Onset.eigenvalues A B z) l ∧ d/(A+B) ≤ l :=
  Proofs.onset_general_reserve c he ha r hr K₀ m hm hk ε hε

end Transport.Paper
end
