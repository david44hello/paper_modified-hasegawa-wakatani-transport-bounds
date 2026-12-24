/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space

/-! # The definitions behind the compared statements

`RegistryChallenge.lean` repeats this text word for word. The other files in this folder contain
the definitions that only the supporting theorems and the proofs use. -/

@[expose] public section
noncomputable section

namespace Transport
open Filter Real

/-- The parameters: density drop `G`, viscosity `μ`, particle diffusivity `D`, resistive coupling `α ≥ 0` and poloidal period `Ly`. The channel has width one,
which is one ion-sound gyroradius. -/
structure Params where
  G : ℝ
  μ : ℝ
  D : ℝ
  α : ℝ
  Ly : ℝ
  drop_pos : 0 < G
  visc_pos : 0 < μ
  diff_pos : 0 < D
  coupling_nonneg : 0 ≤ α
  period_pos : 0 < Ly
/-- `R = α/μ`. For `μ = D = ν` this is `α/ν`. -/
def Params.R (c : Params) := c.α / c.μ
/-- `κ₀ = √(π² + (2π/Ly)²)`. -/
def Params.κ (c : Params) := √(π^2 + (2*π/c.Ly)^2)
/-- The diffusivity mismatch `d = |μ - D|/(κ₀ μ)`. -/
def Params.d (c : Params) := |c.μ - c.D| / (c.κ * c.μ)
/-- The normalized transport (Nusselt number) `1 + F(T)/(D G)` for an average flux `F(T)`. -/
def Params.nu (c : Params) (flux : ℝ → ℝ) (T : ℝ) := 1 + flux T / (c.D * c.G)
/-- `limsup f(T) ≤ bound` as `T → ∞`. The two other clauses say that `f` is bounded for large `T`, so the real upper limit has its usual meaning. -/
def Upper (f : ℝ → ℝ) (bound : ℝ) : Prop :=
  IsBoundedUnder (· ≤ ·) atTop f ∧ IsBoundedUnder (· ≥ ·) atTop f ∧
  limsup f atTop ≤ bound
/-- `C_D = (2/3)(30π)^(-1/4)`, Theorem 5. -/
def wallConstant : ℝ := (2/3) * (30*π) ^ (-(1:ℝ)/4)
/-- `A = (2/3)(2/5)^(1/4)`, Theorem 7. -/
def layerConstant : ℝ := (2/3) * (2/5 : ℝ) ^ ((1:ℝ)/4)
/-- `C_≠ = (32/(1215π))^(1/3)`, Theorem 7. -/
def mismatchConstant : ℝ := (32/(1215*π)) ^ ((1:ℝ)/3)
/-- `C_cpl = ((2/3) 2^(1/8) (15π)^(-1/4))^(16/15)`, Theorem 5. -/
def coupledConstant : ℝ :=
  ((2/3 : ℝ) * (2:ℝ) ^ ((1:ℝ)/8) * (15*π) ^ (-(1:ℝ)/4)) ^ ((16:ℝ)/15)
/-- Theorem 5, the bound `max(1, C_D R^(1/8) (G/D)^(1/2))` on normalized transport. -/
def Params.equalBound (c : Params) : ℝ :=
  max 1 (wallConstant * c.R ^ ((1:ℝ)/8) * √(c.G/c.D))
/-- Theorem 5, the flux bound `C_cpl D^(2/5) α^(1/15) G^(23/15)`. -/
def Params.coupledBound (c : Params) : ℝ :=
  coupledConstant * c.D ^ ((2:ℝ)/5) * c.α ^ ((1:ℝ)/15) * c.G ^ ((23:ℝ)/15)
/-- Theorem 6(1), the bound `max(1, G/(2π²√(Dμ)))`. -/
def Params.linearBound (c : Params) : ℝ :=
  max 1 (c.G / (2 * π^2 * √(c.D*c.μ)))
/-- Theorem 4, the bound `max(1, 3/(4π^(4/3)) (G/D)^(2/3))`. -/
def Params.wirtingerBound (c : Params) : ℝ :=
  max 1 (3 / (4 * π ^ ((4:ℝ)/3)) * (c.G/c.D) ^ ((2:ℝ)/3))
/-- Theorem 7, `a = C_D D^(1/2) R^(1/8) G^(3/2)`. -/
def Params.a (c : Params) : ℝ :=
  wallConstant * √c.D * c.R ^ ((1:ℝ)/8) * c.G ^ ((3:ℝ)/2)
/-- Theorem 7, `b = A (3π)^(-1/4) D^(1/4) R^(1/8) d^(1/2) G^(5/4)`. -/
def Params.b (c : Params) : ℝ :=
  layerConstant * (3*π) ^ (-(1:ℝ)/4) * c.D ^ ((1:ℝ)/4) *
  c.R ^ ((1:ℝ)/8) * √c.d * c.G ^ ((5:ℝ)/4)
/-- Theorem 7, the flux bound `a + min(b^(4/3), b²/(2√a))`. -/
def Params.fluxBound (c : Params) : ℝ :=
  c.a + min (c.b ^ ((4:ℝ)/3)) (c.b^2 / (2 * √c.a))
/-- Theorem 7, the bound on normalized transport: one, a square-root term and the smaller of two mismatch corrections. -/
def Params.generalBound (c : Params) : ℝ :=
  1 + wallConstant * c.R ^ ((1:ℝ)/8) * √(c.G/c.D) +
  min (mismatchConstant * c.R ^ ((1:ℝ)/6) * c.d ^ ((2:ℝ)/3) * (c.G/c.D) ^ ((2:ℝ)/3))
    (layerConstant^2 / (2 * √(3*π*wallConstant)) * c.R ^ ((3:ℝ)/16) * c.d *
      (c.G/c.D) ^ ((3:ℝ)/4))
/-- `C_K = 1/(2√(1+π²))`, Theorem 6(2). -/
def skewConstant := 1 / (2 * √(1 + π^2))
/-- The smallness parameter `C_K |μ-D| G/(2κ₀μ√(αD))` of Theorem 6(2). -/
def Params.η (c : Params) := skewConstant * c.d * c.G / (2 * √(c.α*c.D))
/-- Theorem 6(2), the bound `1 + C_K²G²/(4αD(1-η)²)`. -/
def Params.perturbBound (c : Params) :=
  1 + skewConstant^2 * c.G^2 / (4 * c.α * c.D * (1 - c.η)^2)

end Transport

namespace Transport
open Filter Set MeasureTheory
open scoped ContDiff Topology

/-- A real field `f t x y` with time `t`, radius `x` and poloidal position `y`. -/
abbrev Field := ℝ → ℝ → ℝ → ℝ
/-- Smooth for `t ≥ 0`, `0 ≤ x ≤ 1` and all `y`, up to the boundary. -/
def smooth (f : Field) : Prop :=
  ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
    (Ici 0 ×ˢ Icc 0 1 ×ˢ univ)
/-- The radial derivative, one-sided at the walls. -/
def dx (f : Field) : Field := fun t x y => derivWithin (fun r => f t r y) (Icc 0 1) x
/-- The poloidal derivative. -/
def dy (f : Field) : Field := fun t x y => deriv (f t x) y
/-- The time derivative, one-sided at `t = 0`. -/
def dt (f : Field) : Field := fun t x y => derivWithin (fun u => f u x y) (Ici 0) t
/-- The Laplacian in `x` and `y`. -/
def lap (f : Field) : Field := fun t x y => dx (dx f) t x y + dy (dy f) t x y
/-- The Jacobian `J(f,g) = f_x g_y - f_y g_x`. -/
def jac (f g : Field) : Field := fun t x y =>
  dx f t x y * dy g t x y - dy f t x y * dx g t x y
/-- The zonal part of `f`: its mean over one poloidal period. -/
def zonal (c : Params) (f : Field) (t x : ℝ) := (∫ y in (0:ℝ)..c.Ly, f t x y) / c.Ly
/-- The fluctuation: `f` minus its zonal part. -/
def fluct (c : Params) (f : Field) : Field := fun t x y => f t x y - zonal c f t x
/-- The mean `⟨f⟩` over the channel. -/
def mean (c : Params) (f : Field) (t : ℝ) := ∫ x in (0:ℝ)..1, zonal c f t x
/-- `‖f‖² = ⟨f²⟩`. -/
def normSq (c : Params) (f : Field) := mean c (f*f)
/-- `‖∇f‖²`. -/
def gradSq (c : Params) (f : Field) := normSq c (dx f) + normSq c (dy f)
/-- The two unknown fields: the potential `φ` and the density perturbation `n`. -/
structure Fields where
  φ : Field
  n : Field
/-- Stress-free walls (`φ = Δφ = 0`) or no-slip walls (`φ = φ_x = 0`). -/
inductive Wall where
  | stressFree
  | noSlip
/-- The vorticity `ζ = Δφ`. -/
def Fields.ζ (u : Fields) := lap u.φ
/-- A smooth global solution of the modified Hasegawa–Wakatani equations in the channel. Both fields are smooth for all `t ≥ 0`, periodic in `y` and zero on
both walls, with the further wall condition of `wall`. The two evolution equations hold for `t > 0` inside the channel. -/
structure Solution (c : Params) (u : Fields) (wall : Wall) : Prop where
  potential_smooth : smooth u.φ
  density_smooth : smooth u.n
  periodic : ∀ t ≥ 0, ∀ x ∈ Icc (0:ℝ) 1,
    Function.Periodic (u.φ t x) c.Ly ∧ Function.Periodic (u.n t x) c.Ly
  boundary : ∀ t ≥ 0, ∀ x ∈ ({0, 1} : Set ℝ), ∀ y,
    u.φ t x y = 0 ∧ u.n t x y = 0 ∧
    match wall with
    | .stressFree => u.ζ t x y = 0
    | .noSlip => dx u.φ t x y = 0
  vorticity : ∀ t > 0, ∀ x ∈ Ioo (0:ℝ) 1, ∀ y,
    dt u.ζ t x y + jac u.φ u.ζ t x y =
      c.α * fluct c (u.φ - u.n) t x y + c.μ * lap u.ζ t x y
  density : ∀ t > 0, ∀ x ∈ Ioo (0:ℝ) 1, ∀ y,
    dt u.n t x y + jac u.φ u.n t x y =
      c.α * fluct c (u.φ - u.n) t x y + c.D * lap u.n t x y - c.G * dy u.φ t x y
/-- The convective flux `Γ(t) = -⟨n φ_y⟩`. -/
def flux (c : Params) (u : Fields) := mean c (-(u.n * dy u.φ))
/-- The mean of `f` over the time window from `0` to `T`. -/
def avg (f : ℝ → ℝ) (T : ℝ) := (∫ t in (0:ℝ)..T, f t) / T
/-- The perturbation energy `E = (‖n‖² + ‖∇φ‖²)/2`. -/
def energy (c : Params) (u : Fields) (t : ℝ) :=
  (normSq c u.n t + gradSq c u.φ t) / 2
/-- Decay to conduction: `E(t) ≤ M e^(-γt)` for all `t ≥ 0` with some `γ > 0`, and the normalized transport tends to one. -/
def Decay (c : Params) (u : Fields) : Prop :=
  (∃ M γ : ℝ, 0 ≤ M ∧ 0 < γ ∧ ∀ t ≥ 0, energy c u t ≤ M * Real.exp (-γ*t)) ∧
    Tendsto (c.nu (avg (flux c u))) atTop (𝓝 1)

end Transport

namespace Transport
open Real

/-- `s = j²π² + k²`, the eigenvalue of `-Δ` on `sin(jπx) e^(iky)`. -/
def spectrum (j : ℕ) (k : ℝ) := (j * π)^2 + k^2
/-- The term `k²(nπ)²/((nπ)²+k²)^(5/2)` with `n = i+1`. -/
def strainTerm (k : ℝ) (i : ℕ) : ℝ :=
  k^2 * ((↑(i+1) : ℝ) * π)^2 / (spectrum (i+1) k ^ 2 * √(spectrum (i+1) k))
/-- The wall-strain sum `Σ_str(k)` of Theorem 5, over all `n ≥ 1`. -/
def strainSum (k : ℝ) := ∑' i : ℕ, strainTerm k i
/-- The poloidal wavenumber `k = 2πm/Ly`. -/
def wave (c : Params) (m : ℕ) := 2 * π * m / c.Ly
/-- `P s k` for every mode, that is, for all radial indices `j ≥ 1` and poloidal indices `m ≥ 1`. -/
def allModes (c : Params) (P : ℝ → ℝ → Prop) : Prop :=
  ∀ j m : ℕ, 1 ≤ j → 1 ≤ m → P (spectrum j (wave c m)) (wave c m)
/-- Theorem 1(1), the threshold `G_NL(j,k;r)` of one mode, for `α > 0` and `0 < r < 1`. It contains the factor `√(αν)`, with `ν = D`. -/
def modeNL (c : Params) (r s k : ℝ) : ℝ :=
  √(c.α * c.D) * (1+s)^((3:ℝ)/2) / k *
  √(1 - ((1 + (2*r-1)*s)/(1+s))^2) * √(1 + s^2 / ((1+s)*c.R))
/-- The neutral drive of one mode in the linearized equations, for `α > 0` and `μ = D = ν`. -/
def modeLinear (c : Params) (s k : ℝ) : ℝ :=
  √(c.α*c.D) * (1+s+2*s^2/c.R) * √(1+s+s^2/c.R) / k
/-- The infimum of `f s k` over all modes `j ≥ 1`, `m ≥ 1`, for a function `f` that is bounded below on the modes. The functions used below are nonnegative there. -/
def threshold (c : Params) (f : ℝ → ℝ → ℝ) : ℝ :=
  ⨅ j : ℕ, ⨅ m : ℕ, f (spectrum (j+1) (wave c (m+1))) (wave c (m+1))
/-- Theorem 1(2), the criterion with the weight `ε`, for every mode. -/
def smallTest (c : Params) (ε : ℝ) : Prop :=
  allModes c (fun s k => ε^2*c.G^2*k^2 + c.α^2*(1+ε)^2 <
    4*ε*(c.D*s+c.α)*(c.μ*s^2+c.α))
/-- The determinant of the dissipation form of the functional `V_r` in `(n, φ)` on one mode. -/
def dissDet (ν α r s : ℝ) : ℝ :=
  (ν*s + (1-r)*α) * ((1-r+r*s)*ν*s^2 + (1-r)*α) - (r*ν*s^2 - (1-r)*α)^2

end Transport

namespace Transport

/-- The rational data of one benchmark. The compared statements read only `ν`, `α`, `ceiling` and, for `B2`, `exactValue`. The other entries are the certificate
that the proof uses. -/
structure Fixture where
  G : ℚ
  α : ℚ
  ν : ℚ
  aE : ℚ
  aQ : ℚ
  cφ : ℚ
  cζ : ℚ
  lam : ℚ
  γ : ℚ
  a : List (ℕ × ℚ)
  b : List (ℕ × ℚ)
  p : List (ℕ × ℚ)
  floor : ℚ
  exactValue : ℚ
  ceiling : ℚ
/-- Benchmark B1. The theorem is at the drive `√(512/5)`. The drive `253/25` here belongs to the certificate. -/
def B1 : Fixture where
  G := 253/25; α := 100; ν := 1/1000; aE := 170626699/25000000; aQ := 252146583/50000000; cφ := 1; cζ := 163487/50000000
  lam := 137480195193/1250000000; γ := 703703/25000000000000
  a := [(2, -12138853727/3412533980), (4, -11627259897/17062669900), (6, -2225847701/17062669900), (8, -411888301/17062669900)]
  b := [(2, 290838427/1260732915), (4, 59722927/280162870), (6, 1099616683/6303664575), (8, 223745863/2101221525)]
  p := [(2, -14/703)]; floor := 689/703; exactValue := 6200208761364901412996841701/4302293912141951700000000000
  ceiling := 1441141/1000000
/-- Benchmark B2, at the drive `3.2`. -/
def B2 : Fixture where
  G := 16/5; α := 10; ν := 1/1000; aE := 331887097/50000000; aQ := 13293197/2500000; cφ := 1; cζ := 0; lam := 547751037/15625000
  γ := 101101/25000000000000
  a := [(2, -1577795544/1659435485), (4, -255070976/1659435485), (6, -8259272/331887097), (8, -6540912/1659435485)]
  b := [(2, 101509414/332329925), (4, 86247024/332329925), (6, 12582582/66465985), (8, 6799584/66465985)]; p := [(2, -91/101)]
  floor := 10/101; exactValue := 298813656625050346524228917/220592028108955450000000000; ceiling := 1354599/1000000
/-- Benchmark B3, at the drive `10`. -/
def B3 : Fixture where
  G := 10; α := 10; ν := 1/1000; aE := 27530503/25000000; aQ := 6737217/100000000; cφ := 1; cζ := 2620319/100000000
  lam := 16859229/10000000; γ := 279664474089/5000000000000
  a := [(2, -370045535/27530503), (4, -272313885/27530503), (6, -186554855/27530503), (8, -207067825/55061006)]
  b := [(2, -1279030/2245739), (4, -770480/2245739), (6, -351470/2245739), (8, -289600/6737217)]
  p := [(2, -65087992/1396925445), (4, -89285786/279385089), (6, -29678785/93128363), (8, -24691519/93128363)]
  floor := 69853963/1396925445; exactValue := 318864324614260056253009/18926425798995000000000; ceiling := 16847573/1000000
/-- Benchmark B4, at the drive `2`. -/
def B4 : Fixture where
  G := 2; α := 1; ν := 1/1000; aE := 46799603/25000000; aQ := 129233183/100000000; cφ := 1; cζ := 121277/1000000
  lam := 43286319/10000000; γ := 29381799691/6250000000000
  a := [(2, -237681209/93599206), (4, -82056272/46799603), (6, -105441289/93599206), (8, -24980047/46799603)]
  b := [(2, 155705406/129233183), (4, 144563280/129233183), (6, 114669712/129233183), (8, 69902334/129233183)]
  p := [(2, -43950419513/58763599382)]; floor := 14813179869/58763599382
  exactValue := 1626396081919754964123969443/302403082941317450000000000; ceiling := 5378240/1000000
/-- Benchmark B5, at the drive `2`. -/
def B5 : Fixture where
  G := 2; α := 1/10; ν := 1/1000; aE := 0; aQ := 1; cφ := 0; cζ := 1/2; lam := 0; γ := 6426/1000000; a := []
  b := [(2, 3870138/1000000), (4, 3500607/1000000), (6, 2947446/1000000), (8, 2291267/1000000), (10, 1621272/1000000), (12, 1018408/1000000), (14, 541439/1000000), (16, 218831/1000000)]
  p := []; floor := 1; exactValue := 16507070211357/2000000000000; ceiling := 8253536/1000000
/-- The parameters `μ = D = f.ν`, `α = f.α`, period `2π` and drive `g`. -/
def Fixture.At (f : Fixture) (c : Params) (g : ℝ) : Prop :=
  c.μ = f.ν ∧ c.D = f.ν ∧ c.α = f.α ∧ c.Ly = 2*Real.pi ∧ c.G = g

end Transport

namespace Transport
open Real Set

/-- The nonconstant terms `c cos(jπx)` of a cosine series, as pairs `(j, c)` with `j ≥ 1`. The type itself does not exclude `j = 0`. -/
abbrev Harmonics := List (ℕ × ℝ)
/-- Multipliers of the combined balance, and the cosine terms of the two slopes `τ'` (`a`) and `σ'` (`b`) and of the weight (`p`). The constant terms
`-G`, `G` and `1` are added separately, and the lists are meant for frequencies `j ≥ 1`. -/
structure Profile where
  aE : ℝ
  aQ : ℝ
  cφ : ℝ
  cζ : ℝ
  lam : ℝ
  γ : ℝ
  a : Harmonics
  b : Harmonics
  p : Harmonics
/-- The entry `(i+1, j+1)` of multiplication by the cosine series `a`, with frequencies at least 1, in the sine basis. -/
def cosEntry (a : Harmonics) (i j : ℕ) : ℝ :=
  (a.map (fun e => e.2/2 *
    ((if (i-j)+(j-i) = e.1 then (1:ℝ) else 0) -
     (if i+j+2 = e.1 then (1:ℝ) else 0)))).sum
/-- This matrix applied to the first `N` coefficients `v`. -/
def cosAction (a : Harmonics) (N : ℕ) (v : ℕ → ℂ) (i : ℕ) :=
  ∑ j ∈ Finset.range N, (cosEntry a i j : ℂ) * v j
/-- The real part of `z` times the conjugate of `w`. -/
def realPair (z w : ℂ) : ℝ := z.re*w.re + z.im*w.im
/-- The quadratic form `Q_k` of the combined balance for one poloidal wavenumber `k`, on the first `N` sine coefficients `n` of the density and `q` of the
potential vorticity. -/
def Profile.block (P : Profile) (c : Params) (k : ℝ) (N : ℕ) (n q : ℕ → ℂ) : ℝ :=
  ∑ i ∈ Finset.range N,
    let s := spectrum (i+1) k
    let z := n i + q i
    let φ := -z / (s:ℂ)
    let U := (↑(-P.aE*c.G+P.lam/2):ℂ)*n i + (P.aE:ℂ)*cosAction P.a N n i
    let V := (↑(P.aQ*c.G):ℂ)*q i + (P.aQ:ℂ)*cosAction P.b N q i
    P.aE*c.D*s*‖n i‖^2 + P.aE*P.cφ*c.D*‖z‖^2 + P.aQ*c.D*s*‖q i‖^2 +
    P.aE*c.α*realPair (n i-(P.cφ:ℂ)*φ) (n i-φ) +
    P.cζ*(c.D*s*‖z‖^2 + c.α*s*‖φ‖^2 + c.α*realPair (n i) z) +
    P.γ*realPair (q i) (q i + cosAction P.p N q i) +
    2*realPair (U+V) (-Complex.I*(k:ℂ)*φ)
/-- `Q_k ≥ 0` for every `k = 2πm/Ly`, `m ≥ 1`, and every finite sine sum. -/
def Profile.BlocksPositive (P : Profile) (c : Params) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ (N : ℕ) (n q : ℕ → ℂ), 0 ≤ P.block c (wave c m) N n q

end Transport

namespace Transport.Neutral
open Real Set

/-- `z` is an eigenvalue of the linearized equations on the mode `(s,k)` with stress-free walls: some amplitude `(φ,n) ≠ 0` grows like `e^(zt)`. Viscosity and
diffusivity are both `D` here. -/
def Eigen (c : Params) (s k : ℝ) (z : ℂ) : Prop :=
  let L := z + (↑(c.D*s):ℂ)
  ∃ φ n : ℂ, (φ ≠ 0 ∨ n ≠ 0) ∧
    ((s:ℂ)*L+c.α)*φ - c.α*n = 0 ∧
    (Complex.I*(k:ℂ)*c.G-c.α)*φ + (L+c.α)*n = 0
/-- The linear threshold `G_L`, for `α > 0` and `μ = D`. -/
def linear (c : Params) := threshold c (modeLinear c)
/-- The threshold `G_NL(R;r)` of Theorem 1(1). -/
def energy (c : Params) (r : ℝ) := threshold c (modeNL c r)
/-- The same parameters with the coupling `α = Rμ`, for `R ≥ 0`. -/
def atRatio (c : Params) (R : ℝ) : Params :=
  {c with α := max R 0*c.μ, coupling_nonneg := mul_nonneg (le_max_right _ _) c.visc_pos.le}
/-- `(1+s)^(3/2)/k`, the limit of the neutral drive over `√(αν)` as `R → ∞`. -/
def lead (s k : ℝ) := (1+s)*√(1+s)/k
/-- The same limit for the threshold `G_NL(j,k;r)`. -/
def coupled (r s k : ℝ) := lead s k * √(1-((1+(2*r-1)*s)/(1+s))^2)
/-- The weight `r = (s-1)/(2s)`. -/
def matching (s : ℝ) := (s-1)/(2*s)
/-- The value of `F` at the mode `(j,m)` is `threshold c F`. If `F` is bounded below on the modes, the mode attains the infimum. -/
def Minimum (c : Params) (F : ℝ → ℝ → ℝ) (j m : ℕ) : Prop :=
  1 ≤ j ∧ 1 ≤ m ∧ F (spectrum j (wave c m)) (wave c m) = threshold c F
/-- It is the only mode that attains it. -/
def UniqueMin (c : Params) (F : ℝ → ℝ → ℝ) (j m : ℕ) : Prop :=
  Minimum c F j m ∧ ∀ i l : ℕ, Minimum c F i l → i = j ∧ l = m
/-- A constant for `scalarLimit`. -/
def scalarRatio := ((π^2+4)/(π^2+1))^3
/-- A constant for `scalarLimit`. -/
def crossing := (16-4*scalarRatio)/3
/-- The factor in Theorem 1(2) for `α → 0`, about `0.9595`. -/
def scalarLimit := √(4*crossing-crossing^2)/2

end Transport.Neutral

namespace Transport.Weight
open Real Set MeasureTheory

/-- An admissible weight on `[0,1]`: integrable, essentially bounded, positive almost everywhere, with integral one. -/
def Admissible (p : ℝ → ℝ) : Prop :=
  IntegrableOn p (Icc (0:ℝ) 1) ∧
  (∃ B : ℝ, ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), p x ∈ Ioc 0 B) ∧
  (∫ x in (0:ℝ)..1, p x) = 1
/-- The finite sine sum of `v i √2 sin((i+1)πx)` over `i < N`. -/
def polynomial (N : ℕ) (v : ℕ → ℂ) (x : ℝ) :=
  ∑ i ∈ Finset.range N, (↑(√2*Real.sin ((↑(i+1):ℝ)*π*x)):ℂ) * v i
/-- The test `γ M_p - diag(D_j) ≥ 0` on all finite sine sums, for an integrable `p`. The coefficient `v i` belongs to `j = i+1`. -/
def Dominates (p : ℝ → ℝ) (γ : ℝ) (D : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, ∀ v : ℕ → ℂ,
    ∑ i ∈ Finset.range N, D (i+1)*‖v i‖^2 ≤
      γ * ∫ x in (0:ℝ)..1, p x*‖polynomial N v x‖^2
/-- `νs² + α(1+s)` with `ν = D`, written `M_(j,k)` and `m(t)` in Theorem 3. -/
def M (c : Params) (s : ℝ) := c.D*s^2 + c.α*(1+s)
/-- `H = α + νs²/(1+s)` with `ν = D`, Theorem 2. -/
def H (c : Params) (s : ℝ) := c.α + c.D*s^2/(1+s)
/-- `d_j(k) = k²/((1+s)²H)`, Theorem 2. -/
def d (c : Params) (j : ℕ) (k : ℝ) :=
  let s := spectrum j k
  k^2/((1+s)^2*H c s)
/-- The constant `B(α,ν)` of Theorem 2, as the maximum of `d_1(k)` over `k = 1, 2, 3, 4`. -/
def B (c : Params) := max (max (d c 1 1) (d c 1 2)) (max (d c 1 3) (d c 1 4))
/-- The envelope `D_1 = 1`, `D_j = 51/(5(1+9j²))` for `j ≥ 2`, Theorem 2. -/
def envelope (j : ℕ) : ℝ := if j = 1 then 1 else 51/(5*(1+9*(j:ℝ)^2))
/-- The weight `1 - Σ_(r=1)^n 2/(4r²-1) cos(2rπx)`. -/
def cosine (n : ℕ) (x : ℝ) :=
  1 - ∑ i ∈ Finset.range n, 2/(4*((i:ℝ)+1)^2-1) * Real.cos (2*((i:ℝ)+1)*π*x)
/-- `t_* = 2c₀/(c₁ + √(c₁² + 12νc₀))`, Theorem 3. -/
def maximumAt (c : Params) :=
  let a := c.D*π^4+c.α*(1+π^2)
  let b := 2*c.D*π^2+c.α
  2*a/(b+√(b^2+12*c.D*a))
/-- `√t/m(t)`, Theorem 3. -/
def factor (c : Params) (t : ℝ) := √t/M c (π^2+t)
/-- `e_j(k) = (β²α² + k²)/(4βM_(j,k))`, Theorem 3, with the multiplier `c_φ = β`. -/
def price (c : Params) (β k : ℝ) (j : ℕ) :=
  (β^2*c.α^2 + k^2)/(4*β*M c (spectrum j k))
/-- `e_j(k)` with the viscous term `νs²` dropped, Theorem 3(1). -/
def thinPrice (c : Params) (β k : ℝ) (j : ℕ) :=
  (β^2*c.α^2 + k^2)/(4*β*c.α*(1+spectrum j k))
/-- `e_1^* = 3√3 α/(32π³ν)`, Theorem 3(2). -/
def kineticCost (c : Params) := 3*√3*c.α/(32*π^3*c.D)

end Transport.Weight

namespace Transport.Onset
open Real Filter Set MeasureTheory
open scoped Topology

/-- The energy threshold `G_E(r) = G_NL(R;r)`. The drive `c.G` does not enter. -/
def critical (c : Params) (r : ℝ) := threshold c (modeNL c r)
/-- The threshold of the single mode `(j,m)`. -/
def modeDrive (c : Params) (r : ℝ) (j m : ℕ) :=
  modeNL c r (spectrum j (wave c m)) (wave c m)
/-- Constants `0 < δ ≤ 1` and `K₀ > 0` of a spectral gap above `G_E(r)`: the squared mode thresholds are at least `(1+δ)G_E²` for `j ≥ 2`, and at least `2G_E²`
for `j = 1`, `k > K₀`. Ties among the other modes with `j = 1` are allowed. -/
def Gap (c : Params) (r δ K₀ : ℝ) : Prop :=
  δ ∈ Ioc (0:ℝ) 1 ∧ 0 < K₀ ∧
  (∀ j : ℕ, 2 ≤ j → ∀ m : ℕ, 1 ≤ m →
    (1+δ)*critical c r ^ 2 ≤ modeDrive c r j m ^ 2) ∧
  (∀ m : ℕ, 1 ≤ m → K₀ < wave c m → 2*critical c r ^ 2 ≤ modeDrive c r 1 m ^ 2)
/-- The coefficient of `|n|²` in the dissipation form of `V_r`. -/
def a (c : Params) (r s : ℝ) := c.D*s + (1-r)*c.α
/-- The coefficient of `|φ|²` in the same form. -/
def b (c : Params) (r s : ℝ) := (1-r+r*s)*c.D*s^2 + (1-r)*c.α
/-- The determinant of the form over the product of these two coefficients. -/
def chi (c : Params) (r s : ℝ) := dissDet c.D c.α r s / (a c r s * b c r s)
/-- The infimum of `chi` over `s ≥ π²`, for `0 < r < 1`. There `chi` is nonnegative. -/
def sigma (c : Params) (r : ℝ) := sInf (chi c r '' Ici (π^2))
/-- The constant `κ = 1 - √(1 - σδ/4)`. -/
def kappa (c : Params) (r δ : ℝ) := 1 - √(1-sigma c r*δ/4)
/-- The largest amplitude `η` that the proof allows. -/
def etaMax (c : Params) (r δ : ℝ) :=
  kappa c r δ / 4 * min (2*π^3*c.D*√r) (π^3*c.D/4)
/-- A constant from the coupling to the radial mode `j = 3`. -/
def thirdCost (c : Params) (r : ℝ) :=
  max (1/b c r (spectrum 3 0))
    (1/(2*a c r (spectrum 3 0)) + 64*π^4*r^2/b c r (spectrum 3 0))
/-- The constant `K_8` of Theorem 8. -/
def K8 (c : Params) (r δ K₀ : ℝ) :=
  4*(a c r (spectrum 1 K₀) + b c r (spectrum 1 K₀)) * thirdCost c r /
    (kappa c r δ * critical c r)
/-- The length `Δ_0` of the interval of drives in Theorem 8. -/
def radius (c : Params) (r δ K₀ : ℝ) :=
  min (δ*critical c r/10) (min (1/(8*K8 c r δ K₀)) (etaMax c r δ/4))
/-- The amplitude `η = (1 - √(1-8Kh))/(2K)`. -/
def root (K h : ℝ) := (1-√(1-8*K*h))/(2*K)
/-- The profile of Theorem 8 at `G = G_E(r) + h`: `τ' = -G - η cos(2πx)`, `σ' = G + η cos(2πx)`, multipliers `(1-r)/h` and `r/h`, `c_φ = 1` and `λ = G/h - 1`.
-/
def profile (c : Params) (r h η : ℝ) : Profile where
  aE := (1-r)/h
  aQ := r/h
  cφ := 1
  cζ := 0
  lam := c.G/h-1
  γ := 0
  a := [(2,-η)]
  b := [(2,η)]
  p := []
/-- The part of `h Q_k` in the single radial mode `i+1`. Here `n` and `φ` are the sine coefficients of density and potential. -/
def diagonal (c : Params) (r h η k : ℝ) (n φ : ℕ → ℂ) (i : ℕ) : ℝ :=
  let s := spectrum (i+1) k
  let g := c.G+h-(if i=0 then η else 0)
  a c r s*‖n i‖^2 + b c r s*‖φ i‖^2 +
    2*(r*c.D*s^2-(1-r)*c.α)*realPair (n i) (φ i) +
    k*g*realPair (n i) (Complex.I*φ i)
/-- The part of `h Q_k` that couples the radial modes `i+1` and `i+3`. -/
def edge (r η k : ℝ) (n φ : ℕ → ℂ) (i : ℕ) : ℝ :=
  k*η*(realPair (n i) (Complex.I*φ (i+2)) + realPair (n (i+2)) (Complex.I*φ i) +
    r*(spectrum (i+1) k-spectrum (i+3) k)*realPair (φ i) (Complex.I*φ (i+2)))
/-- `Q_k` on infinite sine series for the profile of Theorem 8, as the sum of two series. Under the hypotheses of `onset_sobolev` both converge absolutely, by
`onset_sine_domain` and `onset_domain` in the library. -/
def value (c : Params) (r h η k : ℝ) (n φ : ℕ → ℂ) :=
  ((∑' i, diagonal c r h η k n φ i) + ∑' i, edge r η k n φ i)/h
/-- `g` is the weak derivative of the continuous function `f` on `[0,1]`, with `g` in `L²`, by integration by parts against every `C¹` function. -/
def WeakStep (f g : ℝ → ℂ) : Prop :=
  ContinuousOn f (Icc 0 1) ∧ IntegrableOn g (Icc 0 1) ∧
  IntegrableOn (fun x => ‖g x‖^2) (Icc 0 1) ∧
  ∀ ψ ψ' : ℝ → ℂ, ContinuousOn ψ (Icc 0 1) → ContinuousOn ψ' (Icc 0 1) →
    (∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt ψ (ψ' x) x) →
    (∫ x in (0:ℝ)..1, f x * ψ' x) =
      f 1 * ψ 1 - f 0 * ψ 0 - ∫ x in (0:ℝ)..1, g x * ψ x
/-- The form domain of Theorem 8: `θ ∈ H¹₀(0,1)` and `Φ ∈ H³(0,1) ∩ H¹₀(0,1)` with `Φ'' = 0` at both ends. -/
def StressFree (θ Φ : ℝ → ℂ) : Prop :=
  θ 0 = 0 ∧ θ 1 = 0 ∧ Φ 0 = 0 ∧ Φ 1 = 0 ∧
  ∃ θ₁ Φ₁ Φ₂ Φ₃ : ℝ → ℂ, WeakStep θ θ₁ ∧ WeakStep Φ Φ₁ ∧
    WeakStep Φ₁ Φ₂ ∧ WeakStep Φ₂ Φ₃ ∧ Φ₂ 0 = 0 ∧ Φ₂ 1 = 0
/-- The coefficient of `f` at `√2 sin((i+1)πx)`, for an integrable `f`. -/
def sineCoeff (f : ℝ → ℂ) (i : ℕ) :=
  ∫ x in (0:ℝ)..1, f x * (↑(√2*Real.sin ((↑(i+1):ℝ)*π*x)):ℂ)

end Transport.Onset

namespace Transport.SkewFlux
open Real Set MeasureTheory

/-- Lebesgue measure on the cell `(0,1] × (0,Ly]`. -/
def measure (c : Params) : Measure (ℝ × ℝ) :=
  volume.restrict (Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) c.Ly)
/-- Complex `L²` of the cell. -/
abbrev Space (c : Params) := Lp ℂ 2 (measure c)
/-- Bounded operators on this space. -/
abbrev Operator (c : Params) := Space c →L[ℂ] Space c
/-- A mode: poloidal index `m ∈ ℤ` and `i`, for the radial index `j = i+1`. -/
abbrev Index := ℤ × ℕ
/-- The signed wavenumber `k = 2πm/Ly`. -/
def waveNumber (c : Params) (m : ℤ) := 2*π*m/c.Ly
/-- The eigenvalue `s` of `-Δ` on the mode. -/
def eigenvalue (c : Params) (z : Index) := spectrum (z.2+1) (waveNumber c z.1)
/-- The symbol `ik/(1+s)` of `∂_y(1-Δ)⁻¹`. -/
def symbol (c : Params) (z : Index) : ℂ :=
  Complex.I * ↑(waveNumber c z.1) / ↑(1+eigenvalue c z)
/-- The coefficient of `F` on the mode `z`, for an `F` that is integrable on the cell: Fourier in `y`, then sine in `x`. -/
def coefficient (c : Params) (F : ℝ × ℝ → ℂ) (z : Index) :=
  Onset.sineCoeff (fun x => fourierCoeffOn c.period_pos (fun y => F (x,y)) z.1) z.2
/-- `K` acts on every mode as multiplication by the symbol, so `K = ∂_y(1-Δ)⁻¹`. -/
def IsMultiplier (c : Params) (K : Operator c) : Prop :=
  ∀ (v : Space c) (z : Index), coefficient c (K v) z = symbol c z * coefficient c v z

end Transport.SkewFlux

namespace Transport.RadialL2
open Real Set MeasureTheory

/-- Lebesgue measure on `[0,1]`. -/
abbrev measure : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)
/-- Complex `L²(0,1)`. -/
abbrev Space := Lp ℂ 2 measure
/-- Bounded operators on this space. -/
abbrev Operator := Space →L[ℂ] Space
/-- `P` is multiplication by `p`. -/
def Multiplies (p : ℝ → ℝ) (P : Operator) : Prop :=
  ∀ v : Space, (P v : ℝ → ℂ) =ᵐ[measure] fun x => (p x : ℂ)*v x
/-- `D` is the diagonal operator with entries `d j` in the sine basis. -/
def Diagonal (d : ℕ → ℝ) (D : Operator) : Prop :=
  ∀ (v : Space) (i : ℕ), Onset.sineCoeff (D v) i = (d (i+1):ℂ)*Onset.sineCoeff v i

end Transport.RadialL2

namespace Transport.Growth
open Real

/-- The same parameters with the density drop `g`, for `g > 0`. -/
def atDrop (c : Params) (g : ℝ) : Params :=
  { c with G := if 0 < g then g else c.G, drop_pos := by split; assumption; exact c.drop_pos }
/-- The square-root term `C_D R^(1/8) (G/D)^(1/2)` of Theorem 7. -/
def wall (c : Params) := wallConstant * c.R ^ ((1:ℝ)/8) * √(c.G/c.D)
/-- The mismatch correction in Theorem 7: the bound without one and without the square-root term. -/
def correction (c : Params) := c.generalBound - (1 + wall c)
/-- `C_D R^(1/8) D^(-1/2)`. -/
def squareRootCoefficient (c : Params) := wallConstant * c.R ^ ((1:ℝ)/8) / √c.D
/-- `C_≠ R^(1/6) (d/D)^(2/3)`. -/
def twoThirdsCoefficient (c : Params) :=
  mismatchConstant * c.R ^ ((1:ℝ)/6) * c.d ^ ((2:ℝ)/3) / c.D ^ ((2:ℝ)/3)

end Transport.Growth

end
end
