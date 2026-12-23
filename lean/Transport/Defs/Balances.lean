/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Parameters

@[expose] public section
noncomputable section
open Real
namespace Transport

def layer (δ : ℝ) : Prop := 0 < δ ∧ δ ≤ 1/2

/-- A finite-window scalar consequence of testing the lifted energy equation.
For the channel, h is the square root of the averaged radial cost after
lifting, z is the RMS vorticity and J is the signed wall work. -/
def Lift (c : Params) (F : ℝ → ℝ) : Prop :=
  ∃ E : ℝ, 0 ≤ E ∧ ∀ δ : ℝ, layer δ → ∀ T : ℝ, 0 < T →
    ∃ h z J : ℝ, 0 ≤ h ∧ 0 ≤ z ∧
      c.G * F T + c.D * h^2 + c.μ * z^2 ≤
        c.D * c.G^2 * (1/(2*δ) - 1) + J + E/T ∧
      J ≤ 2 * c.G * δ / π^2 * h * z ∧
      -E/T ≤ c.G * F T

/-- The channel uses RMS density gradient v, fluctuating potential vorticity q,
fluctuating vorticity z and full vorticity gradient p. The scalar x bounds the
contribution of excursions after division by κ. The strain majorant w uses
the relaxed coefficient 1/π after the sharper estimate with 2/(3π).
The lifted radial cost has square root h and the signed wall work is J.
One constant E dominates all endpoint terms. -/
def Window (c : Params) (T F δ E : ℝ) : Prop :=
  ∃ v x q z p w h J : ℝ,
    0 ≤ v ∧ 0 ≤ x ∧ 0 ≤ q ∧ 0 ≤ z ∧ 0 ≤ p ∧ 0 ≤ w ∧ 0 ≤ h ∧
    c.D*v^2 ≤ c.G*F + E/T ∧
    c.μ*x^2 ≤ |c.μ-c.D| * v*x + E/T ∧
    q ≤ c.G/2 + x/c.κ ∧
    c.μ*p^2 + c.α*z^2 ≤ c.α*q*z + E/T ∧
    w^2 ≤ z*p/π ∧
    c.G*F + c.D*h^2 ≤ c.D*c.G^2*(1/(2*δ)-1) + J + E/T ∧
    15 * J^2 ≤ 4 * c.G^2 * δ^3 * w^2 * h^2

/-- No solution property is built into a scalar record. Each use for a physical
trajectory requires a separate proof from the channel equations. -/
def WallData (c : Params) (F : ℝ → ℝ) : Prop :=
  Lift c F ∧ ∃ E : ℝ, 0 ≤ E ∧ ∀ δ : ℝ, layer δ → ∀ T : ℝ, 0 < T → Window c T (F T) δ E

/-- Diffusive losses in the weighted energy test. At r = 1 the signed
resistive term is nonpositive. At r < 1 use the two Poincaré inequalities.
Here r is the square root of the weight on density energy. -/
def EnergyData (c : Params) (F : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ E : ℝ, 0 ≤ E ∧ ∀ T : ℝ, 0 < T →
    ∃ v z : ℝ, 0 ≤ v ∧ 0 ≤ z ∧
      |F T| ≤ 2 / (5 * π^2) * v*z ∧
      c.D*r^2*v^2 + c.μ*z^2 ≤
        r^2*c.G*F T + (if r = 1 then 0 else c.α*(1+r^2)/π^3*v*z) + E/T

/-- L is a limiting flux. The layer width remains free until optimization. -/
def WallLaw (c : Params) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ δ : ℝ, layer δ →
    1 + L / (c.D*c.G) ≤ 1/(2*δ) +
      δ^3 * √c.R * (c.G/2 + c.d * √(c.G*L/c.D))^2 / (45*π*c.D^2)

def lowDrive (c : Params) : Prop :=
  (c.G/c.D)^2 * √c.R < 480 * π

end Transport
end
