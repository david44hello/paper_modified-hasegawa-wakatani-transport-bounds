/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Channel

@[expose] public section
noncomputable section
open Real
namespace Transport.Initial

/-- A standing sine mode with a freely chosen poloidal phase. -/
def mode (j k : ℕ) (θ : ℝ) : Field :=
  fun _ x y => Real.sin ((j:ℝ)*π*x)*Real.cos ((k:ℝ)*y+θ)

/-- The four harmonics in the order used in the initial data. -/
def four (θ : Fin 4 → ℝ) :=
  mode 1 2 (θ 0) + mode 2 2 (θ 1) + mode 1 3 (θ 2) + mode 2 1 (θ 3)

def starts (u : Fields) (θ ψ : Fin 4 → ℝ) : Prop :=
  Set.EqOn (u.φ 0) (((1/100000:ℝ) • four θ) 0) (Set.Icc 0 1) ∧
  Set.EqOn (u.n 0) (((1/10000:ℝ) • four ψ) 0) (Set.Icc 0 1)

end Transport.Initial
end
