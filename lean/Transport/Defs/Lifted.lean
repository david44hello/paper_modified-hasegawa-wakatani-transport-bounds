/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Master
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Transport.Lifted

/-- Real H¹(0,1) with prescribed traces. The continuous representative is τ.
Its L² weak derivative d is characterized by testing against C¹ functions.
Neither differentiability of τ nor continuity of d is required. -/
structure Trace (A : ℝ) (τ d : ℝ → ℝ) : Prop where
  left : τ 0 = A
  right : τ 1 = 0
  continuous : ContinuousOn τ (Icc 0 1)
  integrable : IntegrableOn d (Icc 0 1)
  square : IntegrableOn (fun x => d x ^ 2) (Icc 0 1)
  parts : ∀ ψ ψ' : ℝ → ℝ, ContinuousOn ψ (Icc 0 1) → ContinuousOn ψ' (Icc 0 1) →
    (∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt ψ (ψ' x) x) →
    (∫ x in (0:ℝ)..1, τ x * ψ' x) =
      τ 1 * ψ 1 - τ 0 * ψ 0 - ∫ x in (0:ℝ)..1, d x * ψ x

def cost (d : ℝ → ℝ) := ∫ x in (0:ℝ)..1, d x ^ 2
def offset (A : ℝ) (τ : ℝ → ℝ) (x : ℝ) := τ x - A*(1-x)
def slope (A : ℝ) (d : ℝ → ℝ) (x : ℝ) := d x + A
def radial (b : ℝ → ℝ) : Field := fun _ x _ => b x

/-- f is the perturbation from the affine state. Subtract the offset b,
whose weak derivative is g. Only the smooth perturbation is differentiated. -/
def shifted (f : Field) (b : ℝ → ℝ) := f - radial b
def gradient (c : Params) (f : Field) (g : ℝ → ℝ) (t : ℝ) :=
  normSq c (dx f - radial g) t + normSq c (dy f) t

def cross (c : Params) (f : Field) (d g : ℝ → ℝ) :=
  mean c (radialWeight d (dx f - radial g))

def drift (c : Params) (u : Fields) (f : Field) (d b : ℝ → ℝ) :=
  mean c (radialWeight d (shifted f b * (-dy u.φ)))

def endpoint (c : Params) (f : Field) (b : ℝ → ℝ) (t : ℝ) :=
  cost b - normSq c (shifted f b - radial b) t / 2

def densityEnd (c : Params) (u : Fields) (b : ℝ → ℝ) (t : ℝ) :=
  endpoint c u.n b t - gradSq c u.φ t / 2

def w (c : Params) (u : Fields) := fluct c u.n - fluct c u.φ

def above (c : Params) (u : Fields) : Field := fun t x y => max (u.pv c t x y) 0
def below (c : Params) (u : Fields) : Field := fun t x y => max (-c.G-u.pv c t x y) 0

end Transport.Lifted
end
