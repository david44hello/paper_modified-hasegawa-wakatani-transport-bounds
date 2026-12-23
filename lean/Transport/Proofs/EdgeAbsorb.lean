/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Edge
public import Transport.Proofs.EdgeConvection
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace Transport.Proofs
open MeasureTheory

namespace Edges
open Edge WeakLift Layers
variable {δ t : ℝ} {c : Params} {u : Fields} {wall : Wall}

lemma gradient_density (hu : Solution c u wall) (h : layer δ) (ht : 0 ≤ t) :
    Lifted.gradient c u.n (Lifted.slope c.G (Edge.derivative c.G δ)) t =
      radialCost c u δ t + normSq c (dy u.n) t := by
  have hr := trace c.G h
  have hn := hu.density_smooth
  rw [gradient_eq c hn hr ht,Edges.square _ h,slope_split c hr hn.dx ht,
    mean_dx_zero hn hu.zeroN c ht,mul_zero,add_zero,weight_eq,
    test c.G h (zonal_radial hn.dx.cont c ht),band_walls c h hn.dx ht,gradSq,Pi.add_apply,radialCost]
  have hδ := h.1
  field_simp
  ring

lemma work_drift (hu : Solution c u wall) (h : layer δ) (ht : 0 ≤ t) :
    2*Lifted.drift c u u.n (Edge.derivative c.G δ)
      (Lifted.offset c.G (Edge.profile c.G δ)) t = -wallWork c u δ t := by
  rw [layer_convection c u wall hu _ hu.density_smooth _ _ h t ht,
    convection_eq hu hu.density_smooth h ht,
    band_walls c h (hu.density_smooth.mul hu.potential_smooth.dy) ht,wallWork]
  ring

lemma spatial (hu : Solution c u wall) (h : layer δ) (ht : 0 ≤ t) :
    |wallWork c u δ t| ≤ 2*c.G*δ/π^2 *
      √(Lifted.gradient c u.n (Lifted.slope c.G (Edge.derivative c.G δ)) t) *
      √(normSq c u.ζ t) := by
  let Z := normSq c u.ζ t
  let H := Lifted.gradient c u.n (Lifted.slope c.G (Edge.derivative c.G δ)) t
  let C := 2*c.G*δ/π^2
  have hc : 0 < C := by have := h.1; have := c.drop_pos; unfold C; positivity
  have hh : 0 ≤ H := add_nonneg (normSq_nonneg _ _ _) (normSq_nonneg _ _ _)
  have hb (k : ℝ) : 2*k*wallWork c u δ t ≤ C*(k^2*Z + H) := by
    refine (wall_pair hu h ht k).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hc.le)
    unfold H
    rw [gradient_density hu h ht]
    exact le_add_of_nonneg_right (normSq_nonneg _ _ _)
  have ha : |wallWork c u δ t|/C ≤ √Z * √H := by
    apply optimize_pair (normSq_nonneg _ _ _) hh
    intro k
    rw [← mul_div_assoc,div_le_iff₀' hc]
    rcases le_total 0 (wallWork c u δ t) with hx|hx
    · rw [abs_of_nonneg hx]
      exact hb k
    · rw [abs_of_nonpos hx]
      linarith only [hb (-k)]
  rw [div_le_iff₀ hc] at ha
  exact ha.trans_eq (by change √Z * √H * C = C*√H*√Z; ring)

end Edges

theorem density_wall_absorb (c : Params) (u : Fields) (wall : Wall) (hu : Solution c u wall)
    (δ : ℝ) (hδ : layer δ) (t : ℝ) (ht : 0 ≤ t) :
    let d := Edge.derivative c.G δ
    let b := Lifted.offset c.G (Edge.profile c.G δ)
    let H := Lifted.gradient c u.n (Lifted.slope c.G d) t
    let Z := normSq c u.ζ t
    2*|Lifted.drift c u u.n d b t| ≤ 2*c.G*δ/π^2 * √H * √Z ∧
    (c.G*δ/π^2 ≤ √(c.D*c.μ) →
      2*|Lifted.drift c u u.n d b t| ≤ c.D*H + c.μ*Z) := by
  intro d b H Z
  have h : 2*|Lifted.drift c u u.n d b t| ≤ 2*c.G*δ/π^2*√H*√Z := by
    change 2*|Lifted.drift c u u.n (Edge.derivative c.G δ)
      (Lifted.offset c.G (Edge.profile c.G δ)) t| ≤ _
    rw [show (2:ℝ)*|Lifted.drift c u u.n (Edge.derivative c.G δ)
      (Lifted.offset c.G (Edge.profile c.G δ)) t| = |Layers.wallWork c u δ t| by
        simpa only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_neg] using
          congrArg abs (Edges.work_drift hu hδ ht)]
    exact Edges.spatial hu hδ ht
  refine ⟨h,fun hx => h.trans ?_⟩
  have hh : 0 ≤ H := add_nonneg (normSq_nonneg _ _ _) (normSq_nonneg _ _ _)
  have hz : 0 ≤ Z := normSq_nonneg _ _ _
  have he := sq_nonneg (√c.D*√H-√c.μ*√Z)
  rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt c.diff_pos.le,Real.sq_sqrt c.visc_pos.le,
    Real.sq_sqrt hh,Real.sq_sqrt hz] at he
  rw [Real.sqrt_mul c.diff_pos.le] at hx
  rw [show 2*c.G*δ/π^2 = 2*(c.G*δ/π^2) by ring]
  linarith only [he,mul_le_mul_of_nonneg_right hx
    (mul_nonneg (Real.sqrt_nonneg H) (Real.sqrt_nonneg Z))]

end Transport.Proofs
end
