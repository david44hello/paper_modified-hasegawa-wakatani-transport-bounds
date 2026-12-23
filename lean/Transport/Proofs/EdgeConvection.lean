/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Edge
public import Transport.Proofs.EdgeProfile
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
open Edge WeakLift
variable {δ t x : ℝ} {c : Params} {u : Fields} {wall : Wall} {f : Field}

lemma projection (hu : Solution c u wall) (hf : smooth f)
    (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) :
    zonal c (fluct c f * (-dy u.φ)) t x = -zonal c (f*dy u.φ) t x := by
  have h1 : IntervalIntegrable (fun y => f t x y * dy u.φ t x y) volume 0 c.Ly :=
    ((hf.mul hu.potential_smooth.dy).around ht hx).intervalIntegrable _ _
  have h2 := ((hu.potential_smooth.dy.around ht hx).const_mul (zonal c f t x)).intervalIntegrable
    (μ := volume) 0 c.Ly
  unfold zonal at h2
  have hz := Layers.around_zero hu.potential_smooth hu.periodicφ ht hx
  have hzero : (∫ y in (0:ℝ)..c.Ly, dy u.φ t x y) = 0 :=
    (div_eq_zero_iff.mp hz).resolve_right c.period_pos.ne'
  simp only [zonal,fluct,Pi.mul_apply,Pi.neg_apply,mul_neg,sub_mul,
    intervalIntegral.integral_neg,intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul,hzero,mul_zero,sub_zero,neg_div]

lemma band_walls (c : Params) (h : layer δ) (hf : smooth f) (ht : 0 ≤ t) :
    Edge.band δ (zonal c f t) = Layers.walls c δ f t := by
  rw [Layers.walls,Layers.strip_zonal c h.1.le (Layers.left_sub h) hf.cont ht,
    Layers.strip_zonal c (by linarith [h.1]) (Layers.right_sub h) hf.cont ht]
  rfl

lemma convection_eq (hu : Solution c u wall) (hf : smooth f) (h : layer δ) (ht : 0 ≤ t) :
    Edge.convection c u f δ t = -Edge.band δ (zonal c (f*dy u.φ) t) := by
  have hr : 1-δ ≤ 1 := by linarith [h.1]
  unfold Edge.convection Edge.band
  rw [neg_add,← intervalIntegral.integral_neg,← intervalIntegral.integral_neg]
  exact congrArg₂ (· + ·)
    (intervalIntegral.integral_congr_Ioo_of_le h.1.le (fun _ hx =>
      projection hu hf ht (Layers.left_sub h (Ioo_subset_Icc_self hx))))
    (intervalIntegral.integral_congr_Ioo_of_le hr (fun _ hx =>
      projection hu hf ht (Layers.right_sub h (Ioo_subset_Icc_self hx))))

end Edges
open WeakLift

theorem layer_convection (c : Params) (u : Fields) (wall : Wall) (hu : Solution c u wall)
    (f : Field) (hf : smooth f) (A δ : ℝ) (hδ : layer δ) (t : ℝ) (ht : 0 ≤ t) :
    Lifted.drift c u f (Edge.derivative A δ) (Lifted.offset A (Edge.profile A δ)) t =
      -A/(2*δ) * Edge.convection c u f δ t := by
  have hh := Edges.trace A hδ
  have hp := hf.mul hu.potential_smooth.dy
  rw [drift_eq hu hh hf ht,slope_split c hh hp ht,weight_eq,
    Edges.test A hδ (zonal_radial hp.cont c ht),Edges.convection_eq hu hf hδ ht]
  ring

theorem pv_wall_window (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (δ : ℝ) (hδ : layer δ) (T : ℝ) (hT : 0 < T) :
    let q := u.ζ-u.n
    let b := Lifted.offset (-c.G) (Edge.profile (-c.G) δ)
    let g := Lifted.slope (-c.G) (Edge.derivative (-c.G) δ)
    c.nu (avg (flux c u)) T + avg (Lifted.gradient c q g) T/c.G^2 =
      1/(2*δ) - avg (Edge.convection c u q δ) T/(c.D*c.G*δ) +
        (Lifted.endpoint c q b T-Lifted.endpoint c q b 0)/(T*c.D*c.G^2) := by
  intro q b g
  have hh := Edges.trace (-c.G) hδ
  have hw := (pv_lift c u hu he _ _ hh T hT).1
  have hq : smooth q := smooth_disturbance hu
  have heq : avg (Lifted.drift c u q (Edge.derivative (-c.G) δ) b) T =
      -(-c.G)/(2*δ)*avg (Edge.convection c u q δ) T := by
    rw [← avg_mul]
    exact avg_eq_on hT (fun t ht => layer_convection c u _ hu q hq _ _ hδ t ht)
  rw [heq,Edges.square _ hδ] at hw
  change c.D*avg (Lifted.gradient c q g) T +
    2*(-(-c.G)/(2*δ)*avg (Edge.convection c u q δ) T) =
    c.D*((-c.G)^2/(2*δ)) - c.D*c.G^2 - c.G*avg (flux c u) T +
    (Lifted.endpoint c q b T - Lifted.endpoint c q b 0)/T at hw
  have hG := c.drop_pos
  have hd := c.diff_pos
  have hδ' := hδ.1
  rw [Params.nu]
  field_simp at hw ⊢
  linarith only [hw]

end Transport.Proofs
end
