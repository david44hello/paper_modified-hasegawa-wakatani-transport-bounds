/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Edge
public import Transport.Proofs.WallAbsolute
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
open Layers
variable {c : Params} {δ t T : ℝ} {f : Field}

lemma band_time (c : Params) (hf : Regular f) (h : layer δ) :
    ContinuousOn (fun t => Edge.band δ (zonal c f t)) (Ici 0) := by
  have hc : ContinuousOn (walls c δ f) (Ici 0) :=
    (strip_cont c h.1.le (left_sub h) hf).add
      (strip_cont c (by linarith [h.1]) (right_sub h) hf)
  exact hc.congr (fun _ ht => regular_walls c h hf ht)

lemma band_time_abs (c : Params) (hf : Regular f) (h : layer δ) :
    ContinuousOn (fun t => Edge.band δ (fun x => |zonal c f t x|)) (Ici 0) := by
  let r : Field := fun s x _ => |zonal c f s x|
  have hr : Regular r := (zonal_regular hf c).abs
  have he (s : ℝ) : zonal c r s = fun x => |zonal c f s x| := by
    funext x
    simp only [zonal,r,intervalIntegral.integral_const,sub_zero,smul_eq_mul,
      mul_div_cancel_left₀ _ c.period_pos.ne']
  exact (band_time c hr h).congr fun s _ => congrArg (Edge.band δ) (he s).symm

lemma avg_band_le (c : Params) (hf : Regular f) (h : layer δ) (hT : 0 < T) :
    avg (fun t => Edge.band δ (zonal c f t)) T ≤
      avg (fun t => Edge.band δ (fun x => |zonal c f t x|)) T := by
  apply avg_mono (band_time c hf h) (band_time_abs c hf h) _ hT
  intro t ht
  have hr := zonal_radial hf c ht.le
  exact band_mono h hr hr.abs (fun _ _ => le_abs_self _)

end Edges

theorem density_band_window (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (δ : ℝ) (hδ : layer δ) (T : ℝ) (hT : 0 < T) :
    let g := Lifted.slope c.G (Edge.derivative c.G δ)
    let b := Lifted.offset c.G (Edge.profile c.G δ)
    c.G*avg (flux c u) T + c.D*avg (Lifted.gradient c u.n g) T ≤
      c.D*c.G^2*(1/(2*δ)-1) +
      c.G/δ*avg (fun t => Edge.band δ (fun x => |zonal c (fluct c u.n * (-dy u.φ)) t x|)) T +
      (c.G^2-Lifted.densityEnd c u b 0)/T := by
  intro g b
  let d := Edge.derivative c.G δ
  let s := Edge.profile c.G δ
  let J := fluct c u.n * (-dy u.φ)
  have hh : Lifted.Trace c.G s d := Edges.trace c.G hδ
  have hj : Regular J := (fluct_regular hu.density_smooth.cont c).prod
    (show Regular (-dy u.φ) from hu.potential_smooth.dy.cont.neg)
  have hi := Edges.avg_band_le c hj hδ hT
  have heq : avg (Lifted.drift c u u.n d b) T =
      -c.G/(2*δ)*avg (fun t => Edge.band δ (zonal c J t)) T := by
    rw [← avg_mul]
    exact WeakLift.avg_eq_on hT (fun t ht => layer_convection c u _ hu u.n hu.density_smooth _ _ hδ t ht)
  obtain ⟨h1,h2,_⟩ := density_endpoint c u s d hh T
  have hend : Lifted.densityEnd c u b T ≤ c.G^2 := by
    refine h1.trans (h2 ?_)
    intro x hx
    simpa only [uIcc_of_le c.drop_pos.le] using (layer_profile c.G δ hδ).2.2 x hx
  have hz := mul_nonneg c.visc_pos.le (avg_nonneg (normSq_nonneg c u.ζ) hT)
  have hw := mul_nonneg c.coupling_nonneg (avg_nonneg (normSq_nonneg c (Lifted.w c u)) hT)
  have hf := density_lift c u hu s d hh T hT
  have hcost : Lifted.cost d = c.G^2/(2*δ) := Edges.square c.G hδ
  have ha := mul_le_mul_of_nonneg_left hi (div_nonneg c.drop_pos.le hδ.1.le)
  have hb := div_le_div_of_nonneg_right
    (sub_le_sub hend (le_refl (Lifted.densityEnd c u b 0))) hT.le
  change c.D*avg (Lifted.gradient c u.n g) T + c.μ*avg (normSq c u.ζ) T +
      c.α*avg (normSq c (Lifted.w c u)) T + 2*avg (Lifted.drift c u u.n d b) T =
      c.D*Lifted.cost d - c.D*c.G^2 - c.G*avg (flux c u) T +
        (Lifted.densityEnd c u b T-Lifted.densityEnd c u b 0)/T at hf
  rw [heq,hcost,show 2*(-c.G/(2*δ)*avg (fun t => Edge.band δ (zonal c J t)) T) =
    -(c.G/δ)*avg (fun t => Edge.band δ (zonal c J t)) T by ring] at hf
  rw [show c.D*c.G^2*(1/(2*δ)-1) = c.D*(c.G^2/(2*δ))-c.D*c.G^2 by ring]
  unfold J at hf ha
  linarith only [hf,ha,hb,hz,hw]

end Transport.Proofs
end
