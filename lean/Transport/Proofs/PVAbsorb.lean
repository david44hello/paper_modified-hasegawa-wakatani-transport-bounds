/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.WallBandTime
public import Transport.Proofs.EdgeConvection
public import Transport.Proofs.PerturbationPV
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

lemma scaled_young {b δ D G Z H : ℝ} (hD : 0 < D) (hG : 0 < G)
    (hz : 0 ≤ Z) (hh : 0 ≤ H) (h : b/δ ≤ 2*δ/π^2*√Z*√H) :
    b/(D*G*δ) ≤ H/G^2 + δ^2/(π^4*D^2)*Z := by
  have hs := sq_nonneg (√H/G - δ/(π^2*D)*√Z)
  rw [sub_sq,div_pow,mul_pow,Real.sq_sqrt hh,Real.sq_sqrt hz] at hs
  rw [mul_comm (D*G),← div_div]
  refine (div_le_div_of_nonneg_right h (by positivity : 0 ≤ D*G)).trans ?_
  rw [div_pow,mul_pow,← pow_mul,show (2:ℕ)*2 = 4 by decide] at hs
  simp only [div_eq_mul_inv,mul_inv] at hs ⊢
  linarith only [hs]

lemma gradient_cont (c : Params) {f : Field} {A : ℝ} {τ d : ℝ → ℝ}
    (hf : smooth f) (h : Lifted.Trace A τ d) :
    ContinuousOn (Lifted.gradient c f (Lifted.slope A d)) (Ici 0) := by
  have he := (grad_cont hf c).sub ((WeakLift.slope_cont c h hf.dx).const_mul 2)
  exact (he.add_const (Lifted.cost d-A^2)).congr fun _ ht => WeakLift.gradient_eq c hf h ht

lemma negative_band {δ : ℝ} (h : layer δ) {r : ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 1)) :
    -Edge.band δ r ≤ Edge.band δ (fun x => |r x|) := by
  have hb := Layers.band_mono h (hr.const_mul (-1)) hr.abs
    (fun x _ => by simpa using neg_le_abs (r x))
  rw [Layers.band_mul,neg_one_mul] at hb
  exact hb

end Edges

theorem pv_layer_absorb (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (δ : ℝ) (hδ : layer δ) (t : ℝ) (ht : 0 ≤ t) :
    let q := u.ζ-u.n
    let g := Lifted.slope (-c.G) (Edge.derivative (-c.G) δ)
    Edge.band δ (fun x => |zonal c (fluct c q * (-dy u.φ)) t x|) / (c.D*c.G*δ) ≤
      Lifted.gradient c q g t/c.G^2 + δ^2/(π^4*c.D^2)*normSq c (fluct c u.ζ) t := by
  intro q g
  have hf : smooth q := smooth_disturbance hu
  have hw : WallZero q := wall_disturbance hu
  exact Edges.scaled_young c.diff_pos c.drop_pos (normSq_nonneg _ _ _)
    (add_nonneg (normSq_nonneg _ _ _) (normSq_nonneg _ _ _))
    (absolute_layer_flux c u hu q hf hw _ _ _ (Edges.trace (-c.G) hδ) δ hδ t ht)

theorem pv_layer_estimate (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (δ : ℝ) (hδ : layer δ) (T : ℝ) (hT : 0 < T) :
    let q := u.ζ-u.n
    let b := Lifted.offset (-c.G) (Edge.profile (-c.G) δ)
    c.nu (avg (flux c u)) T ≤ 1/(2*δ) +
      δ^2/(π^4*c.D^2)*avg (normSq c (fluct c u.ζ)) T +
      (Lifted.endpoint c q b T-Lifted.endpoint c q b 0)/(T*c.D*c.G^2) := by
  intro q b
  let g := Lifted.slope (-c.G) (Edge.derivative (-c.G) δ)
  let J := fluct c q * (-dy u.φ)
  let Z := normSq c (fluct c u.ζ)
  let H := Lifted.gradient c q g
  let A := δ^2/(π^4*c.D^2)
  let B := c.D*c.G*δ
  have hp : 0 < B := mul_pos (mul_pos c.diff_pos c.drop_pos) hδ.1
  have hf : smooth q := smooth_disturbance hu
  have hj : Regular J := (fluct_regular hf.cont c).prod
    (show Regular (-dy u.φ) from hu.potential_smooth.dy.cont.neg)
  have h1 : ContinuousOn (Edge.convection c u q δ) (Ici 0) := Edges.band_time c hj hδ
  have h2 : ContinuousOn H (Ici 0) := Edges.gradient_cont c hf (Edges.trace (-c.G) hδ)
  have h3 : ContinuousOn Z (Ici 0) := fluct_norm_cont hu.potential_smooth.lap c
  have hw (t : ℝ) (ht : 0 < t) :
      (-1/B)*Edge.convection c u q δ t ≤ (1/c.G^2)*H t + A*Z t := by
    have hn : -Edge.convection c u q δ t ≤ Edge.band δ (fun x => |zonal c J t x|) :=
      Edges.negative_band hδ (zonal_radial hj c ht.le)
    rw [show (-1/B)*Edge.convection c u q δ t = -Edge.convection c u q δ t/B by ring,
      one_div,inv_mul_eq_div]
    exact (div_le_div_of_nonneg_right hn hp.le).trans (pv_layer_absorb c u hu δ hδ t ht.le)
  have hh := avg_mono (h1.const_mul (-1/B)) ((h2.const_mul (1/c.G^2)).add (h3.const_mul A)) hw hT
  rw [avg_mul,WeakLift.avg_add_fn (h2.const_mul _) (h3.const_mul _) hT,avg_mul,avg_mul] at hh
  have hx := pv_wall_window c u hu he δ hδ T hT
  dsimp only at hx
  unfold A B H Z g q at hh
  unfold b q
  simp only [div_eq_mul_inv] at hh hx ⊢
  linarith only [hh,hx]

end Transport.Proofs
end
