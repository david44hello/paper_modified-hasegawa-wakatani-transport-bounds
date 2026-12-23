/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ShiftedBand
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



namespace RadialEnergy
open Layers
variable {c : Params} {u : Fields} {δ t : ℝ}

lemma band_one (hu : Solution c u .stressFree) (h : layer δ) (ht : 0 ≤ t) (y : ℝ) :
    let F := fun x => u.n t x y - bias c.G δ x
    let P := fun x => dx u.n t x y - Layers.slope c.G δ
    band δ (fun x => F x ^ 2) ≤ 4*δ^2/π^2*band δ (fun x => P x ^ 2) := by
  intro F P
  have hn := hu.density_smooth
  have hg : ContinuousOn P (Icc 0 1) := (hn.dx.radial ht y).sub continuousOn_const
  have h0 : (0:ℝ) ∈ Icc 0 δ := ⟨le_rfl,h.1.le⟩
  have h1 : (1:ℝ) ∈ Icc (1-δ) 1 := ⟨sub_le_self _ h.1.le,le_rfl⟩
  have hl (x) (hx : x ∈ Icc 0 δ) : HasDerivWithinAt F (P x) (Icc 0 δ) x := by
    have hd : HasDerivAt (fun r => Layers.slope c.G δ * r) (Layers.slope c.G δ) x := by
      simpa using! (hasDerivAt_id' x).const_mul (Layers.slope c.G δ)
    exact ((hn.hasDx ht (left_sub h hx) y).mono (left_sub h)).sub
      (hd.hasDerivWithinAt.congr (fun _ hz => bias_left _ h hz) (bias_left _ h hx))
  have hr (x) (hx : x ∈ Icc (1-δ) 1) : HasDerivWithinAt F (P x) (Icc (1-δ) 1) x := by
    have hd : HasDerivAt (fun r => Layers.slope c.G δ * (r-1)) (Layers.slope c.G δ) x := by
      simpa using! ((hasDerivAt_id' x).sub_const 1).const_mul (Layers.slope c.G δ)
    exact ((hn.hasDx ht (right_sub h hx) y).mono (right_sub h)).sub
      (hd.hasDerivWithinAt.congr (fun _ hz => bias_right _ h hz) (bias_right _ h hx))
  have hl' := radial_left h.1 hl (hg.mono (left_sub h)) (by
    unfold F
    rw [hu.zeroN t ht 0 (by simp) y,bias_left _ h h0]
    ring)
  have hr' := radial_right (show 1-δ < 1 by linarith [h.1]) hr (hg.mono (right_sub h)) (by
    unfold F
    rw [hu.zeroN t ht 1 (by simp) y,bias_right _ h h1]
    ring)
  rw [sub_zero] at hl'
  rw [sub_sub_cancel] at hr'
  rw [band,band,mul_add]
  exact add_le_add hl' hr'

end RadialEnergy
open Layers

theorem density_one_end (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (δ : ℝ) (hδ : layer δ) (t : ℝ) (ht : 0 ≤ t) :
    let b := Lifted.offset c.G (Edge.profile c.G δ)
    let g := Lifted.slope c.G (Edge.derivative c.G δ)
    let θ := Lifted.shifted u.n b
    let q := dx u.n - Lifted.radial g
    Edge.band δ (zonal c (θ*θ) t) ≤ 4*δ^2/π^2*Edge.band δ (zonal c (q*q) t) ∧
    Edge.band δ (zonal c (q*q) t) ≤ normSq c q t := by
  intro b g θ q
  let p := dx u.n - Lifted.radial (fun _ => Layers.slope c.G δ)
  have hb : b = bias c.G δ := by
    funext x
    simp [b,Lifted.offset,Edge.profile,bias]
  have hr : Regular θ := Regular.diff hu.density_smooth.cont
    (WeakLift.radial_regular (WeakLift.offset_cont (Edges.trace c.G hδ)))
  have hp : Regular p := Regular.diff hu.density_smooth.dx.cont
    (WeakLift.radial_regular continuousOn_const)
  have hq : Edge.band δ (zonal c (q*q) t) = Edge.band δ (zonal c (p*p) t) :=
    (RadialEnergy.band_shift hu hδ ht).1
  rw [hq]
  refine ⟨?_,(RadialEnergy.band_shift hu hδ ht).2⟩
  have hh := hr.prod hr
  have hi := hp.prod hp
  rw [Edges.regular_walls c hδ hh ht,Edges.regular_walls c hδ hi ht,
    walls_eq c hδ hh ht,walls_eq c hδ hi ht,← mul_div_assoc,
    ← intervalIntegral.integral_const_mul]
  apply div_le_div_of_nonneg_right _ c.period_pos.le
  apply intervalIntegral.integral_mono_on c.period_pos.le (band_int c hδ hh ht)
    ((band_int c hδ hi ht).const_mul _)
  intro y _
  simpa only [θ,Lifted.shifted,hb,p,Lifted.radial,Pi.mul_apply,Pi.sub_apply,← sq]
    using RadialEnergy.band_one hu hδ ht y

end Transport.Proofs
end
