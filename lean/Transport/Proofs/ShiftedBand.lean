/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.WallNorm
public import Transport.Proofs.WallProjected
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

/-- The same constant slope on both layers. Values at the two corners
do not enter the integral. -/
lemma band_restrict {F H : ℝ → ℝ} (h : layer δ)
    (hf : ContinuousOn F (Icc 0 1)) (hh : ContinuousOn H (Icc 0 1)) (hn : ∀ x, 0 ≤ H x) :
    let S := Edges.mask δ
    let U := S.indicator F + Sᶜ.indicator H
    Edge.band δ U = Edge.band δ F ∧ Edge.band δ F ≤ ∫ x in (0:ℝ)..1, U x := by
  intro S U
  let V := S.indicator F
  have hm : MeasurableSet S := Edges.measurable _
  have hV : IntegrableOn V (Icc 0 1) := hf.integrableOn_Icc.indicator hm
  have he (x : ℝ) (hx : x ∈ Ioo (0:ℝ) δ) : x ∈ S := Or.inl hx.2.le
  have hr (x : ℝ) (hx : x ∈ Ioo (1-δ) 1) : x ∈ S := Or.inr hx.1.le
  have hi : (∫ x in (0:ℝ)..1, V x) = Edge.band δ F := by
    refine Edges.layers h hV (fun x hx => indicator_of_mem (he x hx) _) ?_
      (fun x hx => indicator_of_mem (hr x hx) _)
    intro x hx
    exact indicator_of_notMem (show x ∉ S from fun h =>
      h.elim (fun h' => hx.1.not_ge h') (fun h' => hx.2.not_ge h')) _
  constructor
  · unfold Edge.band
    exact congrArg₂ (· + ·)
      (intervalIntegral.integral_congr_Ioo_of_le h.1.le
        (fun x hx => by simp [U,he x hx]))
      (intervalIntegral.integral_congr_Ioo_of_le (by linarith [h.1])
        (fun x hx => by simp [U,hr x hx]))
  · rw [← hi]
    have hu : IntegrableOn U (Icc 0 1) :=
      hV.add (hh.integrableOn_Icc.indicator hm.compl)
    apply intervalIntegral.integral_mono_on zero_le_one
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hV)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hu)
    intro x _
    by_cases hx : x ∈ S <;> simp [U,V,hx,hn]

lemma band_shift (hu : Solution c u .stressFree) (h : layer δ) (ht : 0 ≤ t) :
    let g := Lifted.slope c.G (Edge.derivative c.G δ)
    let q := dx u.n - Lifted.radial g
    let p := dx u.n - Lifted.radial (fun _ => slope c.G δ)
    Edge.band δ (zonal c (q*q) t) = Edge.band δ (zonal c (p*p) t) ∧
    Edge.band δ (zonal c (p*p) t) ≤ normSq c q t := by
  intro g q p
  let r := dx u.n - Lifted.radial (fun _ => c.G)
  have hp : Regular p := Regular.diff hu.density_smooth.dx.cont (WeakLift.radial_regular continuousOn_const)
  have hr : Regular r := Regular.diff hu.density_smooth.dx.cont (WeakLift.radial_regular continuousOn_const)
  have he : zonal c (q*q) t =
      (Edges.mask δ).indicator (zonal c (p*p) t) + (Edges.mask δ)ᶜ.indicator (zonal c (r*r) t) := by
    funext x
    by_cases hx : x ∈ Edges.mask δ
    · have hg : g x = slope c.G δ := by
        unfold g Lifted.slope Edge.derivative
        rw [ite_eq_left (show x ≤ δ ∨ 1-δ ≤ x from hx),Layers.slope]
        ring
      simp [q,p,hx,zonal,Lifted.radial,hg]
    · have hg : g x = c.G := by
        unfold g Lifted.slope Edge.derivative
        rw [ite_eq_right (show ¬(x ≤ δ ∨ 1-δ ≤ x) from hx),zero_add]
      simp [q,r,hx,zonal,Lifted.radial,hg]
  rw [normSq,mean,he]
  exact band_restrict h (zonal_radial (hp.prod hp) c ht) (zonal_radial (hr.prod hr) c ht)
    (WallEstimate.zonal_sq c r t)

end RadialEnergy

end Transport.Proofs
end
