/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ShiftedPoincare
public import Transport.Proofs.Decay
public import Transport.Proofs.WallRate
public import Transport.Proofs.UniformBounds
public import Transport.Proofs.ExactVorticity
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



namespace EnergyEnvelope
variable {F : ℝ → ℝ} {a B : ℝ}

lemma forced (hc : ContinuousOn F (Ici 0)) (hd : ∀ t > 0, DifferentiableAt ℝ F t)
    (hr : ∀ t > 0, deriv F t + a*F t ≤ a*B) (t : ℝ) (ht : 0 ≤ t) :
    F t ≤ B + (F 0-B)*Real.exp (-a*t) := by
  have hh : ContinuousOn (fun s => F s-B) (Ici 0) := hc.sub continuousOn_const
  have he := exponential_of_rate (H := deriv F) (γ := a) hh
    (fun s hs => (hd s hs).hasDerivAt.sub_const B)
    (fun s hs => by linarith only [hr s hs]) t ht
  linarith only [he]

lemma cap (ha : 0 < a) (t : ℝ) (ht : 0 ≤ t) (r : ℝ) :
    B+(r-B)*Real.exp (-a*t) ≤ max r B := by
  have hp := Real.exp_pos (-a*t)
  rcases le_total r B with h|h
  · exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hp.le)).trans
      (le_max_right _ _)
  · have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) ht)
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr h)])
      (le_max_left _ _)

end EnergyEnvelope

theorem layer_gronwall (c : Params) (u : Fields) (hu : Solution c u .stressFree) :
    let δ := min (1/2) (π^2*√(c.D*c.μ)/(√2*c.G))
    let b := Lifted.offset c.G (Edge.profile c.G δ)
    let θ := Lifted.shifted u.n b
    let E := fun t => (normSq c θ t + gradSq c u.φ t)/2
    let a := min c.D c.μ * π^2
    let B := c.D*c.G^2/(2*δ)/a
    0 < a ∧ ∀ t ≥ 0,
      π^2*gradSq c u.φ t ≤ normSq c u.ζ t ∧
      E t ≤ B + (E 0-B)*Real.exp (-a*t) ∧
      energy c u t ≤ 2*max (E 0) B + Lifted.cost b := by
  intro δ b θ E a B
  let d := Edge.derivative c.G δ
  let g := Lifted.slope c.G d
  have hδ : layer δ := (wall_width c).1
  have h : Lifted.Trace c.G (Edge.profile c.G δ) d := Edges.trace c.G hδ
  have hb : ContinuousOn b (Icc 0 1) := WeakLift.offset_cont h
  have hθ : Regular θ := Regular.diff hu.density_smooth.cont (WeakLift.radial_regular hb)
  have hc : ContinuousOn E (Ici 0) :=
    ((regular_norm_cont hθ c).add (grad_cont hu.potential_smooth c)).div_const 2
  have hd (s : ℝ) (hs : 0 < s) : DifferentiableAt ℝ E s :=
    (density_single_lift c u hu _ _ h s hs).differentiableAt
  have ha : 0 < a := mul_pos (lt_min c.diff_pos c.visc_pos) (by positivity)
  have hz (s) (hs : 0 ≤ s) : π^2*gradSq c u.φ s ≤ normSq c u.ζ s :=
    poincare_lap hu.potential_smooth hu.zeroφ hu.periodicφ hs
  have hr (s : ℝ) (hs : 0 < s) : deriv E s + a*E s ≤ a*B := by
    have hn := shifted_poincare c u.n hu.density_smooth hu.zeroN _ _ _ h s hs.le
    have h1 : π^2*normSq c θ s ≤ Lifted.gradient c u.n g s := hn.1.trans hn.2
    have h2 := mul_le_mul (min_le_left c.D c.μ) h1
      (mul_nonneg (sq_nonneg _) (normSq_nonneg _ _ _)) c.diff_pos.le
    have h3 := mul_le_mul (min_le_right c.D c.μ) (hz s hs.le)
      (mul_nonneg (sq_nonneg _) (gradSq_nonneg _ _ _)) c.visc_pos.le
    have hh : deriv E s + c.D/2*Lifted.gradient c u.n g s + c.μ/2*normSq c u.ζ s +
        c.α*normSq c (Lifted.w c u) s ≤ c.D*c.G^2/(2*δ) := layer_energy_rate c u hu s hs
    unfold B
    rw [mul_div_cancel₀ _ ha.ne']
    change deriv E s + (min c.D c.μ*π^2)*((normSq c θ s+gradSq c u.φ s)/2) ≤ _
    linarith only [hh,h2,h3,mul_nonneg c.coupling_nonneg (normSq_nonneg c (Lifted.w c u) s)]
  refine ⟨ha,fun t ht => ?_⟩
  have hs := EnergyEnvelope.forced hc hd hr t ht
  refine ⟨hz t ht,hs,?_⟩
  have hu' : E t ≤ max (E 0) B := hs.trans (EnergyEnvelope.cap ha t ht _)
  have he : energy c u t ≤ 2*E t + Lifted.cost b := by
    have hn := normSq_nonneg c (Lifted.shifted u.n b - Lifted.radial b) t
    have hw := WeakLift.endpoint_eq c hu.density_smooth hb ht
    rw [Lifted.endpoint] at hw
    unfold E θ
    rw [WeakLift.shifted_eq c hu.density_smooth hb ht,energy]
    linarith only [hn,hw,gradSq_nonneg c u.φ t]
  exact he.trans (add_le_add (mul_le_mul_of_nonneg_left hu' (by norm_num)) le_rfl)

end Transport.Proofs
end
