/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SmoothModal
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace Transport.Proofs
namespace ModalTime
open Channel Master FourierForm
open scoped ComplexConjugate

variable {c : Params} {u : Fields} {p : ℝ → ℝ} {t x T β γ : ℝ} {f g : Field} {m : ℤ}

/-- Continuity of fixed-interval integrals with parameters in a closed set.
A single compact neighborhood gives an integrable bound near each parameter. -/
lemma parameter_integral {X E : Type*} [MetricSpace X] [ProperSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {s : Set X} (hs : IsClosed s) {b : ℝ} (F : X × ℝ → E)
    (hf : ContinuousOn F (s ×ˢ Icc 0 b)) :
    ContinuousOn (fun v => ∫ x in Icc 0 b, F (v,x)) s := by
  intro v hv
  let K := s ∩ Metric.closedBall v 1
  have hk : IsCompact K := (isCompact_closedBall v 1).inter_left hs
  have he : ∀ᶠ w in 𝓝[s] v, w ∈ K := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds v zero_lt_one)] with w h h' using ⟨h,h'⟩
  have hsub : K ×ˢ Icc 0 b ⊆ s ×ˢ Icc 0 b := fun _ h => ⟨h.1.1,h.2⟩
  obtain ⟨B,hB⟩ := (hk.prod isCompact_Icc).exists_bound_of_continuousOn (hf.mono hsub)
  apply tendsto_integral_filter_of_dominated_convergence (F := fun w x => F (w,x)) (fun _ => B)
  · filter_upwards [he] with w hw
    have hc : ContinuousOn (fun x => F (w,x)) (Icc 0 b) :=
      hf.comp (continuousOn_const.prodMk continuousOn_id) (fun _ h => ⟨hw.1,h⟩)
    exact hc.integrableOn_Icc.aestronglyMeasurable
  · filter_upwards [he] with w hw
    exact (ae_restrict_mem measurableSet_Icc).mono fun x hx => hB (w,x) ⟨hw,hx⟩
  · exact continuousOn_const.integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hc : ContinuousOn (fun w => F (w,x)) s :=
      hf.comp (continuousOn_id.prodMk continuousOn_const) (fun _ h => ⟨h,hx⟩)
    exact hc v hv

lemma y_time (hf : Regular f) (c : Params) (m : ℤ) :
    ContinuousOn (fun v : ℝ × ℝ => yCoef c f v.1 m v.2) (Ici 0 ×ˢ Icc 0 1) := by
  let F := fun z : (ℝ × ℝ) × ℝ =>
    fourier (-m) (z.2 : AddCircle c.Ly) * (f z.1.1 z.1.2 z.2 : ℂ)
  have h : ContinuousOn F ((Ici 0 ×ˢ Icc 0 1) ×ˢ Icc 0 c.Ly) := by
    have he : Continuous (fun z : (ℝ × ℝ) × ℝ => fourier (-m) (z.2 : AddCircle c.Ly)) :=
      ((map_continuous (fourier (-m))).comp (AddCircle.continuous_mk' _)).comp continuous_snd
    have hc : ContinuousOn (fun z : (ℝ × ℝ) × ℝ => f z.1.1 z.1.2 z.2)
        ((Ici 0 ×ˢ Icc 0 1) ×ˢ Icc 0 c.Ly) :=
      hf.comp (by fun_prop : ContinuousOn (fun z : (ℝ × ℝ) × ℝ => (z.1.1,z.1.2,z.2)) _)
        (fun _ hz => ⟨hz.1.1,hz.1.2,mem_univ _⟩)
    exact he.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn hc)
  refine ((parameter_integral (isClosed_Ici.prod isClosed_Icc) F h).const_mul
    (↑(1/c.Ly):ℂ)).congr ?_
  intro z _
  dsimp only
  rw [yCoef,fourierCoeffOn_eq_integral,sub_zero,Complex.real_smul,integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le c.period_pos.le]
  rfl

lemma moment_time (hf : Regular f) (c : Params) (m : ℤ) :
    ContinuousOn (fun t => moment c f t m) (Ici 0) := by
  have h := parameter_integral isClosed_Ici (fun z : ℝ × ℝ => ‖yCoef c f z.1 m z.2‖^2)
    ((y_time hf c m).norm.pow 2)
  simpa only [moment,mass,intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc] using h

end ModalTime
end Transport.Proofs
end
