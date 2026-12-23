/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.DriveVariance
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
namespace DriveEstimates
open Channel Master

variable {c : Params} {u : Fields} {s k t ρ : ℝ} {j m : ℕ}

lemma low_rate (hc : B2.At c c.G) (hg : c.G ≤ 57/20)
    (hu : Solution c u .stressFree) (ht : 0 < t) :
    coupledRate c u Drive.ratio t + 2*c.D*π^2/500 * coupledEnergy c u Drive.ratio t ≤ 0 := by
  obtain ⟨_,he,hα,_⟩ := Interpolation.parameters hc
  have ha : 0 < c.α := by linarith
  have hr : Drive.ratio ∈ Ioo (0:ℝ) 1 := Interpolation.ratio_range
  have hρ : (499/500:ℝ) ∈ Ico (0:ℝ) 1 := by constructor <;> norm_num
  linarith only [nl_rate hu he ha ht hr hρ (Interpolation.low_determinant hc hg),
    coupled_coercive hu he ht.le hr]

end DriveEstimates
open DriveEstimates Channel Master

theorem drive_low_form (c : Params) (hc : B2.At c c.G) (hg : c.G ≤ 57/20)
    (u : Fields) (hu : SpatialTest c u) (t : ℝ) (ht : 0 ≤ t) :
    let w := c.G/(57/20)
    let D := Drive.dissipation c u t
    let Q := (Drive.blend 0).form (Drive.lower c) u t
    w ∈ Ioc (0:ℝ) 1 ∧ (Drive.flat c).form c u t = (1-w)*D+w*Q ∧
    D/500 ≤ (Drive.flat c).form c u t := by
  intro w D Q
  have hw : w ∈ Ioc (0:ℝ) 1 :=
    ⟨div_pos c.drop_pos (by norm_num),(div_le_one (by norm_num : (0:ℝ)<57/20)).mpr hg⟩
  have heq : Q = D - Drive.total*(57/20)*flux c u t :=
    (drive_lower_identity c hc u hu t ht).2.2.2.2
  have hf : (Drive.flat c).form c u t = (1-w)*D+w*Q := by
    rw [flat_form (test_of_spatial hu) ht,heq]
    unfold D w
    ring
  have hu' := drive_variance_reserve c hc u hu t ht
  have hq : D/500 ≤ Q := hu'.2.1.trans hu'.1
  have hd : 0 ≤ D := by
    have hv := normSq_nonneg c (SkewFlux.q c u) t
    exact le_trans (by positivity) (hu'.2.2.2.1.trans hu'.2.2.1)
  refine ⟨hw,hf,?_⟩
  rw [hf]
  linarith only [mul_nonneg (sub_nonneg.mpr hw.2) hd,mul_le_mul_of_nonneg_left hq hw.1.le]

theorem drive_low_rate (c : Params) (hc : B2.At c c.G) (hg : c.G ≤ 57/20)
    (u : Fields) (hu : Solution c u .stressFree) :
    let V := Dome.coupled c u Drive.ratio
    let a := 2*c.D*π^2/500
    (∀ t > 0, deriv V t ≤ -a*V t) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ 0, |flux c u t| ≤ M*Real.exp (-a*t)) ∧
    Tendsto (c.nu (avg (flux c u))) atTop (𝓝 1) := by
  intro V a
  have he := (Interpolation.parameters hc).2.1
  have hr : Drive.ratio ∈ Ioo (0:ℝ) 1 := Interpolation.ratio_range
  have hp := sub_pos.mpr hr.2
  have hb (t : ℝ) : (1-Drive.ratio)*energy c u t ≤ V t :=
    le_add_of_nonneg_right (mul_nonneg (div_nonneg hr.1.le (by norm_num)) (normSq_nonneg _ _ _))
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt V (coupledRate c u Drive.ratio t) t :=
    coupled_deriv hu he ht _
  have hx (t : ℝ) (ht : 0 < t) : coupledRate c u Drive.ratio t + a*V t ≤ 0 :=
    low_rate hc hg hu ht
  have hv : ContinuousOn V (Ici 0) :=
    ((energy_cont hu).const_mul (1-Drive.ratio)).add
      ((norm_cont (smooth_disturbance hu) c).const_mul (Drive.ratio/2))
  have hp' := (mul_nonneg hp.le (energy_nonneg c u 0)).trans (hb 0)
  refine ⟨fun t ht => ?_, ⟨V 0/(1-Drive.ratio),div_nonneg hp' hp.le,fun t ht => ?_⟩,
    (Interpolation.low_decay hc hg hu).1.2⟩
  · rw [(hd t ht).deriv]
    linarith only [hx t ht]
  · refine (abs_flux_le_energy hu ht).trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀' hp]
    exact (hb t).trans (exponential_of_rate hv hd hx t ht)

end Transport.Proofs
end
