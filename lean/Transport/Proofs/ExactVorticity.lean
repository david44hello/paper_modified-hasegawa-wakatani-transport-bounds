/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ExactEnergy
import Transport.Proofs.PerturbationEnergy
import Transport.Proofs.RadialVariance
import Transport.Proofs.ThinPrice
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Transport.Proofs

theorem pv_equal (c : Params) (u : Fields) (hu : Solution c u .stressFree) (he : c.μ = c.D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T > 0,
      avg (normSq c (fluct c (u.pv c))) T ≤ c.G^2/4 + C/T := by
  obtain ⟨C,hC,h⟩ := weighted_variance c u hu he _ Kinetic.plain
  refine ⟨C,hC,fun T hT => le_trans (le_of_eq ?_) (h T hT)⟩
  unfold avg
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le hT.le
  intro t ht
  apply mean_congr
  intro x hx y
  have hz : smooth u.ζ := hu.potential_smooth.lap
  have hh := Ioo_subset_Icc_self hx
  simp only [radialWeight,Pi.mul_apply,one_mul,fluctuating_pv hu ht.1.le hh,
    fluct_sub_eq c hz.cont hu.density_smooth.cont ht.1.le hh]

theorem pv_mismatch (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (T : ℝ) (hT : 0 < T) :
    0 ≤ c.G*avg (flux c u) T + energy c u 0/T ∧
    √(avg (normSq c (fluct c (u.pv c))) T) ≤
      c.G/2 + c.d*√((c.G*avg (flux c u) T + energy c u 0/T)/c.D) +
        √(normSq c (u.pv c) 0/T/c.μ)/c.κ := by
  have h := (perturbation_window c u hu T hT).2
  have hd := c.diff_pos
  refine ⟨(mul_nonneg hd.le (avg_nonneg (gradSq_nonneg c u.n) hT)).trans h,?_⟩
  have hq := Skew.q_ceiling hu hT
  rw [Skew.q_norm hu hT] at hq
  apply hq.trans
  have hδ : 0 ≤ c.d := by have := c.visc_pos; unfold Params.d Params.κ; positivity
  have hv : gradRms c u.n T ≤ √((c.G*avg (flux c u) T + energy c u 0/T)/c.D) := by
    apply Real.le_sqrt_of_sq_le
    rw [gradRms_sq _ _ hT,le_div_iff₀' hd]
    exact h
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv hδ)) le_rfl

theorem vorticity_rate (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => normSq c u.ζ s / 2)
      (-c.μ*gradSq c u.ζ t - c.α*projectedGrad c u.φ t -
        c.α*mean c (fluct c u.n * fluct c u.ζ) t) t := by
  convert! (enstrophy_rate hu ht).div_const 2 using 1
  rw [Master.force_vorticity hu ht]
  ring

theorem vorticity_window (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (T : ℝ) (hT : 0 < T) :
    c.μ*avg (gradSq c u.ζ) T + c.α*avg (normSq c (fluct c u.ζ)) T +
      c.α*avg (projectedGrad c u.φ) T =
      c.α*avg (mean c (fluct c (u.pv c) * fluct c u.ζ)) T +
        (normSq c u.ζ 0-normSq c u.ζ T)/(2*T) := by
  have hz : smooth u.ζ := hu.potential_smooth.lap
  have hd := (grad_cont hz c).const_mul (-c.μ)
  have hp := (Master.projected_cont hu.potential_smooth c).const_mul c.α
  have hr := fluct_regular hz.cont c
  have hn := fluct_regular hu.density_smooth.cont c
  have hf := (regular_mean_cont (hn.prod hr) c).const_mul c.α
  have hi := integrate_rate ((norm_cont hz c).div_const 2) ((hd.sub hp).sub hf)
    (vorticity_rate c u hu) hT
  rw [avg_sub_fn (hd.sub hp) hf hT,avg_sub_fn hd hp hT,avg_mul,avg_mul,avg_mul] at hi
  have he : avg (mean c (fluct c (u.pv c) * fluct c u.ζ)) T =
      corr c (fluct c u.ζ) (fluct c u.ζ) T - corr c (fluct c u.n) (fluct c u.ζ) T := by
    rw [← corr_sub c hr hn hr hT]
    unfold corr avg
    congr 1
    apply intervalIntegral.integral_congr_Ioo_of_le hT.le
    intro s hs
    apply mean_congr
    intro x hx y
    simp only [Pi.mul_apply,Pi.sub_apply,fluctuating_pv hu hs.1.le (Ioo_subset_Icc_self hx)]
  rw [he,show (normSq c u.ζ 0-normSq c u.ζ T)/(2*T) =
    -((normSq c u.ζ T/2 - normSq c u.ζ 0/2)/T) by ring]
  unfold normSq at hi ⊢
  unfold corr
  linarith only [hi]

theorem vorticity_bounds (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (ha : 0 < c.α) (T : ℝ) (hT : 0 < T) :
    let Q := avg (normSq c (fluct c (u.pv c))) T
    avg (normSq c (fluct c u.ζ)) T ≤ Q + normSq c u.ζ 0/(c.α*T) ∧
    c.μ*avg (gradSq c u.ζ) T ≤ c.α/4*Q + normSq c u.ζ 0/(2*T) := by
  let q := rms c (fluct c (u.pv c)) T
  let z := rms c (fluct c u.ζ) T
  let p := gradRms c u.ζ T
  have hi : c.μ*p^2 + c.α*z^2 ≤ c.α*q*z + normSq c u.ζ 0/2/T := enstrophy_window hu hT
  have hn : 0 ≤ c.μ*p^2 := mul_nonneg c.visc_pos.le (sq_nonneg _)
  have hq : q^2 = avg (normSq c (fluct c (u.pv c))) T := rms_sq c _ hT
  have hz : z^2 = avg (normSq c (fluct c u.ζ)) T := rms_sq c _ hT
  have hp : p^2 = avg (gradSq c u.ζ) T := gradRms_sq c _ hT
  intro Q
  unfold Q
  rw [← hq,← hz,← hp]
  constructor
  · apply le_of_mul_le_mul_left _ ha
    rw [mul_add,show c.α * (normSq c u.ζ 0/(c.α*T)) = normSq c u.ζ 0/T by field_simp]
    rw [show normSq c u.ζ 0/2/T = normSq c u.ζ 0/T/2 by ring] at hi
    linarith only [hi,hn,mul_nonneg ha.le (sq_nonneg (q-z))]
  · rw [show normSq c u.ζ 0/(2*T) = normSq c u.ζ 0/2/T by ring]
    linarith only [hi,mul_nonneg ha.le (sq_nonneg (z-q/2))]

theorem uncoupled_vorticity (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (ha : c.α = 0) :
    (∀ t ≥ 0, √(normSq c u.ζ t) ≤ Real.exp (-c.μ*π^2*t)*√(normSq c u.ζ 0)) ∧
    Tendsto (fun t => √(normSq c u.ζ t)) atTop (𝓝 0) := by
  have hz : smooth u.ζ := hu.potential_smooth.lap
  have hm := c.visc_pos
  have hi : ∀ t ≥ 0, normSq c u.ζ t ≤ normSq c u.ζ 0 * Real.exp (-(2*c.μ*π^2)*t) := by
    apply exponential_of_rate (H := fun t => 2*(mean c (u.ζ*force c u) t - c.μ*gradSq c u.ζ t))
      (norm_cont hz c) (fun _ ht => enstrophy_rate hu ht)
    intro t ht
    rw [Master.force_vorticity hu ht,ha]
    linarith only [mul_le_mul_of_nonneg_left (poincare hz (zeta_zero hu) c ht.le) hm.le]
  have hb (t : ℝ) (ht : 0 ≤ t) :
      √(normSq c u.ζ t) ≤ Real.exp (-c.μ*π^2*t)*√(normSq c u.ζ 0) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (normSq_nonneg _ _ _),mul_pow,Real.sq_sqrt (normSq_nonneg _ _ _),
      ← Real.exp_nat_mul, mul_comm]
    push_cast
    convert! hi t ht using 2
    ring_nf
  refine ⟨hb,?_⟩
  have hc : Tendsto (fun t : ℝ => (c.μ*π^2)*t) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hc).mul_const (√(normSq c u.ζ 0))
  rw [zero_mul] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall (fun _ => sqrt_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simpa only [Function.comp_apply,neg_mul] using! hb t ht

end Transport.Proofs
end
