/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.TimeMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped ContDiff Topology
namespace Transport

namespace Proofs

variable {c : Params} {t : ℝ} {f g h : Field} {u : Fields} {wall : Wall}

def work (c : Params) (u : Fields) (r t : ℝ) :=
  r^2 * mean c (u.n*force c u) t - mean c (u.φ*force c u) t

def charge (c : Params) (r : ℝ) := if r = 1 then 0 else c.α*(1+r^2)/π^3

lemma charge_nonneg (c : Params) (r : ℝ) : 0 ≤ charge c r := by
  have ha := c.coupling_nonneg
  unfold charge; split <;> positivity

private theorem work_aux (a r N A R X Y : ℝ) (ha : 0 ≤ a) (hr : r ≤ 1)
    (hr' : 0 < r) (hn : 0 ≤ N) (hA : 0 ≤ A) (hR : 0 ≤ R) (h : X ≤ Y)
    (he : R = a*(Y-X)) (hx : X^2 ≤ N*R) (hy : Y^2 ≤ A*R) :
    r^2*X-Y ≤ a*(1+r^2)*(√N*√A) := by
  rcases le_total 0 Y with hY|hY
  · have h1 : r^2 * X ≤ Y := by
      calc
        _ ≤ r^2*Y := mul_le_mul_of_nonneg_left h (sq_nonneg _)
        _ ≤ Y := mul_le_of_le_one_left hY (pow_le_one₀ hr'.le hr)
    exact (sub_nonpos.mpr h1).trans (by positivity)
  have hX : -X ≤ √N * √R := by
    rw [← Real.sqrt_mul hn]
    exact Real.le_sqrt_of_sq_le (by rwa [neg_sq])
  have hsr : √R ≤ a * √N := by
    rcases (Real.sqrt_nonneg R).eq_or_lt with hz|hz
    · rw [← hz]; positivity
    apply le_of_mul_le_mul_right _ hz
    rw [← sq, Real.sq_sqrt hR, mul_assoc]
    exact he.le.trans (mul_le_mul_of_nonneg_left (by linarith only [hY,hX]) ha)
  have hY' : -Y ≤ √A * √R := by
    rw [← Real.sqrt_mul hA]
    exact Real.le_sqrt_of_sq_le (by rwa [neg_sq])
  calc
    _ ≤ -Y := by linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) (h.trans hY)]
    _ ≤ √A*(a*√N) := hY'.trans (mul_le_mul_of_nonneg_left hsr (by positivity))
    _ = a*1*(√N*√A) := by ring
    _ ≤ _ := by gcongr; linarith [sq_nonneg r]

theorem work_le (hu : Solution c u wall) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (ht : 0 < t) :
    work c u r t ≤ charge c r * mixed c u t := by
  have h := dissipation_nonneg hu ht
  unfold work charge
  split
  · subst r; simpa using h
  have ha := c.coupling_nonneg
  refine (work_aux _ _ _ _ _ _ _ ha hr1 hr (normSq_nonneg _ _ _)
    (normSq_nonneg _ _ _) (normSq_nonneg _ _ _) h (projection hu ht)
    (mean_cs hu.density_smooth (force_smooth hu) c ht.le)
    (mean_cs hu.potential_smooth (force_smooth hu) c ht.le)).trans ?_
  unfold mixed
  rw [div_eq_mul_one_div (c.α * _), mul_assoc (c.α * (1+r^2))]
  exact mul_le_mul_of_nonneg_left (moments_pointwise hu ht.le) (by positivity)

def weighted (c : Params) (u : Fields) (r t : ℝ) :=
  (r^2*normSq c u.n t + gradSq c u.φ t)/2

def rate (c : Params) (u : Fields) (r t : ℝ) :=
  r^2*c.G*flux c u t - c.D*r^2*gradSq c u.n t - c.μ*normSq c u.ζ t + work c u r t

theorem weighted_nonneg (c : Params) (u : Fields) (r t : ℝ) : 0 ≤ weighted c u r t :=
  div_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (normSq_nonneg _ _ _))
    (gradSq_nonneg _ _ _)) (by norm_num)

theorem weighted_deriv (hu : Solution c u wall) (r : ℝ) (ht : 0 < t) :
    HasDerivAt (weighted c u r) (rate c u r t) t := by
  have hd := (((norm_deriv hu.density_smooth c ht).const_mul (r^2)).add
    (grad_deriv hu.potential_smooth hu.periodicφ hu.zeroφ ht)).div_const 2
  convert! hd using 1
  change _ = (r^2 * (2 * mean c (u.n*dt u.n) t) + -(2*mean c (u.φ*dt u.ζ) t))/2
  rw [density_balance hu ht, kinetic_balance hu ht, rate,work]
  ring

theorem work_cont (hu : Solution c u wall) (r : ℝ) :
    ContinuousOn (work c u r) (Ici 0) :=
  (((hu.density_smooth.mul (force_smooth hu)).mean_cont c).const_mul (r^2)).sub
    ((hu.potential_smooth.mul (force_smooth hu)).mean_cont c)

theorem weighted_cont (hu : Solution c u wall) (r : ℝ) :
    ContinuousOn (weighted c u r) (Ici 0) :=
  (((norm_cont hu.density_smooth c).const_mul (r^2)).add
    (grad_cont hu.potential_smooth c)).div_const _

theorem averaged_balance (hu : Solution c u wall) (r : ℝ) {T : ℝ} (hT : 0 < T) :
    c.D*r^2 * avg (gradSq c u.n) T + c.μ * avg (normSq c u.ζ) T =
      r^2*c.G * avg (flux c u) T + avg (work c u r) T +
      (weighted c u r 0 - weighted c u r T)/T := by
  have hF := (flux_cont hu).const_mul (r^2*c.G)
  have hV := (grad_cont hu.density_smooth c).const_mul (c.D*r^2)
  have hZ : ContinuousOn (fun s => c.μ*normSq c u.ζ s) (Ici 0) :=
    (norm_cont hu.potential_smooth.lap c).const_mul _
  have hFV : ContinuousOn (fun s => r^2*c.G*flux c u s - c.D*r^2*gradSq c u.n s) (Ici 0) :=
    hF.sub hV
  have hFVZ : ContinuousOn (fun s => r^2*c.G*flux c u s - c.D*r^2*gradSq c u.n s -
      c.μ*normSq c u.ζ s) (Ici 0) := hFV.sub hZ
  have hR : ContinuousOn (rate c u r) (Ici 0) := hFVZ.add (work_cont hu r)
  have h : avg (rate c u r) T = (weighted c u r T - weighted c u r 0)/T := by
    rw [avg,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
      ((weighted_cont hu r).mono Icc_subset_Ici_self)
      (fun _ hx => weighted_deriv hu r hx.1) (time_int hR hT)]
  unfold rate at h
  rw [avg_add hFVZ (work_cont hu r) hT, avg_sub hFV hZ hT, avg_sub hF hV hT,
    avg_mul, avg_mul, avg_mul, sub_div] at h
  rw [sub_div]
  linarith only [h]

theorem weighted_bound (hu : Solution c u wall) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {T : ℝ} (hT : 0 < T) :
    c.D*r^2 * avg (gradSq c u.n) T + c.μ * avg (normSq c u.ζ) T ≤
      r^2*c.G * avg (flux c u) T +
        charge c r * (√(avg (gradSq c u.n) T)*√(avg (normSq c u.ζ) T)) + weighted c u r 0/T := by
  rw [averaged_balance hu r hT]
  have h := avg_mono (work_cont hu r) ((mixed_cont hu).const_mul (charge c r))
    (fun _ ht => work_le hu hr hr1 ht) hT
  rw [avg_mul] at h
  exact add_le_add
    (add_le_add le_rfl (h.trans (mul_le_mul_of_nonneg_left (avg_mixed hu hT) (charge_nonneg _ _))))
    (div_le_div_of_nonneg_right (sub_le_self _ (weighted_nonneg _ _ _ _)) hT.le)

theorem energy_data (hu : Solution c u wall) : EnergyData c (avg (flux c u)) := by
  intro r hr hr1
  refine ⟨weighted c u r 0, weighted_nonneg _ _ _ _, fun T hT =>
    ⟨√(avg (gradSq c u.n) T), √(avg (normSq c u.ζ) T),
    Real.sqrt_nonneg _,Real.sqrt_nonneg _, avg_flux_bound hu hT, ?_⟩⟩
  rw [Real.sq_sqrt (avg_nonneg (gradSq_nonneg _ _) hT),
    Real.sq_sqrt (avg_nonneg (normSq_nonneg _ _) hT)]
  simpa only [charge, ite_mul,zero_mul, mul_assoc] using weighted_bound hu hr hr1 hT

theorem channel_energy (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (_he : c.μ = c.D) (_ha : 0 < c.α) : EnergyData c (avg (flux c u)) := by
  exact energy_data hu

end Proofs
end Transport
