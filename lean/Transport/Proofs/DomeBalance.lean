/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.DomeCoercivity
public import Transport.Proofs.SkewCoordinates
public import Transport.Proofs.ExactEnergy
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
namespace Comparison
open Neutral Stability

variable {c : Params} {r s t k R h ε : ℝ} {j m : ℕ}

open Channel Master FourierForm SpectralFlux SkewFlux
open scoped ComplexConjugate
variable {u : Fields}

lemma spectral_eq (c : Params) (z : SkewFlux.Index) : eigenvalue c z = eigen c z := by
  simp [eigenvalue,eigen,spectrum,waveNumber,signedWave]

private lemma flux_identity (s k : ℝ) (hs : 0 < s) (n φ : ℂ) :
    -dot n (((k:ℂ)*Complex.I)*φ) =
      -k/(1+s) * (star (n-φ)*(-(s:ℂ)*φ-n)).im := by
  simp [dot, Complex.mul_im, Complex.mul_re]
  field_simp
  ring

lemma flux_series (hu : Solution c u .stressFree) (ht : 0 < t) :
    HasSum (fun z : SkewFlux.Index =>
      -waveNumber c z.1 / (1+eigenvalue c z) *
      (star (coeff c (Lifted.w c u) t z)*coeff c (SkewFlux.q c u) t z).im)
      (flux c u t) := by
  have hu' := test_of_spatial (c := c) (u := u)
    ⟨hu.potential_smooth,hu.density_smooth,hu.periodic,hu.boundary⟩
  refine (sum_injection hu ht.le).congr_fun fun z => ?_
  rw [q_mode hu' ht.le,w_mode hu' ht.le]
  by_cases hm : z.1 = 0
  · rw [(anti_zonal hu ht hm 1).1]
    simp [hm]
  simp only [hm,↓reduceIte,spectral_eq]
  have hz : mode c u.ζ t z = -(eigen c z:ℂ)*mode c u.φ t z :=
    sine_lap hu ht.le hm z.2
  rw [injection,mode_dy hu.potential_smooth hu.periodicφ ht.le,hz]
  symm
  exact flux_identity _ _ (Channel.eigen_pos c z) _ _

def projectedLoss (c : Params) (u : Fields) (r t : ℝ) :=
  (1-r)*(c.D*projectedGrad c u.n t + c.D*normSq c (fluct c u.ζ) t +
    c.α*normSq c (Lifted.w c u) t) + r*c.D*projectedGrad c (u.ζ-u.n) t

lemma loss_series (hu : Test c u) (ht : 0 ≤ t) (r : ℝ) :
    HasSum (Dome.loss c u r t) (projectedLoss c u r t) := by
  have hn := gradient_exact hu.n hu.wn hu.pn ht
  have hq := gradient_exact hu.q hu.wq hu.pq ht
  have hz := regular_norm_sum (fluct_regular hu.z.cont c) (fluct_base c hu.wz ht) c ht
  have hw : baseZero (Lifted.w c u) t := fun y => by
    simp [Lifted.w,fluct_base c hu.wn ht y,fluct_base c hu.wp ht y]
  have hW : HasSum (fun z => ‖coeff c (Lifted.w c u) t z‖^2) (normSq c (Lifted.w c u) t) := by
    simp_rw [coeff_mode (w_regular hu) hw c ht]
    exact regular_norm_sum (w_regular hu) hw c ht
  have h := ((((hn.mul_left c.D).add (hz.mul_left c.D)).add
    (hW.mul_left c.α)).mul_left (1-r)).add (hq.mul_left (r*c.D))
  refine h.congr_fun fun z => ?_
  simp only [Dome.loss, Channel.loss, fluct_mode hu.z hu.pp.lap ht,
    mode_sub hu.z hu.n hu.wz hu.wn c ht, q_mode hu ht,w_mode hu ht,spectral_eq]
  by_cases hm : z.1 = 0
  · simp [hm,Dome.diagonal]
  have he : mode c u.ζ t z = -(eigen c z:ℂ)*mode c u.φ t z :=
    spatial_lap (u := u) hu.p hu.pp hu.wp hu.wz ht hm z.2
  simp only [hm,↓reduceIte, he]
  rw [(dome_coordinates c r _ (Channel.eigen_pos c z) (mode c u.n t z) (mode c u.φ t z)).2.2.1]
  rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

lemma zonal_nonnegative (hu : Test c u) (ht : 0 ≤ t) (hr : r ∈ Ioo (0:ℝ) 1) :
    0 ≤ Dome.zonalLoss c u r t := by
  exact add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hr.2.le) c.diff_pos.le)
    (add_nonneg (sub_nonneg.mpr (grad_project hu.n c ht))
      (sub_nonneg.mpr (projected_le c hu.z.cont ht))))
    (mul_nonneg (mul_nonneg hr.1.le c.diff_pos.le) (sub_nonneg.mpr (grad_project hu.q c ht)))

end Comparison
open Comparison Channel

theorem dome_balance (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (t : ℝ) (ht : 0 < t) :
    HasSum (fun z : SkewFlux.Index =>
      -SkewFlux.waveNumber c z.1 / (1+SkewFlux.eigenvalue c z) *
      (star (SkewFlux.coeff c (Lifted.w c u) t z)*SkewFlux.coeff c (SkewFlux.q c u) t z).im)
      (flux c u t) ∧
    0 ≤ Dome.zonalLoss c u r t ∧ Summable (Dome.loss c u r t) ∧
    HasDerivAt (Dome.coupled c u r)
      (c.G*flux c u t - (∑' z, Dome.loss c u r t z) - Dome.zonalLoss c u r t) t := by
  have hx := Master.test_of_spatial (c := c) (u := u)
    ⟨hu.potential_smooth,hu.density_smooth,hu.periodic,hu.boundary⟩
  have hi := loss_series hx ht.le r
  refine ⟨flux_series hu ht, zonal_nonnegative hx ht.le hr, hi.summable, ?_⟩
  have hw := Master.force_kinetic hu ht 1
  rw [one_mul,one_smul] at hw
  rw [hi.tsum_eq]
  change HasDerivAt (coupledEnergy c u r) _ t
  convert coupled_deriv hu he ht r using 1
  unfold projectedLoss Dome.zonalLoss coupledRate coupledLoss disturbance work
  rw [he, one_pow, one_mul, hw]
  unfold Lifted.w normSq
  ring

theorem dome_rate (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1)
    (hG : c.G < Neutral.energy c r) (t : ℝ) (ht : 0 < t) :
    deriv (Dome.coupled c u r) t ≤
      -2*c.D*π^2*(1-c.G/Neutral.energy c r)*Dome.coupled c u r t := by
  let ρ := c.G/Neutral.energy c r
  have hp := c.drop_pos.trans hG
  have hr0 : 0 < ρ := div_pos c.drop_pos hp
  have hr1 : ρ < 1 := (div_lt_one hp).mpr hG
  have hd (p : Index) (hm : p.1 ≠ 0) :
      c.G^2*signedWave c p.1^2 ≤ ρ^2*(4*dissDet c.D c.α r (eigen c p)) := by
    have hle : c.G ≤ ρ * modeNL c r (eigen c p) |signedWave c p.1| := by
      refine le_trans (le_of_eq (div_mul_cancel₀ c.G hp.ne').symm) ?_
      exact mul_le_mul_of_nonneg_left (Channel.threshold_le c r p hm) hr0.le
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ c.drop_pos.le hle 2)
      (sq_nonneg (signedWave c p.1))
    rw [determinant_threshold c he ha _ _ _ hr (eigen_pos c p) (abs_pos.mpr (wave_ne c hm)), sq_abs]
    linarith only [hh]
  have h₁ := nl_rate hu he ha ht hr ⟨hr0.le,hr1⟩ hd
  have h₂ := mul_le_mul_of_nonneg_left (coupled_coercive hu he ht.le hr) (sub_nonneg.mpr hr1.le)
  change deriv (coupledEnergy c u r) t ≤ -2*c.D*π^2*(1-ρ)*coupledEnergy c u r t
  rw [(coupled_deriv hu he ht r).deriv]
  linarith only [h₁,h₂]

end Transport.Proofs
end
