/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.PerturbationPV
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Transport.Proofs.NonlinearThreshold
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
namespace Transport.Proofs
open Channel

variable {f g h : Field} {c : Params} {t : ℝ} {u : Fields}

variable {r ρ : ℝ}

def coupledLoss (c : Params) (u : Fields) (r t : ℝ) :=
  (1-r)*(c.D*gradSq c u.n t + c.μ*normSq c u.ζ t) +
    r*c.D*gradSq c (disturbance u) t

def coupledEnergy (c : Params) (u : Fields) (r t : ℝ) :=
  (1-r)*energy c u t + r/2 * normSq c (disturbance u) t

def coupledRate (c : Params) (u : Fields) (r t : ℝ) :=
  c.G * flux c u t + (1-r)*work c u 1 t - coupledLoss c u r t

private lemma nl_one (hu : Solution c u .stressFree) (he : c.μ = c.D)
    (ha : 0 < c.α) (ht : 0 < t) (hr : r ∈ Ioo (0:ℝ) 1) (hρ : 0 ≤ ρ)
    (hd : ∀ p : Index, p.1 ≠ 0 →
      c.G^2 * signedWave c p.1 ^ 2 ≤ ρ^2 * (4*dissDet c.D c.α r (eigen c p)))
    (p : Index) :
    c.G*injection c u t p + ρ*(1-r)*transfer c u t (1^2) p ≤
      ρ*((1-r)*(c.D*loss c u.n t p + c.μ*‖mode c u.ζ t p‖^2) +
        r*c.D*loss c (disturbance u) t p) := by
  have hμ := c.visc_pos
  have hr1 := sub_pos.mpr hr.2
  by_cases hm : p.1 = 0
  · obtain ⟨hi,hw⟩ := anti_zonal hu ht hm (1^2)
    rw [hi,hw]
    simp only [loss,hm,↓reduceIte,mul_zero,add_zero,zero_add]
    positivity
  have hz : mode c u.ζ t p =
      -(eigen c p : ℂ) * mode c u.φ t p := sine_lap hu ht.le hm p.2
  have hq : mode c (disturbance u) t p = mode c u.ζ t p - mode c u.n t p :=
    mode_sub hu.potential_smooth.lap hu.density_smooth (zeta_wall hu) hu.zeroN c ht.le p
  rw [injection,transfer,mode_dy hu.potential_smooth hu.periodicφ ht.le,
    mode_force hu ht,he]
  simp only [loss,hm,↓reduceIte,one_pow,one_mul]
  rw [hq,hz]
  exact coupled_mode c.diff_pos ha (eigen_pos c p) hr hρ (hd p hm) _ _

theorem nl_rate (hu : Solution c u .stressFree) (he : c.μ = c.D)
    (ha : 0 < c.α) (ht : 0 < t) (hr : r ∈ Ioo (0:ℝ) 1) (hρ : ρ ∈ Ico (0:ℝ) 1)
    (hd : ∀ p : Index, p.1 ≠ 0 →
      c.G^2 * signedWave c p.1 ^ 2 ≤ ρ^2 * (4*dissDet c.D c.α r (eigen c p))) :
    coupledRate c u r t ≤ -(1-ρ)*coupledLoss c u r t := by
  obtain ⟨N,hN,hn⟩ := mode_gradient hu.density_smooth hu.zeroN hu.periodicN ht.le
  obtain ⟨Q,hQ,hq⟩ := mode_gradient (smooth_disturbance hu) (wall_disturbance hu)
    (periodic_disturbance hu) ht.le
  have hz : HasSum (fun p => ‖mode c u.ζ t p‖^2) (normSq c u.ζ t) :=
    mode_norm hu.potential_smooth.lap (wall_base (zeta_wall hu) ht.le) c ht.le
  have hl := ((sum_injection hu ht.le).mul_left c.G).add
    ((sum_transfer hu ht 1).mul_left (ρ*(1-r)))
  have hh := (((((hn.mul_left c.D).add (hz.mul_left c.μ)).mul_left (1-r)).add
    (hq.mul_left (r*c.D))).mul_left ρ)
  have hf := hasSum_le (nl_one hu he ha ht hr hρ.1 hd) hl hh
  have hD := c.diff_pos
  have hr0 := hr.1
  have hr1 := sub_pos.mpr hr.2
  have hp := hρ.1
  have hb : ρ*((1-r)*(c.D*N+c.μ*normSq c u.ζ t) + r*c.D*Q) ≤
      ρ*coupledLoss c u r t := by
    unfold coupledLoss
    gcongr
  have hw : work c u 1 t ≤ 0 := by simpa [work] using dissipation_nonneg hu ht
  unfold coupledRate
  linarith only [hf.trans hb, mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (sub_nonneg.mpr hρ.2.le) hr1.le) hw]

theorem coupled_deriv (hu : Solution c u .stressFree) (he : c.μ = c.D)
    (ht : 0 < t) (r : ℝ) :
    HasDerivAt (coupledEnergy c u r) (coupledRate c u r t) t := by
  have hd := ((energy_deriv hu ht).const_mul (1-r)).add
    ((norm_deriv (smooth_disturbance hu) c ht).const_mul (r/2))
  convert! hd using 1
  rw [disturbance_balance hu he ht]
  unfold coupledRate coupledLoss work
  ring

theorem coupled_coercive (hu : Solution c u .stressFree) (he : c.μ = c.D)
    (ht : 0 ≤ t) (hr : r ∈ Ioo (0:ℝ) 1) :
    2*c.D*π^2 * coupledEnergy c u r t ≤ coupledLoss c u r t := by
  have h₁ := energy_coercive hu ht
  have h₂ := poincare (smooth_disturbance hu) (wall_disturbance hu) c ht
  unfold coupledEnergy coupledLoss
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left h₁
    (mul_nonneg (sub_nonneg.mpr hr.2.le) c.diff_pos.le),
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg hr.1.le c.diff_pos.le)]

theorem decay_nl (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1)
    (hG : c.G < threshold c (modeNL c r)) : Decay c u := by
  obtain ⟨ρ,hρ,hd⟩ := drive_fraction c he ha hr hG
  have hD := c.diff_pos
  have hmargin := sub_pos.mpr hρ.2
  refine decay_of_lyapunov hu (E := coupledEnergy c u r) (H := coupledRate c u r)
    (sub_pos.mpr hr.2) (γ := (1-ρ)*(2*c.D*π^2)) (by positivity) ?_ ?_
    (fun _ ht => coupled_deriv hu he ht r) ?_
  · exact ((energy_cont hu).const_mul (1-r)).add
      ((norm_cont (smooth_disturbance hu) c).const_mul (r/2))
  · intro t _
    exact le_add_of_nonneg_right
      (mul_nonneg (div_nonneg hr.1.le (by norm_num)) (normSq_nonneg _ _ _))
  · intro t ht
    linarith only [nl_rate hu he ha ht hr hρ hd,
      mul_le_mul_of_nonneg_left (coupled_coercive hu he ht.le hr) hmargin.le]

end Transport.Proofs
