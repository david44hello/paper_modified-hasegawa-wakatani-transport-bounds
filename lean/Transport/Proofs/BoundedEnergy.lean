/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Decay
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Transport.Proofs.ChannelLift
import Mathlib.Analysis.Real.Pi.Bounds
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
open Layers

variable {f g h : Field} {c : Params} {t : ℝ} {u : Fields}

variable {δ : ℝ}

/-- A scalar dissipative estimate with constant forcing on the half-line. -/
theorem bounded_of_rate {F H : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hc : ContinuousOn F (Ici 0)) (hd : ∀ t > 0, HasDerivAt F (H t) t)
    (hr : ∀ t > 0, H t + a * F t ≤ b) :
    ∃ M : ℝ, ∀ t ≥ 0, F t ≤ M := by
  let G := fun t => F t - b/a
  have hg : ContinuousOn G (Ici 0) := hc.sub continuousOn_const
  have h := exponential_of_rate (H := H) (γ := a) hg (fun t ht => (hd t ht).sub_const _) (by
    intro t ht
    unfold G
    rw [mul_sub,mul_div_cancel₀ _ ha.ne']
    linarith only [hr t ht])
  refine ⟨|G 0| + b/a, fun t ht => ?_⟩
  have he : Real.exp (-a*t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) ht)
  have hle : G t ≤ |G 0| := (h t ht).trans (by
    simpa only [mul_one] using mul_le_mul (le_abs_self (G 0)) he
      (Real.exp_pos _).le (abs_nonneg _))
  exact sub_le_iff_le_add.mp hle

def adjusted (c : Params) (u : Fields) (δ t : ℝ) := energy c u t - moment c δ u.n t

def adjustedRate (c : Params) (u : Fields) (δ t : ℝ) :=
  -c.D*gradSq c u.n t - c.μ*normSq c u.ζ t +
    (mean c (u.n*force c u) t - mean c (u.φ*force c u) t) +
    wallWork c u δ t/2 - c.D*(c.G/(2*δ))*walls c δ (dx u.n) t

lemma adjusted_deriv (hu : Solution c u .stressFree) (h : layer δ) (ht : 0 < t) :
    HasDerivAt (adjusted c u δ) (adjustedRate c u δ t) t := by
  convert! (energy_deriv hu ht).sub (density_moment h hu ht) using 1
  unfold adjustedRate
  ring

lemma adjusted_comparison (hu : Solution c u .stressFree) (h : layer δ) (ht : 0 ≤ t) :
    energy c u t ≤ 2*(adjusted c u δ t+c.G^2) ∧
      adjusted c u δ t ≤ 3/2*energy c u t + c.G^2 := by
  have hp := moment_endpoint hu h ht 1 (by norm_num)
  have hm := moment_endpoint hu h ht (-1) (by norm_num)
  have he : weighted c u 1 t = energy c u t := by simp [weighted,energy]
  unfold adjusted
  constructor <;> linarith only [hp,hm,he]

lemma layer_dissipation (hu : Solution c u .stressFree) (h : layer δ) (ht : 0 ≤ t)
    (hb : c.G*δ/π^2 ≤ min c.D c.μ) :
    wallWork c u δ t ≤ c.μ*normSq c u.ζ t + c.D*radialCost c u δ t := by
  have hg := c.drop_pos
  have hd := h.1
  have hp := Real.pi_pos
  have hc : 0 ≤ radialCost c u δ t := by
    have h0 := wall_pair hu h ht 0
    simp only [mul_zero, zero_mul, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add] at h0
    exact nonneg_of_mul_nonneg_right h0 (by positivity)
  have h1 := wall_pair hu h ht 1
  have h2 := mul_le_mul_of_nonneg_right (hb.trans (min_le_right _ _)) (normSq_nonneg c u.ζ t)
  have h3 := mul_le_mul_of_nonneg_right (hb.trans (min_le_left _ _)) hc
  rw [show 2*c.G*δ/π^2 = 2*(c.G*δ/π^2) by ring] at h1
  linarith only [h1,h2,h3]

lemma adjusted_estimate (hu : Solution c u .stressFree) (h : layer δ) (ht : 0 < t)
    (hb : c.G*δ/π^2 ≤ min c.D c.μ) :
    adjustedRate c u δ t + min c.D c.μ * π^2 * energy c u t ≤
      c.D*(c.G^2*(1/(2*δ)-1))/2 := by
  have hD := c.diff_pos
  have hμ := c.visc_pos
  have hv := mul_le_mul_of_nonneg_right (min_le_left c.D c.μ) (gradSq_nonneg c u.n t)
  have hz := mul_le_mul_of_nonneg_right (min_le_right c.D c.μ) (normSq_nonneg c u.ζ t)
  have hm := mul_le_mul_of_nonneg_left (energy_coercive hu ht.le)
    (show 0 ≤ min c.D c.μ by positivity)
  have hw := layer_dissipation hu h ht.le hb
  have hk := mul_nonneg hD.le (normSq_nonneg c (dy u.n) t)
  rw [radialCost] at hw
  rw [adjustedRate,show c.G/(2*δ) = c.G/δ/2 by ring]
  simp only [gradSq,Pi.add_apply] at hv hm ⊢
  linarith only [hm,hv,hz,hw,hk,dissipation_nonneg hu ht]

theorem uniform_energy (hu : Solution c u .stressFree) :
    ∃ B : ℝ, ∀ t ≥ 0, energy c u t ≤ B := by
  have hD := c.diff_pos
  have hμ := c.visc_pos
  have hG := c.drop_pos
  let m := min c.D c.μ
  have hm : 0 < m := by unfold m; positivity
  let δ := min (1/2) ((m*π^2)/c.G)
  have h : layer δ := ⟨by unfold δ; positivity,min_le_left _ _⟩
  have hb : c.G*δ/π^2 ≤ m := (div_le_iff₀ (by positivity)).mpr
    ((le_div_iff₀' hG).mp (min_le_right _ _))
  let a := (2/3)*m*π^2
  have ha : 0 < a := by unfold a; positivity
  have hc : ContinuousOn (adjusted c u δ) (Ici 0) :=
    (energy_cont hu).sub (moment_cont c δ hu.density_smooth)
  have hr (t : ℝ) (ht : 0 < t) :
      adjustedRate c u δ t + a*adjusted c u δ t ≤ c.D*(c.G^2*(1/(2*δ)-1))/2+a*c.G^2 := by
    have hh := mul_le_mul_of_nonneg_left (adjusted_comparison hu h ht.le).2 ha.le
    unfold a m at hh ⊢
    linarith only [hh,adjusted_estimate hu h ht hb]
  obtain ⟨A,hA⟩ := bounded_of_rate ha hc (fun _ ht => adjusted_deriv hu h ht) hr
  exact ⟨2*(A+c.G^2),fun t ht => (adjusted_comparison hu h ht).1.trans
    (mul_le_mul_of_nonneg_left (add_le_add_left (hA t ht) _) (by norm_num))⟩

end Transport.Proofs
