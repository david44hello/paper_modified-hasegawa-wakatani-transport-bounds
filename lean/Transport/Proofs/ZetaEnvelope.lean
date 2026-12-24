/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ShiftedEnergy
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



namespace EnergyEnvelope
open MeasureTheory

lemma mixed (c : Params) {f g : Field} (hf : Regular f) (hg : Regular g)
    {t a : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (b : ℝ) :
    b*mean c (f*g) t ≤ a/2*normSq c f t + b^2/(2*a)*normSq c g t := by
  let F := (a^2) • (f*f)
  let R := (2*a*b) • (f*g)
  let G := (b^2) • (g*g)
  have hF : Regular F := (hf.prod hf).scale _
  have hR : Regular R := (hf.prod hg).scale _
  have hG : Regular G := (hg.prod hg).scale _
  have h : 0 ≤ mean c (F-R+G) t := by
    apply mean_nonneg
    intro x _ y
    simp only [F,R,G,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
    linarith only [sq_nonneg (a*f t x y-b*g t x y)]
  rw [regular_add (hF.diff hR) hG c ht,regular_sub hF hR c ht] at h
  unfold F R G at h
  rw [mean_smul,mean_smul,mean_smul] at h
  unfold normSq
  field_simp
  linarith only [h]

end EnergyEnvelope

theorem enstrophy_young (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 ≤ t) :
    π^2*normSq c u.ζ t ≤ gradSq c u.ζ t ∧
    c.α*|mean c (fluct c u.ζ*fluct c u.n) t| ≤
      c.μ*π^2/2*normSq c u.ζ t + c.α^2/(2*c.μ*π^2)*normSq c u.n t := by
  have hz : smooth u.ζ := hu.potential_smooth.lap
  have hr := fluct_regular hz.cont c
  have hn := fluct_regular hu.density_smooth.cont c
  let a := c.μ*π^2
  have ha : 0 < a := mul_pos c.visc_pos (by positivity)
  have hb : c.α*|mean c (fluct c u.ζ*fluct c u.n) t| ≤
      a/2*normSq c (fluct c u.ζ) t + c.α^2/(2*a)*normSq c (fluct c u.n) t := by
    rcases le_total 0 (mean c (fluct c u.ζ*fluct c u.n) t) with h|h
    · rw [abs_of_nonneg h]
      exact EnergyEnvelope.mixed c hr hn ht ha c.α
    · rw [abs_of_nonpos h,mul_neg,← neg_mul]
      simpa only [neg_sq] using EnergyEnvelope.mixed c hr hn ht ha (-c.α)
  refine ⟨poincare hz (zeta_zero hu) c ht, hb.trans ?_⟩
  rw [mul_assoc 2 c.μ]
  exact add_le_add (mul_le_mul_of_nonneg_left (projected_le c hz.cont ht) (by positivity))
    (mul_le_mul_of_nonneg_left (projected_le c hu.density_smooth.cont ht) (by positivity))

theorem enstrophy_gronwall (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (M : ℝ) (hM : ∀ t ≥ 0, energy c u t ≤ M) :
    let a := c.μ*π^2
    let B := 2*c.α^2*M/a^2
    ∀ t ≥ 0, normSq c u.ζ t ≤ B + (normSq c u.ζ 0-B)*Real.exp (-a*t) := by
  intro a B t ht
  have hm := c.visc_pos
  have ha : 0 < a := mul_pos hm (by positivity)
  have hn := c.coupling_nonneg
  have hz : smooth u.ζ := hu.potential_smooth.lap
  have hd (s : ℝ) (hs : 0 < s) := enstrophy_rate hu hs
  refine EnergyEnvelope.forced (norm_cont hz c) (fun s hs => (hd s hs).differentiableAt)
    ?_ t ht
  intro s hs
  rw [(hd s hs).deriv,Master.force_vorticity hu hs,
    mul_comm (fluct c u.n) (fluct c u.ζ)]
  obtain ⟨h1,h2⟩ := enstrophy_young c u hu s hs.le
  have h3 := mul_le_mul_of_nonneg_left (neg_le_abs (mean c (fluct c u.ζ*fluct c u.n) s)) hn
  have h4 := mul_nonneg hn (WallEstimate.grad_nonneg c u.φ s)
  have h5 : normSq c u.n s ≤ 2*M := by
    have h := hM s hs.le
    unfold energy at h
    linarith only [h,gradSq_nonneg c u.φ s]
  have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ c.α^2/(2*a))
  rw [show a*B = 2*c.α^2/(2*a)*(2*M) by unfold B; field_simp]
  rw [mul_assoc 2 c.μ] at h2
  unfold a at h6 ⊢
  simp only [div_eq_mul_inv] at h2 h6 ⊢
  linarith only [mul_le_mul_of_nonneg_left h1 hm.le,h2,h3,h4,h6]

end Transport.Proofs
end
