/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.OvershootApprox
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Transport.Proofs

namespace Overshoot
open Clip Master
variable {ε x t : ℝ} {c : Params} {u : Fields} {f : Field}

def Passive (c : Params) (u : Fields) (f : Field) : Prop :=
  ∀ t > 0, ∀ x ∈ Ioo (0:ℝ) 1, ∀ y, dt f t x y + jac u.φ f t x y = c.D*lap f t x y

def Boundary (f : Field) : Prop :=
  ∀ t ≥ 0, ∀ x ∈ ({0,1} : Set ℝ), ∀ y, f t x y ≤ 0

lemma pos_wall (hb : Boundary f) (hε : 0 < ε) : WallZero (smoothPos ε f) :=
  fun t ht x hx y => excess_zero hε (hb t ht x hx y)

lemma smooth_loss (hf : smooth f) (pf : PeriodicY c f) (hb : Boundary f)
    (hε : 0 < ε) (ht : 0 ≤ t) :
    mean c (smoothPos ε f * lap f) t ≤ -π^2 * normSq c (smoothPos ε f) t := by
  have hr : smooth (smoothPos ε f) := smooth_comp (smooth_excess _) hf
  have hw := pos_wall hb hε
  have hh := poincare hr hw c ht
  have hp : PeriodicY c (smoothPos ε f) := periodic_comp _ pf
  rw [green hr hf hp pf (hw.mul _) ht,neg_mul,neg_le_neg_iff]
  refine hh.trans ?_
  have aux {a b : Field} (ha : smooth a) (hb : smooth b)
      (hd : ∀ x ∈ Icc (0:ℝ) 1, ∀ y, a t x y = ramp ε (f t x y) * b t x y) :
      normSq c a t ≤ mean c (a*b) t := by
    rw [normSq,← sub_nonneg,← mean_sub (ha.mul hb) (ha.mul ha) c ht]
    apply mean_nonneg
    intro x hx y
    have hs : ramp ε (f t x y) ∈ Icc (0:ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
    simp only [Pi.sub_apply,Pi.mul_apply,hd x hx]
    linarith only [mul_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)) (sq_nonneg (b t x y))]
  have hd : ∀ x, HasDerivAt (excess ε) (ramp ε x) x := primitive_deriv (ramp_smooth _).continuous
  exact add_le_add (aux hr.dx hf.dx (fun _ hx y => chain_x hd hf ht hx y))
    (aux hr.dy hf.dy (fun _ hx y => chain_y hd hf ht hx y))

lemma mass_derivative (hu : Solution c u .stressFree) (hf : smooth f) (pf : PeriodicY c f)
    (he : Passive c u f) (ε : ℝ) (ht : 0 < t) :
    HasDerivAt (mass c ε f) (2*(c.D * mean c (smoothPos ε f * lap f) t)) t := by
  let S := applyField (E ε) f
  have hs : smooth S := smooth_comp (smooth_E _) hf
  have hj := jac_cancel hu.potential_smooth hs hu.periodicφ (periodic_comp _ pf) hu.zeroφ ht.le
  have hid : mean c (dt S + jac u.φ S) t =
      mean c (c.D • (smoothPos ε f * lap f)) t := by
    apply mean_congr
    intro x hx y
    have hh := Ioo_subset_Icc_self hx
    have h := congrArg (excess ε (f t x y) * ·) (he t ht x hx y)
    simp only [S,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,jac,
      chain_t (deriv_E ε) hf ht.le hh,chain_x (deriv_E ε) hf ht.le hh,
      chain_y (deriv_E ε) hf ht.le hh,smoothPos,applyField]
    unfold jac at h
    linarith only [h]
  rw [mean_add hs.dt (hu.potential_smooth.jac hs) c ht.le,hj,add_zero,mean_smul] at hid
  rw [← hid]
  exact (hs.mean_deriv c ht).const_mul 2

lemma estimate (hu : Solution c u .stressFree) (hf : smooth f) (pf : PeriodicY c f)
    (hb : Boundary f) (he : Passive c u f) (hε : ε ∈ Ioo (0:ℝ) 1) (ht : 0 ≤ t) :
    (1-ε)*((1-ε)*normSq c (pos f) t - ε) - ε ≤
      ((1-ε)*normSq c (pos f) 0 - ε) * Real.exp (-(2*c.D*π^2*(1-ε))*t) := by
  let F (s : ℝ) := (1-ε)*mass c ε f s - ε
  let H (s : ℝ) := (1-ε)*(2*(c.D*mean c (smoothPos ε f * lap f) s))
  have hs := smooth_comp (smooth_E ε) hf
  have hc : ContinuousOn F (Ici 0) :=
    (((hs.mean_cont c).const_mul 2).const_mul (1-ε)).sub continuousOn_const
  have hd (s : ℝ) (h : 0 < s) : HasDerivAt F (H s) s :=
    ((mass_derivative hu hf pf he ε h).const_mul _).sub_const _
  have ha := sub_pos.mpr hε.2
  have hp := c.diff_pos
  have hr (s : ℝ) (h : 0 < s) : H s + 2*c.D*π^2*(1-ε)*F s ≤ 0 := by
    obtain ⟨_,h1,h2⟩ := mass_bounds c hf hε.1 h.le
    have hl : F s ≤ normSq c (smoothPos ε f) s :=
      (sub_le_sub (mul_le_mul_of_nonneg_left h1 ha.le) le_rfl).trans h2
    have hx := (smooth_loss hf pf hb hε.1 h.le).trans
      (mul_le_mul_of_nonpos_left hl (by exact neg_nonpos.mpr (sq_nonneg _)))
    unfold H
    linarith only [mul_le_mul_of_nonneg_left hx (mul_nonneg ha.le hp.le)]
  have h := exponential_of_rate hc hd hr t ht
  refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_left (mass_bounds c hf hε.1 ht).1 ha.le)
    le_rfl) (h.trans ?_)
  exact mul_le_mul_of_nonneg_right (sub_le_sub (mul_le_mul_of_nonneg_left
    (mass_bounds c hf hε.1 le_rfl).2.1 ha.le) le_rfl) (Real.exp_pos _).le

end Overshoot

end Transport.Proofs
end
