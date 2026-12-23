/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ExcursionDecay
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Transport.Proofs
namespace Master

open Clip
variable {G ε t : ℝ} {c : Params} {u : Fields}

variable {P : Profile}

def deviation (c : Params) (u : Fields) := u.pv c + flat (c.G/2)

lemma prof_cont (P : Profile) : Continuous P.weight :=
  continuous_const.add (series_cont P.p)

lemma radial_regular {w : ℝ → ℝ} {f : Field} (hw : Continuous w) (hf : Regular f) :
    Regular (radialWeight w f) :=
  ((hw.comp (continuous_fst.comp continuous_snd)).continuousOn).mul hf

lemma deviation_regular (hu : Solution c u .stressFree) : Regular (deviation c u) :=
  (pv_smooth hu).cont.add (flat_regular _)

lemma variance_cont (hu : Solution c u .stressFree) (P : Profile) :
    ContinuousOn (P.variance c u) (Ici 0) := by
  have hq := (fluct_regular (f := u.ζ-u.n) (hu.potential_smooth.lap.sub hu.density_smooth).cont c)
  exact regular_mean_cont (radial_regular (prof_cont P) (hq.prod hq)) c

lemma variance_shift (hu : Solution c u .stressFree) (ht : 0 ≤ t)
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ P.weight x) :
    P.variance c u t ≤ mean c (radialWeight P.weight (deviation c u * deviation c u)) t := by
  let v := fluct c (u.ζ-u.n)
  let d := deviation c u
  let W := radialWeight P.weight
  let J := W (v*(d-v))
  have hv : Regular v := fluct_regular (f := u.ζ-u.n) (hu.potential_smooth.lap.sub hu.density_smooth).cont c
  have hd : Regular d := deviation_regular hu
  have hj : Regular J := radial_regular (prof_cont P) (hv.prod (hd.diff hv))
  have h1 : Regular (W (v*v)) := radial_regular (prof_cont P) (hv.prod hv)
  have h2 : Regular (W (d*d)) := radial_regular (prof_cont P) (hd.prod hd)
  have hzero : mean c J t = 0 := by
    have hq := pv_smooth hu
    calc
      _ = ∫ _ in (0:ℝ)..1, (0:ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
        intro x hx
        have hxc := Ioo_subset_Icc_self hx
        have heq : v t x = fluct c (u.pv c) t x := by
          funext y
          exact (fluct_sub_eq c hu.potential_smooth.lap.cont hu.density_smooth.cont ht hxc y).trans
            (fluctuating_pv hu ht hxc y).symm
        have hdv (y : ℝ) : d t x y-v t x y = zonal c (u.pv c) t x + c.G/2 := by
          rw [heq]; simp only [d,deviation,Pi.add_apply,flat,fluct]; ring
        change zonal c J t x = 0
        unfold zonal
        have hej (y : ℝ) : J t x y =
            P.weight x*(v t x y * (zonal c (u.pv c) t x + c.G/2)) := by
          change P.weight x * (v t x y*(d t x y-v t x y)) = _
          rw [hdv]
        simp_rw [hej]
        rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const,
          heq,fluct_integral c (hq.around ht hxc)]
        simp
      _ = 0 := by simp
  have hs : Regular (W (v*v) + (2:ℝ) • J) := h1.add (hj.scale 2)
  have hb := mean_compare hs h2 c ht (by
    intro x hx y
    change P.weight x*(v t x y*v t x y)+2*(P.weight x*(v t x y*(d t x y-v t x y))) ≤
      P.weight x*(d t x y*d t x y)
    nlinarith only [mul_nonneg (hp x hx) (sq_nonneg (d t x y - v t x y))])
  rw [regular_add h1 (hj.scale 2) c ht,mean_smul,hzero,mul_zero,add_zero] at hb
  exact hb

lemma weighted_remainder {p B l q : ℝ} (hG : 0 < G) (he : 0 < ε) (hl : 0 < l)
    (hp : 0 ≤ p) (hb : p ≤ B) :
    p * (q+G/2)^2 ≤ (1+l)*(G/2+ε)^2*p + (1+1/l)*B*(excursion G ε q)^2 := by
  let r := excursion G ε q
  have h := remainder hG he q
  have h1 : (q+G/2-r)^2 ≤ (G/2+ε)^2 := by
    rw [show q+G/2-r = q-excursion G ε q+G/2 by unfold r; ring]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have h2 : (q+G/2)^2 ≤ (1+l)*(G/2+ε)^2 + (1+1/l)*r^2 := by
    refine le_trans (b := (1+l)*(q+G/2-r)^2 + (1+1/l)*r^2) ?_
      (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) le_rfl)
    field_simp
    nlinarith only [sq_nonneg (l*(q+G/2-r)-r)]
  change _ ≤ _ + _ * r^2
  linarith only [mul_le_mul_of_nonneg_left h2 hp, mul_le_mul_of_nonneg_right hb
    (show 0 ≤ (1+1/l)*r^2 by positivity)]

lemma weighted_constant (c : Params) (P : Profile) (h : P.Valid) (t : ℝ) :
    mean c (radialWeight P.weight (flat 1)) t = 1 := by
  have hp := (profile_integrals c P h).2.2.1
  simp only [mean,radialWeight,zonal,flat,intervalIntegral.integral_const,sub_zero,
    smul_eq_mul,mul_one,mul_div_cancel_left₀ _ c.period_pos.ne',hp]

private lemma variance_eps {B l : ℝ} (hu : Solution c u .stressFree) (he : c.μ = c.D)
    (h : P.Valid) (hp : ∀ x ∈ Icc (0:ℝ) 1, P.weight x ∈ Icc 0 B)
    (hl : 0 < l) (hε : 0 < ε) (ht : 0 ≤ t) :
    P.variance c u t ≤ (1+l)*(c.G/2+ε)^2 +
      (1+1/l)*B*(2*normSq c (u.pv c) 0*Real.exp (-(damping c)*t) + 4*ε^2) := by
  let a := (1+l)*(c.G/2+ε)^2
  let b := (1+1/l)*B
  let d := deviation c u
  let r := test c u ε
  let W := radialWeight P.weight
  have hB := (hp 0 ⟨le_rfl,zero_le_one⟩).1.trans (hp 0 ⟨le_rfl,zero_le_one⟩).2
  have hb : 0 ≤ b := by unfold b; positivity
  have hd := deviation_regular hu
  have hr := test_smooth hu ε
  have hF : Regular (W (d*d)) := radial_regular (prof_cont P) (hd.prod hd)
  have h1 : Regular (a • W (flat 1)) :=
    (radial_regular (prof_cont P) (flat_regular 1)).scale _
  have h2 : Regular (b • (r*r)) := Regular.scale (hr.mul hr).cont b
  have hh : Regular (a • W (flat 1) + b • (r*r)) := h1.add h2
  have hv := mean_compare hF hh c ht (by
    intro x hx y
    have h' := weighted_remainder (q := u.pv c t x y) c.drop_pos hε hl (hp x hx).1 (hp x hx).2
    simpa only [W,radialWeight,d,deviation,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      Pi.mul_apply,r,flat,a,b,test,applyField,mul_one,sq] using! h')
  rw [regular_add h1 h2 c ht, mean_smul, mean_smul] at hv
  unfold W at hv
  rw [weighted_constant c P h t, mul_one] at hv
  exact (variance_shift hu ht (fun x hx => (hp x hx).1)).trans
    (hv.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (excursion_decay hu he hε ht) hb)))

theorem variance_exp {B : ℝ} (hu : Solution c u .stressFree) (he : c.μ = c.D)
    (h : P.Valid) (hp : ∀ x ∈ Icc (0:ℝ) 1, P.weight x ∈ Icc 0 B) (ht : 0 ≤ t) :
    P.variance c u t ≤ c.G^2/4 + (c.G^2/4 + 4*B*normSq c (u.pv c) 0) *
      Real.exp (-(damping c/2)*t) := by
  let l := Real.exp (-(damping c/2)*t)
  have hl : 0 < l := Real.exp_pos _
  have hle : l ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by have := damping_pos c; positivity)) ht)
  let J := fun ε : ℝ => (1+l)*(c.G/2+ε)^2 +
      (1+1/l)*B*(2*normSq c (u.pv c) 0*Real.exp (-(damping c)*t) + 4*ε^2)
  have hJ : Continuous J := by
    have hj : Continuous (fun ε : ℝ => (1+l)*(c.G/2+ε)^2) := by fun_prop
    exact hj.add (continuous_const.mul (continuous_const.add (by fun_prop)))
  have h0 : P.variance c u t ≤ J 0 := by
    apply ge_of_tendsto (show Tendsto J (𝓝[>] 0) (𝓝 (J 0)) from hJ.continuousWithinAt)
    filter_upwards [self_mem_nhdsWithin] with ε hε using variance_eps hu he h hp hl hε ht
  apply h0.trans
  have heq : Real.exp (-(damping c)*t) = l^2 := by
    unfold l; rw [sq,← Real.exp_add]; congr 1; ring
  have hB := (hp 0 ⟨le_rfl,zero_le_one⟩).1.trans (hp 0 ⟨le_rfl,zero_le_one⟩).2
  have hn := normSq_nonneg c (u.pv c) 0
  change J 0 ≤ c.G^2/4 + (c.G^2/4 + 4*B*normSq c (u.pv c) 0)*l
  unfold J
  rw [heq]
  have hk : (1+1/l)*B*(2*normSq c (u.pv c) 0*l^2) =
      (1+l)*B*(2*normSq c (u.pv c) 0*l) := by field_simp; ring
  simp only [add_zero, zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,hk]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hle)
    (show 0 ≤ 2*B*normSq c (u.pv c) 0*l by positivity)]

end Master
end Transport.Proofs
