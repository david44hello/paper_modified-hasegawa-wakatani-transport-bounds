/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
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
namespace Transport.Proofs.Layers

variable {δ ε x : ℝ}

/-- This quadratic weight makes the integrated wall coefficient sharp.
The comparison function x * cap δ x has zero derivative at δ. -/
def cap (δ x : ℝ) := δ^2/2 - x^2/6

theorem cap_pos (hd : 0 < δ) (hx : x ∈ Icc 0 δ) : 0 < cap δ x := by
  unfold cap
  nlinarith [hx.1,hx.2]

private def ratio (δ x : ℝ) := ((δ^2-x^2)/2) / (x*cap δ x)

private lemma ratio_deriv (hd : 0 < δ) (hx : 0 < x) (hle : x ≤ δ) :
    HasDerivAt (ratio δ) (-(1 / cap δ x) - (ratio δ x)^2) x := by
  have hp := cap_pos hd ⟨hx.le,hle⟩
  have h := hasDerivAt_id' x
  have ha : HasDerivAt (cap δ) (-x/3) x := by
    convert! (((h.pow 2).div_const 6).const_sub (δ^2/2)) using 1
    norm_num
    ring
  have hb : HasDerivAt (fun y => y*cap δ y) ((δ^2-x^2)/2) x := by
    convert! h.mul ha using 1
    unfold cap; ring
  have hc : HasDerivAt (fun y => (δ^2-y^2)/2) (-x) x := by
    convert! ((h.pow 2).const_sub (δ^2)).div_const 2 using 1
    norm_num
    ring
  convert! hc.div hb (by dsimp; positivity) using 1
  unfold ratio
  field_simp

private lemma riccati_pair (k u a q f g : ℝ) (ha : 0 < a) :
    2*k*(u*f) + ((-(1/a)-q^2)*f^2+q*(2*f*g)) ≤ k^2*(a*u^2) + g^2 := by
  have hs := sq_nonneg (q*f-g)
  field_simp
  nlinarith only [sq_nonneg (a*k*u-f),mul_nonneg ha.le hs]

private lemma weight_eps {f g u : ℝ → ℝ} (hd : 0 < δ) (he : 0 < ε)
    (hf : ∀ x ∈ Icc 0 δ, HasDerivWithinAt f (g x) (Icc 0 δ) x)
    (hg : ContinuousOn g (Icc 0 δ)) (hu : ContinuousOn u (Icc 0 δ))
    (h0 : f 0 = 0) (k : ℝ) :
    2*k*(∫ x in (0:ℝ)..δ, u x * f x) ≤ k^2*((∫ x in (0:ℝ)..δ, cap δ x * (u x)^2) +
      (δ*ε+ε^2/2)*(∫ x in (0:ℝ)..δ, (u x)^2)) + ∫ x in (0:ℝ)..δ, (g x)^2 := by
  let q := fun x => ratio (δ+ε) (x+ε)
  let a := fun x => cap (δ+ε) (x+ε)
  have ha (x : ℝ) (hx : x ∈ Icc 0 δ) : 0 < a x :=
    cap_pos (by positivity) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hq (x : ℝ) (hx : x ∈ Icc 0 δ) : HasDerivAt q (-(1/a x)-q x^2) x := by
    have h := ratio_deriv (show 0 < δ+ε by positivity) (show 0 < x+ε by linarith [hx.1])
      (show x+ε ≤ δ+ε by linarith [hx.2])
    simpa only [mul_one] using! h.comp x ((hasDerivAt_id' x).add_const ε)
  let D := fun x => (-(1/a x)-q x^2)*f x^2 + q x*(2*f x*g x)
  have hc : ContinuousOn f (Icc 0 δ) := fun x hx => (hf x hx).continuousWithinAt
  have hqc : ContinuousOn q (Icc 0 δ) := fun x hx => (hq x hx).continuousAt.continuousWithinAt
  have hca : ContinuousOn a (Icc 0 δ) := by unfold a cap; fun_prop
  have hi : ContinuousOn (fun x => 1/a x) (Icc 0 δ) :=
    continuousOn_const.div hca (fun x hx => (ha x hx).ne')
  have hDc : ContinuousOn D (Icc 0 δ) := by
    exact ((hi.neg.sub (hqc.pow 2)).mul (hc.pow 2)).add
      (hqc.mul ((hc.const_mul 2).mul hg))
  have hDi := hDc.intervalIntegrable_of_Icc hd.le (μ := volume)
  have hD : (∫ x in (0:ℝ)..δ, D x) = 0 := by
    have hder (x : ℝ) (hx : x ∈ Ioo 0 δ) :
        HasDerivAt (fun y => q y*f y^2) (D x) x := by
      have hx' := Ioo_subset_Icc_self hx
      have h := (hf x hx').hasDerivAt (Icc_mem_nhds hx.1 hx.2)
      simpa [D] using! (hq x hx').mul (h.pow 2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hd.le
      (hqc.mul (hc.pow 2)) hder hDi]
    simp [h0,q,ratio]
  let e := δ*ε+ε^2/2
  have huf : IntervalIntegrable (fun x => u x*f x) volume 0 δ :=
    (hu.mul hc).intervalIntegrable_of_Icc hd.le
  have hku : IntervalIntegrable (fun x => cap δ x * u x^2) volume 0 δ :=
    (show ContinuousOn (fun x => cap δ x * u x^2) (Icc 0 δ) by unfold cap; fun_prop
    ).intervalIntegrable_of_Icc hd.le
  have heu : IntervalIntegrable (fun x => e*u x^2) volume 0 δ :=
    ((hu.pow 2).const_mul e).intervalIntegrable_of_Icc hd.le
  have hgg : IntervalIntegrable (fun x => g x^2) volume 0 δ :=
    (hg.pow 2).intervalIntegrable_of_Icc hd.le
  have hle : (∫ x in (0:ℝ)..δ, 2*k*(u x*f x)+D x) ≤
      ∫ x in (0:ℝ)..δ, k^2*(cap δ x*u x^2+e*u x^2)+g x^2 := by
    apply intervalIntegral.integral_mono_on hd.le ((huf.const_mul _).add hDi)
      (((hku.add heu).const_mul _).add hgg)
    intro x hx
    refine (riccati_pair k (u x) (a x) (q x) (f x) (g x) (ha x hx)).trans ?_
    have hh : a x ≤ cap δ x + e := by
      unfold a cap e; nlinarith [mul_nonneg he.le hx.1]
    nlinarith only [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hh (sq_nonneg (u x))) (sq_nonneg k)]
  rw [intervalIntegral.integral_add (huf.const_mul _) hDi,
    intervalIntegral.integral_add ((hku.add heu).const_mul _) hgg,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hku heu,intervalIntegral.integral_const_mul,hD,add_zero] at hle
  exact hle

/-- The comparison function vanishes at the wall. First put that zero
strictly outside the interval and then let the displacement tend to zero. -/
theorem cap_pair {f g u : ℝ → ℝ} (hd : 0 < δ)
    (hf : ∀ x ∈ Icc 0 δ, HasDerivWithinAt f (g x) (Icc 0 δ) x)
    (hg : ContinuousOn g (Icc 0 δ)) (hu : ContinuousOn u (Icc 0 δ))
    (h0 : f 0 = 0) (k : ℝ) :
    2*k*(∫ x in (0:ℝ)..δ, u x * f x) ≤
      k^2*(∫ x in (0:ℝ)..δ, cap δ x * (u x)^2) + ∫ x in (0:ℝ)..δ, (g x)^2 := by
  let F (ε : ℝ) := k^2*((∫ x in (0:ℝ)..δ, cap δ x * (u x)^2) +
      (δ*ε+ε^2/2)*(∫ x in (0:ℝ)..δ, (u x)^2)) + ∫ x in (0:ℝ)..δ, (g x)^2
  have ht : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) :=
    (show Continuous F by unfold F; fun_prop).continuousWithinAt
  have hh : 2*k*(∫ x in (0:ℝ)..δ, u x * f x) ≤ F 0 := by
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with ε he using weight_eps hd he hf hg hu h0 k
  simpa [F] using hh

lemma cap_integral (hd : 0 < δ) :
    (∫ x in (0:ℝ)..δ, cap δ x * x^2) = 2*δ^5/15 := by
  have h (x : ℝ) : HasDerivAt (fun y => (δ^2/6)*y^3 - y^5/30) (cap δ x*x^2) x := by
    have h := hasDerivAt_id' x
    convert! ((h.pow 3).const_mul (δ^2/6)).sub ((h.pow 5).div_const 30) using 1
    unfold cap; norm_num; ring
  have hi : Continuous (fun x => cap δ x * x^2) := by unfold cap; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hd.le (by fun_prop)
    (fun x _ => h x) (hi.intervalIntegrable _ _)]
  ring

end Transport.Proofs.Layers
