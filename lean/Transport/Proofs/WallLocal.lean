/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.WallWeight
public import Transport.Proofs.ChannelLift
public import Transport.Proofs.ChannelVelocity
public import Transport.Proofs.Fluctuation
import Mathlib.Algebra.QuadraticDiscriminant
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
namespace Transport.Proofs.Layers

variable {δ t : ℝ} {f g v : ℝ → ℝ} {c : Params} {u : Fields}

def kernel (δ x : ℝ) := cap δ (min x (1-x))

theorem kernel_cont (δ : ℝ) : Continuous (kernel δ) := by unfold kernel cap; fun_prop

theorem band_fold (δ : ℝ) (f : ℝ → ℝ) :
    band δ f = (∫ x in (0:ℝ)..δ, f x) + ∫ x in (0:ℝ)..δ, f (1-x) := by
  rw [band,intervalIntegral.integral_comp_sub_left,sub_zero]

theorem cap_left (h : layer δ) {x : ℝ} (hx : x ∈ Icc 0 δ) :
    kernel δ x = cap δ x := by
  rw [kernel,min_eq_left (by linarith [hx.2,h.2])]

theorem cap_right (h : layer δ) {x : ℝ} (hx : x ∈ Icc 0 δ) :
    kernel δ (1-x) = cap δ x := by
  rw [kernel,sub_sub_cancel,min_eq_right (by linarith [hx.2,h.2])]

private theorem both_pair (h : layer δ) (G k : ℝ)
    (hf : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (g x) (Icc 0 1) x)
    (hg : ContinuousOn g (Icc 0 1)) (hv : ContinuousOn v (Icc 0 1))
    (h0 : f 0 = 0) (h1 : f 1 = 0) :
    2*k*band δ (fun x => v x*(f x-bias G δ x)) ≤
      k^2*band δ (fun x => kernel δ x*(v x)^2) + band δ (fun x => (g x-slope G δ)^2) := by
  let F := fun x => f x-bias G δ x
  have hl (x : ℝ) (hx : x ∈ Icc 0 δ) :
      HasDerivWithinAt F (g x-slope G δ) (Icc 0 δ) x := by
    have hh : HasDerivAt (fun y => slope G δ * y) (slope G δ) x := by
      simpa using! (hasDerivAt_id' x).const_mul (slope G δ)
    exact ((hf x (left_sub h hx)).mono (left_sub h)).sub
      (hh.hasDerivWithinAt.congr (fun _ hz => bias_left G h hz) (bias_left G h hx))
  have hr (x : ℝ) (hx : x ∈ Icc (1-δ) 1) :
      HasDerivWithinAt F (g x-slope G δ) (Icc (1-δ) 1) x := by
    have hh : HasDerivAt (fun y => slope G δ * (y-1)) (slope G δ) x := by
      simpa using! ((hasDerivAt_id' x).sub_const 1).const_mul (slope G δ)
    exact ((hf x (right_sub h hx)).mono (right_sub h)).sub
      (hh.hasDerivWithinAt.congr (fun _ hz => bias_right G h hz) (bias_right G h hx))
  have hm : MapsTo (fun x => 1-x) (Icc 0 δ) (Icc (1-δ) 1) :=
    fun x hx => ⟨by dsimp; linarith [hx.2],by dsimp; linarith [hx.1]⟩
  have hr' (x : ℝ) (hx : x ∈ Icc 0 δ) :
      HasDerivWithinAt (fun y => F (1-y)) (-(g (1-x)-slope G δ)) (Icc 0 δ) x := by
    simpa using! (hr (1-x) (hm hx)).scomp x
      ((hasDerivAt_id' x).const_sub 1).hasDerivWithinAt hm
  have hc : ContinuousOn (fun x : ℝ => 1-x) (Icc 0 δ) := by fun_prop
  have hlb := cap_pair h.1 hl ((hg.mono (left_sub h)).sub continuousOn_const)
    (hv.mono (left_sub h)) (by unfold F; rw [h0, bias_left G h ⟨le_rfl,h.1.le⟩]; ring) k
  have hrb := cap_pair h.1 hr' ((((hg.mono (right_sub h)).comp hc hm).sub continuousOn_const).neg)
    ((hv.mono (right_sub h)).comp hc hm)
    (by unfold F; rw [sub_zero,h1,bias_right G h ⟨by linarith [h.1],le_rfl⟩]; ring) k
  have kl : (∫ x in (0:ℝ)..δ, kernel δ x*v x^2) = ∫ x in (0:ℝ)..δ, cap δ x*v x^2 :=
    intervalIntegral.integral_congr_Ioo_of_le h.1.le fun x hx =>
      congrArg (· * v x^2) (cap_left h (Ioo_subset_Icc_self hx))
  have kr : (∫ x in (0:ℝ)..δ, kernel δ (1-x)*v (1-x)^2) =
      ∫ x in (0:ℝ)..δ, cap δ x*v (1-x)^2 :=
    intervalIntegral.integral_congr_Ioo_of_le h.1.le fun x hx =>
      congrArg (· * v (1-x)^2) (cap_right h (Ioo_subset_Icc_self hx))
  rw [band_fold,band_fold,band_fold,kl,kr]
  simp only [neg_sq,F,Function.comp_apply] at hlb hrb
  linarith only [hlb,hrb]

theorem band_pair (h : layer δ) (G k : ℝ)
    (hf : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (g x) (Icc 0 1) x)
    (hg : ContinuousOn g (Icc 0 1)) (hv : ContinuousOn v (Icc 0 1))
    (h0 : f 0 = 0) (h1 : f 1 = 0) :
    2*k*band δ (fun x => v x*(f x-bias G δ x)) ≤
      k^2*band δ (fun x => kernel δ x*(v x)^2) +
      ((∫ x in (0:ℝ)..1, g x^2) + G^2*(1/(2*δ)-1) + G/δ * band δ g) := by
  have hz : (∫ x in (0:ℝ)..1, g x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (show ContinuousOn f (Icc 0 1) from fun x hx => (hf x hx).continuousWithinAt)
      (fun x hx => (hf x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
      (hg.intervalIntegrable_of_Icc zero_le_one),h0,h1,sub_zero]
  exact (both_pair h G k hf hg hv h0 h1).trans
    (add_le_add le_rfl (shifted_cost G h hg hz))

end Transport.Proofs.Layers
