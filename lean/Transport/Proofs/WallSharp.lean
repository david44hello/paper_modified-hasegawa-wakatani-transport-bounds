/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.WallLocal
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

variable {δ t T : ℝ} {c : Params} {u : Fields}

def speedSq (u : Fields) := dy u.φ * dy u.φ

def capSpeed (u : Fields) (δ : ℝ) := weight (kernel δ) (speedSq u)

def strain (c : Params) (u : Fields) (t : ℝ) :=
  2/(3*π) * (√(normSq c (fluct c u.ζ) t) * √(gradSq c u.ζ t))

theorem weighted_spatial (hu : Solution c u .stressFree) (h : layer δ) (ht : 0 ≤ t) (k : ℝ) :
    2*k*walls c δ (u.n * dy u.φ) t ≤
      k^2*walls c δ (capSpeed u δ) t + radialCost c u δ t := by
  have hn := hu.density_smooth
  have hp := hu.potential_smooth.dy
  let A (y : ℝ) := band δ (fun x => shifted c u δ t x y)
  let B (y : ℝ) := band δ (fun x => capSpeed u δ t x y)
  let N (y : ℝ) := ∫ x in (0:ℝ)..1, dx u.n t x y ^ 2
  let P (y : ℝ) := band δ (fun x => dx u.n t x y)
  let K := c.G^2*(1/(2*δ)-1)
  have hc : ContinuousOn (unpack (capSpeed u δ)) slab :=
    weight_cont (kernel_cont _) (hp.mul hp)
  have hi : IntervalIntegrable A volume 0 c.Ly := band_int c h (shifted_cont hu δ) ht
  have hb : IntervalIntegrable B volume 0 c.Ly := band_int c h hc ht
  have hd : IntervalIntegrable N volume 0 c.Ly := by
    simp only [N, sq]
    exact radial_int c zero_le_one (Subset.refl _) (hn.dx.mul hn.dx).cont ht
  have hv : IntervalIntegrable P volume 0 c.Ly := band_int c h hn.dx.cont ht
  have hi' := hd.add
    (show IntervalIntegrable (fun _ => K) volume 0 c.Ly from intervalIntegrable_const)
  have hbnd : (∫ y in (0:ℝ)..c.Ly, 2*k*A y) ≤
      ∫ y in (0:ℝ)..c.Ly, k^2*B y + (N y + K + c.G/δ*P y) := by
    apply intervalIntegral.integral_mono_on c.period_pos.le (hi.const_mul _)
      ((hb.const_mul _).add (hi'.add (hv.const_mul _)))
    intro y _
    have hr := band_pair (f := fun x => u.n t x y) (v := fun x => dy u.φ t x y)
      (g := fun x => dx u.n t x y) h c.G k (fun x hx => hn.hasDx ht hx y)
      (hn.dx.radial ht y) (hp.radial ht y)
      (hu.zeroN t ht 0 (by simp) y) (hu.zeroN t ht 1 (by simp) y)
    simpa only [B,capSpeed,speedSq,weight,Pi.mul_apply,← sq] using! hr
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (hb.const_mul _)
    (hi'.add (hv.const_mul _)),intervalIntegral.integral_add hi' (hv.const_mul _),
    intervalIntegral.integral_add hd intervalIntegrable_const, intervalIntegral.integral_const (c := K),
    intervalIntegral.integral_const_mul (k^2) B, intervalIntegral.integral_const_mul (c.G/δ) P,sub_zero,smul_eq_mul] at hbnd
  have hL := c.period_pos
  rw [← shifted_walls hu h ht, walls_eq c h (shifted_cont hu δ) ht,
    walls_eq c h hc ht, radialCost, normSq,(hn.dx.mul hn.dx).mean_rev c ht,
    walls_eq c h hn.dx.cont ht]
  simp only [Pi.mul_apply, ← sq]
  change 2*k*((∫ y in (0:ℝ)..c.Ly, A y)/c.Ly) ≤
    k^2*((∫ y in (0:ℝ)..c.Ly, B y)/c.Ly) + ((∫ y in (0:ℝ)..c.Ly, N y)/c.Ly +
      K + c.G/δ*((∫ y in (0:ℝ)..c.Ly, P y)/c.Ly))
  field_simp
  simp only [div_eq_mul_inv] at hbnd ⊢
  linarith only [hbnd]

private lemma weighted_integral (h : layer δ) (F : ℝ → ℝ) (A : ℝ)
    (hf : ContinuousOn F (Icc 0 1))
    (hb : ∀ z ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc 0 δ, min z (1-z) = x → F z ≤ cap δ x*x^2*A) :
    band δ F ≤ 4*δ^5/15*A := by
  let B := fun x => cap δ x * x^2 * A
  have hi : IntervalIntegrable B volume 0 δ := by
    unfold B cap; exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hl : (∫ x in (0:ℝ)..δ, F x) ≤ ∫ x in (0:ℝ)..δ, B x :=
    intervalIntegral.integral_mono_on h.1.le
      ((hf.mono (left_sub h)).intervalIntegrable_of_Icc h.1.le) hi fun x hx =>
        hb x (left_sub h hx) x hx (min_eq_left (by linarith [hx.2,h.2]))
  have hm : MapsTo (fun x => 1-x) (Icc 0 δ) (Icc (0:ℝ) 1) :=
    fun x hx => ⟨by dsimp; linarith [hx.2,h.2],by dsimp; linarith [hx.1]⟩
  have hr : (∫ x in (0:ℝ)..δ, F (1-x)) ≤ ∫ x in (0:ℝ)..δ, B x :=
    intervalIntegral.integral_mono_on h.1.le
      ((hf.comp (by fun_prop) hm).intervalIntegrable_of_Icc h.1.le) hi fun x hx =>
        hb (1-x) (hm hx) x hx (by rw [sub_sub_cancel,min_eq_right (by linarith [hx.2,h.2])])
  rw [band_fold]
  apply (add_le_add hl hr).trans
  unfold B
  rw [intervalIntegral.integral_mul_const,cap_integral h.1]
  exact le_of_eq (by ring)

theorem cap_speed_bound (hu : Solution c u .stressFree) (h : layer δ) (ht : 0 ≤ t) :
    walls c δ (capSpeed u δ) t ≤ (4*δ^5/15)*strain c u t := by
  have hp := hu.potential_smooth.dy
  have hc : ContinuousOn (unpack (capSpeed u δ)) slab :=
    weight_cont (kernel_cont _) (hp.mul hp)
  have he : walls c δ (capSpeed u δ) t = band δ (zonal c (capSpeed u δ) t) := by
    rw [walls,strip_zonal c h.1.le (left_sub h) hc ht,strip_zonal c (by linarith [h.1])
      (right_sub h) hc ht]; rfl
  rw [he]
  refine weighted_integral h _ _ ?_ ?_
  · have hz := Channel.zonal_cont ((hp.mul hp).slice c ht)
    have eq : zonal c (capSpeed u δ) t =
        (fun x => kernel δ x*zonal c (dy u.φ * dy u.φ) t x) :=
      funext (zonal_weight c (kernel δ) (speedSq u) t)
    rw [eq]
    exact (kernel_cont δ).continuousOn.mul hz
  · intro z hz x hx he'
    have hw := velocity_channel hu ht hz
    rw [he',mul_assoc (2/(3*π))] at hw
    unfold capSpeed
    rw [zonal_weight,kernel,he',mul_assoc]
    exact mul_le_mul_of_nonneg_left hw (cap_pos h.1 hx).le

end Transport.Proofs.Layers
