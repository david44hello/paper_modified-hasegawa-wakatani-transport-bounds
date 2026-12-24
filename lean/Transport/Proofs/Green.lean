/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Averages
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

theorem parts_y (hf : smooth f) (hg : smooth g) (pf : PeriodicY c f)
    (pg : PeriodicY c g) (ht : 0 ≤ t) :
    mean c (dy f*g) t + mean c (f*dy g) t = 0 := by
  rw [← mean_add (hf.dy.mul hg) (hf.mul hg.dy) c ht, ← mean_dy_zero (hf.mul hg) (pf.mul pg) ht]
  exact mean_congr c fun _ hx y => (dy_mul hf hg ht (Ioo_subset_Icc_self hx) y).symm

theorem parts_x (hf : smooth f) (hg : smooth g) (h0 : WallZero (f*g))
    (c : Params) (ht : 0 ≤ t) :
    mean c (dx f*g) t + mean c (f*dx g) t = 0 := by
  rw [← mean_add (hf.dx.mul hg) (hf.mul hg.dx) c ht, ← mean_dx_zero (hf.mul hg) h0 c ht]
  exact mean_congr c fun _ hx y => (dx_mul hf hg ht (Ioo_subset_Icc_self hx) y).symm

theorem green (hf : smooth f) (hg : smooth g) (pf : PeriodicY c f)
    (pg : PeriodicY c g) (h0 : WallZero (f*dx g)) (ht : 0 ≤ t) :
    mean c (f*lap g) t = -(mean c (dx f*dx g) t + mean c (dy f*dy g) t) := by
  have he : f*lap g = f*dx (dx g) + f*dy (dy g) := mul_add _ _ _
  rw [he, mean_add (hf.mul hg.dx.dx) (hf.mul hg.dy.dy) c ht]
  linarith only [parts_x hf hg.dx h0 c ht, parts_y hf hg.dy pf pg.dy ht]

theorem green_self (hf : smooth f) (pf : PeriodicY c f)
    (h0 : WallZero f) (ht : 0 ≤ t) :
    mean c (f*lap f) t = -gradSq c f t :=
  green hf hf pf pf (h0.mul _) ht

theorem mean_jac_zero (hf : smooth f) (hg : smooth g) (pf : PeriodicY c f)
    (pg : PeriodicY c g) (h0 : WallZero f) (ht : 0 ≤ t) :
    mean c (f*jac f g) t = 0 := by
  have ha := mean_dx_zero (hf.mul (hf.mul hg.dy)) (h0.mul _) c ht
  have hb := mean_dy_zero (hf.mul (hf.mul hg.dx)) (pf.mul (pf.mul pg.dx)) ht
  have he : mean c (dx (f*(f*dy g))-dy (f*(f*dx g))) t = mean c ((2:ℝ) • (f*jac f g)) t := by
    apply mean_congr
    intro x hx y
    have hx' := Ioo_subset_Icc_self hx
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,jac]
    rw [dx_mul hf (hf.mul hg.dy) ht hx', dy_mul hf (hf.mul hg.dx) ht hx',
      dx_mul hf hg.dy ht hx', dy_mul hf hg.dx ht hx', hg.dxdy ht hx']
    simp only [Pi.mul_apply]
    ring
  rw [mean_sub (hf.mul (hf.mul hg.dy)).dx (hf.mul (hf.mul hg.dx)).dy c ht,ha,hb,
    mean_smul] at he
  linarith

theorem mean_jac_zero_right (hf : smooth f) (hg : smooth g) (pf : PeriodicY c f)
    (pg : PeriodicY c g) (h0 : WallZero g) (ht : 0 ≤ t) :
    mean c (g*jac f g) t = 0 := by
  have h : g*jac f g = -(g*jac g f) := by
    funext t x y
    simp only [Pi.neg_apply,Pi.mul_apply,jac]
    ring
  rw [h,mean_neg,mean_jac_zero hg hf pg pf h0 ht, neg_zero]

theorem norm_deriv (hf : smooth f) (c : Params) (ht : 0 < t) :
    HasDerivAt (normSq c f) (2*mean c (f*dt f) t) t := by
  have he : mean c (dt (f*f)) t = mean c ((2:ℝ) • (f*dt f)) t := by
    apply mean_congr
    intro x hx y
    rw [dt_mul hf hf ht.le (Ioo_subset_Icc_self hx)]
    simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
    ring
  rw [mean_smul] at he
  rw [← he]
  exact (hf.mul hf).mean_deriv c ht

theorem grad_deriv (hf : smooth f) (pf : PeriodicY c f)
    (h0 : WallZero f) (ht : 0 < t) :
    HasDerivAt (gradSq c f) (-(2*mean c (f*dt (lap f)) t)) t := by
  have he : mean c (f*dt (lap f)) t = mean c (dt f*lap f) t := by
    have h : mean c (f*dt (lap f)) t = mean c (f*lap (dt f)) t := by
      apply mean_congr
      intro x hx y
      have hxc := Ioo_subset_Icc_self hx
      change f t x y * dt (dx (dx f) + dy (dy f)) t x y = _
      rw [dt_add hf.dx.dx hf.dy.dy ht.le hxc, hf.dx.dtdx ht.le hxc, hf.dy.dtdy ht.le hxc]
      simp only [Pi.mul_apply,lap]
      congr 2
      · exact derivWithin_congr (fun z hz => hf.dtdx ht.le hz y) (hf.dtdx ht.le hxc y)
      · exact congrArg (fun r => deriv r y) (funext (hf.dtdy ht.le hxc))
    rw [h,green hf hf.dt pf pf.dt (h0.mul _) ht.le,
      green hf.dt hf pf.dt pf (h0.dt.mul _) ht.le, mul_comm (dx f), mul_comm (dy f)]
  rw [he,green hf.dt hf pf.dt pf (h0.dt.mul _) ht.le, mul_comm (dx (dt f)), mul_comm (dy (dt f))]
  have hx : mean c (dx f*dx (dt f)) t = mean c (dx f*dt (dx f)) t :=
    mean_congr c fun _ hx y => congrArg (dx f t _ y * ·)
      (hf.dtdx ht.le (Ioo_subset_Icc_self hx) y).symm
  have hy : mean c (dy f*dy (dt f)) t = mean c (dy f*dt (dy f)) t :=
    mean_congr c fun _ hx y => congrArg (dy f t _ y * ·)
      (hf.dtdy ht.le (Ioo_subset_Icc_self hx) y).symm
  rw [hx,hy,mul_neg,neg_neg,mul_add]
  exact (norm_deriv hf.dx c ht).add (norm_deriv hf.dy c ht)

end Proofs
end Transport
