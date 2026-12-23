/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Clipping
public import Transport.Proofs.Invariance
public import Transport.Proofs.ProjectedGap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open Set Real MeasureTheory
open scoped ContDiff
namespace Transport.Proofs.Clip

def applyField (r : ℝ → ℝ) (f : Field) : Field := fun t x y => r (f t x y)

variable {c : Params} {t x ε : ℝ} {u : Fields} {q φ : Field} {r d : ℝ → ℝ}

theorem smooth_comp (hr : ContDiff ℝ ∞ r) (hf : smooth q) : smooth (applyField r q) :=
  hr.comp_contDiffOn hf

theorem periodic_comp (r : ℝ → ℝ) (hp : PeriodicY c q) : PeriodicY c (applyField r q) := by
  intro t ht x hx y
  unfold applyField
  rw [hp t ht x hx y]

theorem chain_x (hr : ∀ z, HasDerivAt r (d z) z) (hf : smooth q) (ht : 0 ≤ t)
    (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    dx (applyField r q) t x y = d (q t x y) * dx q t x y :=
  ((hr _).comp_hasDerivWithinAt x (hf.hasDx ht hx y)).derivWithin (uniqueDiffOn_Icc_zero_one x hx)

theorem chain_y (hr : ∀ z, HasDerivAt r (d z) z) (hf : smooth q) (ht : 0 ≤ t)
    (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    dy (applyField r q) t x y = d (q t x y) * dy q t x y :=
  ((hr _).comp y (hf.hasDy ht hx y)).deriv

theorem chain_t (hr : ∀ z, HasDerivAt r (d z) z) (hf : smooth q) (ht : 0 ≤ t)
    (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    dt (applyField r q) t x y = d (q t x y) * dt q t x y :=
  ((hr _).comp_hasDerivWithinAt t (hf.hasDt ht hx y)).derivWithin (uniqueDiffOn_Ici 0 t ht)

theorem jac_cancel (hf : smooth φ) (hg : smooth q) (pf : PeriodicY c φ)
    (pg : PeriodicY c q) (h0 : WallZero φ) (ht : 0 ≤ t) :
    mean c (jac φ q) t = 0 := by
  have he : mean c (jac φ q) t = mean c (dx (φ * dy q) - dy (φ * dx q)) t := by
    apply mean_congr
    intro x hx y
    have hx' := Ioo_subset_Icc_self hx
    rw [jac,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply, dx_mul hf hg.dy ht hx',
      dy_mul hf hg.dx ht hx', hg.dxdy ht hx']
    ring
  rw [he,mean_sub (hf.mul hg.dy).dx (hf.mul hg.dx).dy c ht,
    mean_dx_zero (hf.mul hg.dy) (h0.mul _) c ht, mean_dy_zero (hf.mul hg.dx) (pf.mul pg.dx) ht,
    sub_zero]

def test (c : Params) (u : Fields) (ε : ℝ) := applyField (excursion c.G ε) (u.pv c)
def stored (c : Params) (u : Fields) (ε : ℝ) := applyField (storage c.G ε) (u.pv c)

lemma test_smooth (hu : Solution c u .stressFree) (ε : ℝ) : smooth (test c u ε) :=
  smooth_comp (exc_smooth _ _) (pv_smooth hu)
lemma test_periodic (hu : Solution c u .stressFree) (ε : ℝ) : PeriodicY c (test c u ε) :=
  periodic_comp _ (periodic_pv hu)
lemma test_wall (hu : Solution c u .stressFree) (he : 0 < ε) : WallZero (test c u ε) :=
  fun t ht x hx y => exc_zero he (pv_wall hu t ht x hx y)

lemma transported (hu : Solution c u .stressFree) (ε : ℝ) (ht : 0 < t) :
    HasDerivAt (mean c (stored c u ε))
      (c.μ * mean c (test c u ε * lap (u.pv c)) t +
      (c.μ-c.D) * mean c (test c u ε * lap u.n) t) t := by
  have hq := pv_smooth hu
  have hp := hu.potential_smooth
  have hr := test_smooth hu ε
  have hb : smooth (stored c u ε) := smooth_comp (store_smooth _ _) hq
  have hzero := jac_cancel hp hb hu.periodicφ
    (periodic_comp _ (periodic_pv hu)) hu.zeroφ ht.le
  have hh : mean c (dt (stored c u ε) + jac u.φ (stored c u ε)) t =
      mean c (c.μ • (test c u ε * lap (u.pv c)) + (c.μ-c.D) • (test c u ε * lap u.n)) t := by
    apply mean_congr
    intro x hx y
    have hx' := Ioo_subset_Icc_self hx
    have h := congrArg (excursion c.G ε (u.pv c t x y) * ·) (pv_equation c u hu t ht x hx y)
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,jac,stored,
      chain_t (store_deriv c.G ε) hq ht.le hx',chain_x (store_deriv c.G ε) hq ht.le hx',
      chain_y (store_deriv c.G ε) hq ht.le hx']
    unfold test applyField
    unfold jac at h
    linarith only [h]
  rw [mean_add hb.dt (hp.jac hb) c ht.le, hzero, add_zero,
      mean_add ((hr.mul hq.lap).smul _) ((hr.mul hu.density_smooth.lap).smul _) c ht.le,
      mean_smul,mean_smul] at hh
  rw [← hh]
  exact hb.mean_deriv c ht

lemma clip_loss (hu : Solution c u .stressFree) (he : 0 < ε) (ht : 0 ≤ t) :
    mean c (test c u ε * lap (u.pv c)) t ≤ -gradSq c (test c u ε) t := by
  have hq := pv_smooth hu
  have hr := test_smooth hu ε
  rw [green hr hq (test_periodic hu ε) (periodic_pv hu) ((test_wall hu he).mul _) ht,
    gradSq, Pi.add_apply, normSq,normSq, neg_le_neg_iff]
  have aux {f g : Field} (hf : smooth f) (hg : smooth g)
      (hd : ∀ x ∈ Icc (0:ℝ) 1, ∀ y, f t x y = slope c.G ε (u.pv c t x y) * g t x y) :
      mean c (f*f) t ≤ mean c (f*g) t := by
    rw [← sub_nonneg, ← mean_sub (hf.mul hg) (hf.mul hf) c ht]
    apply mean_nonneg
    intro x hx y
    have hs := slope_bounds c.drop_pos he (u.pv c t x y)
    simp only [Pi.sub_apply,Pi.mul_apply,hd x hx]
    linarith only [mul_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)) (sq_nonneg (g t x y))]
  exact add_le_add
    (aux hr.dx hq.dx (fun _ hx y => chain_x (exc_deriv _ _) hq ht hx y))
    (aux hr.dy hq.dy (fun _ hx y => chain_y (exc_deriv _ _) hq ht hx y))

end Transport.Proofs.Clip
end
