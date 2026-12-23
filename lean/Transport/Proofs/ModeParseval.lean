/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ChannelVelocity
public import Transport.Proofs.Decay
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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
namespace Transport.Proofs.Channel

variable {f g h : Field} {c : Params} {t : ℝ} {u : Fields}

abbrev Index := ℤ × ℕ

def mode (c : Params) (f : Field) (t : ℝ) (p : Index) := sine (yCoef c f t p.1) p.2

def eigen (c : Params) (p : Index) := spectrum (p.2+1) |signedWave c p.1|

def dot (a b : ℂ) : ℝ := a.re*b.re + a.im*b.im

def baseZero (f : Field) (t : ℝ) := ∀ y, f t 0 y = 0

theorem y_base {m : ℤ} (hf0 : baseZero f t) (c : Params) : yCoef c f t m 0 = 0 := by
  rw [yCoef, fourierCoeffOn_eq_integral]
  simp [hf0 _]

theorem moments_exact (hf : smooth f) (c : Params) (ht : 0 ≤ t) :
    HasSum (moment c f t) (normSq c f t) := by
  let F (m : ℤ) (x : ℝ) := ‖yCoef c f t m x‖^2
  let G := zonal c (f*f) t
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  have hi (m : ℤ) : Integrable (F m) μ :=
    ((y_cont hf c ht m).norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hg : Integrable G μ := (zonal_cont ((hf.mul hf).slice c ht)).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self
  have hs : ∀ᵐ x ∂μ, HasSum (fun i => F i x) (G x) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun x hx => y_parseval c
      (hf.around ht (Ioc_subset_Icc_self hx))
  have htotal : Integrable (fun x => ∑' m, F m x) μ :=
    hg.congr (hs.mono fun _ h => h.tsum_eq.symm)
  have hh := hasSum_integral_of_dominated_convergence (μ := μ) (F := F) F
    (fun m => (hi m).aestronglyMeasurable)
    (fun m => Eventually.of_forall fun x => (Real.norm_of_nonneg (show 0 ≤ F m x by
      unfold F; positivity)).le)
    (hs.mono fun _ h => h.summable) htotal hs
  unfold normSq mean moment mass
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact hh

theorem mode_norm (hf : smooth f) (h0 : baseZero f t) (c : Params) (ht : 0 ≤ t) :
    HasSum (fun p => ‖mode c f t p‖^2) (normSq c f t) := by
  have hr (m : ℤ) : HasSum (fun i => ‖mode c f t (m,i)‖^2) (moment c f t m) := by
    simp only [mode,moment]
    exact sine_parseval (y_cont hf c ht m) (y_base (m := m) h0 c)
  have hy := moments_exact hf c ht
  have hs : Summable (fun p => ‖mode c f t p‖^2) :=
    (summable_prod_of_nonneg (f := fun p : ℤ × ℕ => ‖mode c f t p‖^2) (fun _ => sq_nonneg _)).mpr
      ⟨fun m => (hr m).summable, hy.summable.congr fun m => (hr m).tsum_eq.symm⟩
  have he := (hs.hasSum.prod_fiberwise hr).unique hy
  rw [← he]
  exact hs.hasSum

theorem sine_linear {F G H : ℝ → ℂ} (hf : ContinuousOn F (Icc 0 1)) (hg : ContinuousOn G (Icc 0 1))
    (hf0 : F 0 = 0) (hg0 : G 0 = 0) (r : ℂ)
    (he : ∀ x ∈ Icc (0:ℝ) 1, H x = F x + r*G x) (n : ℕ) :
    sine H n = sine F n + r*sine G n := by
  have hel : reflectCoef (-1) H ((n:ℤ)+1) =
      reflectCoef (-1) F ((n:ℤ)+1) + r * reflectCoef (-1) G ((n:ℤ)+1) := by
    apply coeff_linear (neg_lt_self zero_lt_one) (reflect_cont hf (by simp [hf0]))
      (reflect_cont hg (by simp [hg0]))
    intro z hz
    unfold reflect
    split
    · next h => rw [he _ ⟨(neg_pos.mpr h).le, neg_le.mpr hz.1⟩]; ring
    · next h => rw [he _ ⟨le_of_not_gt h,hz.2⟩]
  unfold sine
  rw [hel]
  ring

theorem mode_linear (hf : smooth f) (hg : smooth g) (hf0 : baseZero f t) (hg0 : baseZero g t)
    (ht : 0 ≤ t) (c : Params) (r : ℝ)
    (he : ∀ x ∈ Icc (0:ℝ) 1, ∀ y, h t x y = f t x y + r*g t x y) (p : Index) :
    mode c h t p = mode c f t p + (r:ℂ) * mode c g t p := by
  refine sine_linear (y_cont hf c ht _) (y_cont hg c ht _) (y_base hf0 c) (y_base hg0 c) _ ?_ _
  intro x hx
  unfold yCoef
  apply coeff_linear c.period_pos (Complex.continuous_ofReal.comp (hf.around ht hx)).continuousOn
    (Complex.continuous_ofReal.comp (hg.around ht hx)).continuousOn
  intro y _
  simp [he x hx]

theorem mode_pair (hf : smooth f) (hg : smooth g) (hf0 : baseZero f t) (hg0 : baseZero g t)
    (c : Params) (ht : 0 ≤ t) :
    HasSum (fun p => dot (mode c f t p) (mode c g t p)) (mean c (f*g) t) := by
  have hn : baseZero (f+g) t := fun y => by simp [hf0 y,hg0 y]
  have hsum := (((mode_norm (hf.add hg) hn c ht).sub (mode_norm hf hf0 c ht)).sub
    (mode_norm hg hg0 c ht)).div_const 2
  have he : (normSq c (f+g) t - normSq c f t - normSq c g t)/2 = mean c (f*g) t := by
    unfold normSq
    rw [add_mul, mul_add, mul_add, mean_add ((hf.mul hf).add (hf.mul hg))
      ((hg.mul hf).add (hg.mul hg)) c ht,mean_add (hf.mul hf) (hf.mul hg) c ht,
      mean_add (hg.mul hf) (hg.mul hg) c ht,mul_comm g f]
    ring
  rw [he] at hsum
  refine hsum.congr_fun fun p => ?_
  rw [mode_linear (h := f+g) hf hg hf0 hg0 ht c 1 (fun _ _ _ => by simp) p]
  simp only [Complex.ofReal_one,one_mul,dot,Complex.sq_norm, Complex.normSq_apply,
    Complex.add_re,Complex.add_im]
  ring

end Transport.Proofs.Channel
