/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ModeForce
public import Transport.Proofs.MasterWindow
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
open scoped ContDiff Topology ComplexConjugate
namespace Transport.Proofs.Master
open Channel

variable {f g h : Field} {c : Params} {t : ℝ} {u : Fields} {m : ℤ} {P : Profile}

/- Projection and radial multiplication preserve continuity. This form of Parseval
only needs that regularity and the value at the left wall. -/
private lemma on_cell (hf : Regular f) (c : Params) (ht : 0 ≤ t) :
    ContinuousOn (sectionAt f t) (cell c) :=
  hf.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hp => ⟨ht,hp.1,mem_univ _⟩)

private lemma along_radius (hf : Regular f) (ht : 0 ≤ t) (y : ℝ) :
    ContinuousOn (fun x => f t x y) (Icc 0 1) :=
  hf.comp (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
    (fun _ hx => ⟨ht,hx,mem_univ _⟩)

private def integrand (c : Params) (f : Field) (t : ℝ) (m : ℤ) (x y : ℝ) :=
  fourier (-m) (y : AddCircle c.Ly) * (f t x y : ℂ)

private theorem coef_int (c : Params) (f : Field) (t : ℝ) (m : ℤ) (x : ℝ) :
    yCoef c f t m x =
      ((1 / c.Ly : ℝ) : ℂ) * ∫ y in Icc (0:ℝ) c.Ly, integrand c f t m x y := by
  rw [yCoef, fourierCoeffOn_eq_integral, sub_zero, Complex.real_smul, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le c.period_pos.le]
  rfl

private theorem integrable_y {x : ℝ} (hf : Regular f) (c : Params) (ht : 0 ≤ t)
    (hx : x ∈ Icc (0:ℝ) 1) (m : ℤ) :
    IntegrableOn (integrand c f t m x) (Icc 0 c.Ly) := by
  exact (((map_continuous (fourier (-m))).comp (AddCircle.continuous_mk' c.Ly)).mul
    (Complex.continuous_ofReal.comp (regular_slice hf ht hx))).integrableOn_Icc

private theorem uniform_y (hf : Regular f) (c : Params) (ht : 0 ≤ t) (m : ℤ) :
    ∃ B : ℝ, ∀ y ∈ Icc 0 c.Ly, ∀ x ∈ Icc (0:ℝ) 1, ‖integrand c f t m x y‖ ≤ B := by
  obtain ⟨B,h⟩ := (cell_compact c).exists_bound_of_continuousOn (on_cell hf c ht)
  refine ⟨B,fun y hy x hx => ?_⟩
  rw [integrand,norm_mul,fourier_apply,Circle.norm_coe,one_mul,Complex.norm_real]
  exact h (x,y) ⟨hx,hy⟩

theorem regular_y_cont (hf : Regular f) (c : Params) (ht : 0 ≤ t) (m : ℤ) :
    ContinuousOn (yCoef c f t m) (Icc 0 1) := by
  obtain ⟨B,hB⟩ := uniform_y hf c ht m
  intro x hx
  rw [ContinuousWithinAt, show yCoef c f t m = _ from funext (coef_int c f t m)]
  apply Tendsto.const_mul
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_
    (continuousOn_const.integrableOn_Icc) ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz using
      (integrable_y hf c ht hz m).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (ae_restrict_mem measurableSet_Icc).mono (fun y hy => hB y hy z hz)
  · apply Eventually.of_forall
    intro y
    exact (Complex.continuous_ofReal.comp_continuousOn (along_radius hf ht y)).const_mul
      (fourier (-m) (y : AddCircle c.Ly)) x hx

private theorem moments_exact (hf : Regular f) (c : Params) (ht : 0 ≤ t) :
    HasSum (moment c f t) (normSq c f t) := by
  let F (m : ℤ) (x : ℝ) := ‖yCoef c f t m x‖^2
  let G := zonal c (f*f) t
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  have hi (m : ℤ) : Integrable (F m) μ :=
    ((regular_y_cont hf c ht m).norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hg : Integrable G μ := (zonal_cont (on_cell (hf.prod hf) c ht)).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self
  have hs : ∀ᵐ x ∂μ, HasSum (fun i => F i x) (G x) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun x hx => y_parseval c
      (regular_slice hf ht (Ioc_subset_Icc_self hx))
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

theorem regular_norm_sum (hf : Regular f) (h0 : baseZero f t) (c : Params) (ht : 0 ≤ t) :
    HasSum (fun p => ‖mode c f t p‖^2) (normSq c f t) := by
  have hr (m : ℤ) : HasSum (fun i => ‖mode c f t (m,i)‖^2) (moment c f t m) := by
    simp only [mode,moment]
    exact sine_parseval (regular_y_cont hf c ht m) (y_base (m := m) h0 c)
  have hy := moments_exact hf c ht
  have hs : Summable (fun p => ‖mode c f t p‖^2) :=
    (summable_prod_of_nonneg (f := fun p : ℤ × ℕ => ‖mode c f t p‖^2) (fun _ => sq_nonneg _)).mpr
      ⟨fun m => (hr m).summable, hy.summable.congr fun m => (hr m).tsum_eq.symm⟩
  have he := (hs.hasSum.prod_fiberwise hr).unique hy
  rw [← he]
  exact hs.hasSum

theorem regular_linear (hf : Regular f) (hg : Regular g) (hf0 : baseZero f t) (hg0 : baseZero g t)
    (ht : 0 ≤ t) (c : Params) (r : ℝ)
    (he : ∀ x ∈ Icc (0:ℝ) 1, ∀ y, h t x y = f t x y + r*g t x y) (p : Index) :
    mode c h t p = mode c f t p + (r:ℂ) * mode c g t p := by
  refine sine_linear (regular_y_cont hf c ht _) (regular_y_cont hg c ht _) (y_base hf0 c) (y_base hg0 c) _ ?_ _
  intro x hx
  unfold yCoef
  apply coeff_linear c.period_pos (Complex.continuous_ofReal.comp (regular_slice hf ht hx)).continuousOn
    (Complex.continuous_ofReal.comp (regular_slice hg ht hx)).continuousOn
  intro y _
  simp [he x hx]

theorem regular_pair (hf : Regular f) (hg : Regular g) (hf0 : baseZero f t) (hg0 : baseZero g t)
    (c : Params) (ht : 0 ≤ t) :
    HasSum (fun p => realPair (mode c f t p) (mode c g t p)) (mean c (f*g) t) := by
  have hn : baseZero (f+g) t := fun y => by simp [hf0 y,hg0 y]
  have hsum := (((regular_norm_sum (f := f+g) (hf.add hg) hn c ht).sub (regular_norm_sum hf hf0 c ht)).sub
    (regular_norm_sum hg hg0 c ht)).div_const 2
  have he : (normSq c (f+g) t - normSq c f t - normSq c g t)/2 = mean c (f*g) t := by
    unfold normSq
    rw [add_mul, mul_add, mul_add, regular_add (f := f*f+f*g) (g := g*f+g*g) ((hf.prod hf).add (hf.prod hg))
      ((hg.prod hf).add (hg.prod hg)) c ht,regular_add (hf.prod hf) (hf.prod hg) c ht,
      regular_add (hg.prod hf) (hg.prod hg) c ht,mul_comm g f]
    ring
  rw [he] at hsum
  refine hsum.congr_fun fun p => ?_
  rw [regular_linear (h := f+g) hf hg hf0 hg0 ht c 1 (fun _ _ _ => by simp) p]
  simp only [Complex.ofReal_one,one_mul,realPair,Complex.sq_norm, Complex.normSq_apply,
    Complex.add_re,Complex.add_im]
  ring

end Transport.Proofs.Master
