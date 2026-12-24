/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
open Real Set MeasureTheory
open scoped ContDiff
namespace Transport.Proofs.Clip

def primitive (r : ℝ → ℝ) (x : ℝ) := ∫ y in (0:ℝ)..x, r y
def ramp (ε : ℝ) (x : ℝ) := Real.smoothTransition (x/ε)
def excess (ε : ℝ) := primitive (ramp ε)
def excursion (G ε x : ℝ) := excess ε x - excess ε (-G-x)
def slope (G ε x : ℝ) := ramp ε x + ramp ε (-G-x)
def storage (G ε : ℝ) := primitive (excursion G ε)

lemma primitive_deriv {r : ℝ → ℝ} (hr : Continuous r) (x : ℝ) :
    HasDerivAt (primitive r) (r x) x :=
  intervalIntegral.integral_hasDerivAt_right (hr.intervalIntegrable _ _)
    hr.aestronglyMeasurable.stronglyMeasurableAtFilter hr.continuousAt

lemma primitive_smooth {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) : ContDiff ℝ ∞ (primitive r) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (primitive_deriv hr.continuous x).differentiableAt, ?_⟩
  rwa [show deriv (primitive r) = r from funext fun x => (primitive_deriv hr.continuous x).deriv]

lemma ramp_smooth (ε : ℝ) : ContDiff ℝ ∞ (ramp ε) := by
  exact Real.smoothTransition.contDiff.comp (contDiff_id.div_const ε)

lemma exc_smooth (G ε : ℝ) : ContDiff ℝ ∞ (excursion G ε) := by
  have hs : ContDiff ℝ ∞ (excess ε) := primitive_smooth (ramp_smooth ε)
  exact hs.sub (hs.comp (contDiff_const.sub contDiff_id))

lemma store_smooth (G ε : ℝ) : ContDiff ℝ ∞ (storage G ε) :=
  primitive_smooth (exc_smooth G ε)

lemma exc_deriv (G ε x : ℝ) : HasDerivAt (excursion G ε) (slope G ε x) x := by
  have hd := primitive_deriv (ramp_smooth ε).continuous
  have h := (hd x).sub ((hd (-G-x)).comp x ((hasDerivAt_id' x).const_sub (-G)))
  simpa [excursion, excess, slope, Function.comp_def] using! h

lemma store_deriv (G ε x : ℝ) : HasDerivAt (storage G ε) (excursion G ε x) x :=
  primitive_deriv (exc_smooth G ε).continuous x

variable {G ε x : ℝ}

lemma ramp_zero (he : 0 < ε) (hx : x ≤ 0) : ramp ε x = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx he.le)

lemma slope_bounds (hG : 0 < G) (he : 0 < ε) (x : ℝ) : slope G ε x ∈ Icc (0:ℝ) 1 := by
  refine ⟨add_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),?_⟩
  unfold slope
  rcases le_total x 0 with h|h
  · rw [ramp_zero he h, zero_add]
    exact smoothTransition.le_one _
  · rw [ramp_zero he (by linarith : -G-x ≤ 0), add_zero]
    exact smoothTransition.le_one _

lemma excess_zero (he : 0 < ε) (hx : x ≤ 0) : excess ε x = 0 := by
  unfold excess primitive
  rw [intervalIntegral.integral_symm]
  have h : (∫ y in x..0, ramp ε y) = ∫ _ in x..0, (0:ℝ) :=
    intervalIntegral.integral_congr_Ioo_of_le hx fun _ hy => ramp_zero he hy.2.le
  simp [h]

lemma exc_zero (he : 0 < ε) (hx : x ∈ Icc (-G) 0) : excursion G ε x = 0 := by
  rw [excursion,excess_zero he hx.2,excess_zero he (sub_nonpos.mpr hx.1),sub_zero]

lemma excess_bounds (he : 0 < ε) (hx : 0 ≤ x) :
    0 ≤ excess ε x ∧ excess ε x ≤ x ∧ x-ε ≤ excess ε x := by
  have h := (ramp_smooth ε).continuous
  have hi := h.intervalIntegrable (μ := volume)
  have hp : ∀ a b : ℝ, a ≤ b → 0 ≤ ∫ y in a..b, ramp ε y :=
    fun _ _ hab => intervalIntegral.integral_nonneg_of_forall hab fun _ => smoothTransition.nonneg _
  refine ⟨hp 0 x hx,?_,?_⟩
  · have hl : (∫ y in (0:ℝ)..x, ramp ε y) ≤ (∫ _ in (0:ℝ)..x, (1:ℝ)) :=
      intervalIntegral.integral_mono_on hx (hi _ _) intervalIntegrable_const
        fun _ _ => smoothTransition.le_one _
    simpa [excess,primitive] using hl
  · rcases le_total x ε with hl|hl
    · exact (sub_nonpos.mpr hl).trans (hp _ _ hx)
    have hr : (∫ y in ε..x, ramp ε y) = ∫ _ in ε..x, (1:ℝ) :=
      intervalIntegral.integral_congr_Ioo_of_le hl fun y hy =>
        smoothTransition.one_of_one_le ((one_le_div he).mpr hy.1.le)
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hr
    unfold excess primitive
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 ε) (hi ε x), hr]
    exact le_add_of_nonneg_left (hp _ _ he.le)

lemma remainder (hG : 0 < G) (he : 0 < ε) (x : ℝ) :
    |x - excursion G ε x + G/2| ≤ G/2 + ε := by
  unfold excursion
  rw [abs_le]
  rcases le_total 0 x with hx|hx
  · rw [excess_zero he (by linarith : -G-x ≤ 0)]
    obtain ⟨_,hu,hl⟩ := excess_bounds he hx
    constructor <;> linarith
  rw [excess_zero he hx]
  rcases le_total 0 (-G-x) with hl|hl
  · obtain ⟨_,hu,hd⟩ := excess_bounds he hl
    constructor <;> linarith
  · rw [excess_zero he hl]
    constructor <;> linarith

lemma store_bounds (hG : 0 < G) (he : 0 < ε) (x : ℝ) :
    0 ≤ storage G ε x ∧ storage G ε x ≤ x^2 := by
  have hi := (exc_smooth G ε).continuous.intervalIntegrable (μ := volume)
  unfold storage primitive
  rcases le_total 0 x with hx|hx
  · have hb : ∀ y ∈ Icc 0 x, excursion G ε y ∈ Icc 0 x := by
      intro y hy
      rw [excursion,excess_zero he (by linarith [hy.1] : -G-y ≤ 0), sub_zero]
      exact ⟨(excess_bounds he hy.1).1,(excess_bounds he hy.1).2.1.trans hy.2⟩
    refine ⟨intervalIntegral.integral_nonneg hx (fun y hy => (hb y hy).1),?_⟩
    have hu := intervalIntegral.integral_mono_on hx (hi 0 x)
      (intervalIntegrable_const (c := x)) (fun y hy => (hb y hy).2)
    simpa [sq] using hu
  · have hb : ∀ y ∈ Icc x 0, excursion G ε y ∈ Icc x 0 := by
      intro y hy
      rw [excursion,excess_zero he hy.2]
      rcases le_total 0 (-G-y) with hz|hz
      · obtain ⟨hp,hu,_⟩ := excess_bounds he hz
        exact ⟨by linarith [hy.1], by linarith⟩
      · rw [excess_zero he hz]
        exact ⟨by linarith,by linarith⟩
    have hl := intervalIntegral.integral_mono_on hx (intervalIntegrable_const (c := x))
      (hi x 0) (fun y hy => (hb y hy).1)
    have hu := intervalIntegral.integral_mono_on hx (hi x 0)
      (intervalIntegrable_const (c := (0:ℝ))) (fun y hy => (hb y hy).2)
    rw [intervalIntegral.integral_symm]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero,zero_sub,neg_mul] at hl hu
    constructor <;> linarith

end Transport.Proofs.Clip
end
