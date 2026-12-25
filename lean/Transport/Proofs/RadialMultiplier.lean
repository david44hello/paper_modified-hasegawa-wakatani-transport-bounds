/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.RadialDensity
public import Transport.Proofs.RadialMeasure
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace Transport.Proofs
namespace RadialForm
open RadialL2 Onset
open scoped ComplexConjugate

variable {v w : ℝ → ℂ} {p : ℝ → ℝ} {N : ℕ}

variable {P : Operator}

lemma weight_mem (hp : Weight.Admissible p) :
    MemLp (fun x => (p x:ℂ)) ⊤ RadialL2.measure := by
  obtain ⟨B,_,hB⟩ := Radial.upper_bound hp
  refine memLp_top_of_bound
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hp.1.aestronglyMeasurable) B ?_
  exact hB.mono fun x hx => by
    rw [Complex.norm_real,Real.norm_of_nonneg hx.1]
    exact hx.2

def multiply (hp : Weight.Admissible p) : Operator :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL RadialL2.measure ⊤ 2 2 ((weight_mem hp).toLp _)

lemma multiply_spec (hp : Weight.Admissible p) : Multiplies p (multiply hp) := by
  intro V
  refine ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
    ((weight_mem hp).toLp _) V).trans ?_
  filter_upwards [(weight_mem hp).coeFn_toLp] with x hx
  rw [hx]
  rfl

lemma product_bound (hp : Weight.Admissible p) (hP : Multiplies p P)
    (B : ℝ) (hb : 0 ≤ B) (hB : ∀ᵐ x ∂RadialL2.measure, p x ≤ B) : ‖P‖ ≤ B := by
  refine P.opNorm_le_bound hb fun V => Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hP V,Radial.positive_ae hp,hB] with x hx h0 h1
  rw [hx,norm_mul,Complex.norm_real,Real.norm_of_nonneg h0]
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

lemma product_self (hP : Multiplies p P) : IsSelfAdjoint P := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro V W
  change inner ℂ (P V) W = inner ℂ V (P W)
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hP V,hP W] with x hv hw
  rw [hv,hw,RCLike.inner_apply,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

lemma quad_eq (p : ℝ → ℝ) (v : ℝ → ℂ) :
    quadratic p v = ∫ x, p x * ‖v x‖^2 ∂RadialL2.measure := Radial.interval_eq _

lemma quad_congr (p : ℝ → ℝ) (h : v =ᵐ[RadialL2.measure] w) :
    quadratic p v = quadratic p w := by
  rw [quad_eq,quad_eq]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

lemma product_form (hP : Multiplies p P) (V : Space) :
    Integrable (fun x => p x * ‖V x‖^2) RadialL2.measure ∧
    (inner ℂ V (P V)).re = quadratic p V := by
  have hi := L2.integrable_inner (𝕜 := ℂ) V (P V)
  have he : (fun x => (inner ℂ (V x) (P V x)).re) =ᵐ[RadialL2.measure]
      fun x => p x * ‖V x‖^2 := by
    filter_upwards [hP V] with x hx
    rw [hx,RCLike.inner_apply,mul_assoc,Complex.re_ofReal_mul,← RCLike.inner_apply]
    exact congrArg (fun r => p x * r) (inner_self_eq_norm_sq (𝕜 := ℂ) (V x))
  refine ⟨hi.re.congr he,?_⟩
  rw [quad_eq,← integral_congr_ae he,L2.inner_def]
  exact (integral_re hi).symm

lemma weighted_integrable (hp : Weight.Admissible p) (hv : MemLp v 2 RadialL2.measure) :
    Integrable (fun x => p x * ‖v x‖^2) RadialL2.measure := by
  refine (product_form (multiply_spec hp) (hv.toLp v)).1.congr ?_
  filter_upwards [hv.coeFn_toLp] with x hx
  rw [hx]

lemma form_limit (hP : Multiplies p P) (hv : MemLp v 2 RadialL2.measure) :
    Tendsto (fun N => quadratic p (truncation v N)) atTop (𝓝 (quadratic p v)) := by
  have h := poly_limit hv
  have ht := h.inner (𝕜 := ℂ) ((P.continuous.tendsto _).comp h)
  have he := (product_form hP (hv.toLp v)).2.trans (quad_congr p hv.coeFn_toLp)
  rw [← he]
  refine ((Complex.continuous_re.tendsto _).comp ht).congr' (Eventually.of_forall fun N => ?_)
  exact (product_form hP (poly N (sineCoeff v))).2.trans (quad_congr p (poly_ae N (sineCoeff v)))

end RadialForm
open RadialForm

theorem radial_multiplier (p : ℝ → ℝ) (hp : Weight.Admissible p) :
    ∃! P : RadialL2.Operator, RadialL2.Multiplies p P := by
  refine ⟨multiply hp,multiply_spec hp,fun P hP => ?_⟩
  exact ContinuousLinearMap.ext fun V => Lp.ext ((hP V).trans (multiply_spec hp V).symm)

theorem radial_multiplier_form (p : ℝ → ℝ) (hp : Weight.Admissible p)
    (P : RadialL2.Operator) (hP : RadialL2.Multiplies p P) :
    IsSelfAdjoint P ∧
    (∀ B : ℝ, 0 ≤ B → (∀ᵐ x ∂RadialL2.measure, p x ≤ B) → ‖P‖ ≤ B) ∧
    (∀ q : ℝ → ℝ, p =ᵐ[RadialL2.measure] q → RadialL2.Multiplies q P) ∧
    ∀ v : RadialL2.Space, 0 ≤ (inner ℂ v (P v)).re ∧
      (inner ℂ v (P v)).re = RadialL2.quadratic p v := by
  refine ⟨product_self hP,product_bound hp hP,?_,fun v => ⟨?_,(product_form hP v).2⟩⟩
  · intro q he v
    refine (hP v).trans ?_
    filter_upwards [he] with x hx
    rw [hx]
  · rw [(product_form hP v).2,quad_eq]
    exact integral_nonneg_of_ae ((Radial.positive_ae hp).mono
      (fun _ hx => mul_nonneg hx (sq_nonneg _)))

theorem radial_weighted_limit (p : ℝ → ℝ) (hp : Weight.Admissible p)
    (v : ℝ → ℂ) (hv : MemLp v 2 RadialL2.measure) :
    Integrable (fun x => p x * ‖v x‖^2) RadialL2.measure ∧
    Tendsto (fun N => RadialL2.quadratic p (RadialL2.truncation v N))
      atTop (𝓝 (RadialL2.quadratic p v)) := by
  exact ⟨weighted_integrable hp hv,form_limit (multiply_spec hp) hv⟩

end Transport.Proofs
end
