/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ExactEnergy
public import Transport.Proofs.ExcursionDecay
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Transport.Proofs

namespace Overshoot
open Clip Master
variable {ε x t : ℝ} {c : Params} {u : Fields} {f : Field}

/-- E is the primitive of a smooth approximation of the positive part. -/
def E (ε : ℝ) := primitive (excess ε)
def pos (f : Field) : Field := fun t x y => max (f t x y) 0
def smoothPos (ε : ℝ) (f : Field) := applyField (excess ε) f
def mass (c : Params) (ε : ℝ) (f : Field) (t : ℝ) :=
  2 * mean c (applyField (E ε) f) t

lemma smooth_excess (ε : ℝ) : ContDiff ℝ ∞ (excess ε) := primitive_smooth (ramp_smooth ε)
lemma smooth_E (ε : ℝ) : ContDiff ℝ ∞ (E ε) := primitive_smooth (smooth_excess ε)
lemma deriv_E (ε x : ℝ) : HasDerivAt (E ε) (excess ε x) x :=
  primitive_deriv (smooth_excess ε).continuous x

lemma bracket (hε : 0 < ε) (x : ℝ) :
    (1-ε)*(max x 0)^2-ε ≤ 2*E ε x ∧ 2*E ε x ≤ (max x 0)^2 ∧
      (1-ε)*(max x 0)^2-ε ≤ excess ε x ^ 2 := by
  rcases le_total x 0 with hx|hx
  · have hz : E ε x = 0 := by
      rw [E,primitive,intervalIntegral.integral_symm]
      have heq : (∫ z in x..0, excess ε z) = ∫ _ in x..0, (0:ℝ) :=
        intervalIntegral.integral_congr_Ioo_of_le hx fun _ h => excess_zero hε h.2.le
      simp [heq]
    rw [max_eq_right hx,hz,excess_zero hε hx]
    constructor
    · linarith
    · constructor <;> linarith
  rw [max_eq_left hx]
  have hi := (smooth_excess ε).continuous.intervalIntegrable (μ := volume) 0 x
  have hi' : IntervalIntegrable (fun z => z) volume 0 x := continuous_id.intervalIntegrable _ _
  have h1 : (∫ z in (0:ℝ)..x, z - ε) ≤ E ε x :=
    intervalIntegral.integral_mono_on hx (hi'.sub intervalIntegrable_const) hi
      (fun _ hz => (excess_bounds hε hz.1).2.2)
  have h2 : E ε x ≤ ∫ z in (0:ℝ)..x, z :=
    intervalIntegral.integral_mono_on hx hi hi' (fun _ hz => (excess_bounds hε hz.1).2.1)
  rw [intervalIntegral.integral_sub hi' intervalIntegrable_const,intervalIntegral.integral_const,
    smul_eq_mul,integral_id] at h1
  rw [integral_id] at h2
  have h3 := mul_nonneg hε.le (sq_nonneg (x-1))
  have h4 := mul_le_mul_of_nonneg_left (excess_bounds hε hx).2.2 hx
  exact ⟨by linarith only [h1,h3],by linarith only [h2],
    by linarith only [h3,h4,sq_nonneg (x-excess ε x)]⟩

lemma pos_regular (hf : smooth f) : Regular (pos f) :=
  hf.cont.sup (continuousOn_const (c := 0))

lemma mass_bounds (c : Params) (hf : smooth f) (hε : 0 < ε) (ht : 0 ≤ t) :
    (1-ε)*normSq c (pos f) t - ε ≤ mass c ε f t ∧
      mass c ε f t ≤ normSq c (pos f) t ∧
      (1-ε)*normSq c (pos f) t - ε ≤ normSq c (smoothPos ε f) t := by
  have hp := pos_regular hf
  have hr : smooth (smoothPos ε f) := smooth_comp (smooth_excess _) hf
  have he := smooth_comp (smooth_E ε) hf
  let g := (1-ε) • (pos f * pos f) - flat ε
  have hg : Regular g := ((hp.prod hp).scale _).diff (flat_regular _)
  have heq : (1-ε)*normSq c (pos f) t - ε = mean c g t := by
    unfold g
    rw [regular_sub ((hp.prod hp).scale _) (flat_regular _) c ht,
      mean_smul,mean_flat]
    rfl
  rw [heq,mass,← mean_smul]
  refine ⟨mean_compare hg (he.smul _).cont c ht ?_,
    mean_compare (he.smul _).cont (hp.prod hp) c ht ?_,
    mean_compare hg (hr.mul hr).cont c ht ?_⟩
  · intro x _ y
    simpa only [g,pos,flat,applyField,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.sub_apply,sq]
      using! (bracket hε (f t x y)).1
  · intro x _ y
    simpa only [pos,applyField,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,sq]
      using! (bracket hε (f t x y)).2.1
  · intro x _ y
    simpa only [g,pos,flat,applyField,smoothPos,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,
      Pi.sub_apply,sq] using! (bracket hε (f t x y)).2.2

end Overshoot

end Transport.Proofs
end
