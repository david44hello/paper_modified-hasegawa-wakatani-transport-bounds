/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SharedMoments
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
namespace Shared
open SkewFlux SharedSpectrum Master
open scoped ComplexConjugate

variable {c : Params} {u : Fields} {p : ℝ → ℝ} {t x T β γ : ℝ} {f g : Field} {m : ℤ}

lemma cost_formula (c : Params) (r : ℝ) :
    minimumCost c r = c.μ*(π^2+r)^2 + c.α*(1+(π^2+r)) := rfl

lemma minimum_pos (c : Params) (hr : 0 ≤ x) : 0 < minimumCost c x := by
  rw [cost_formula]
  have := c.visc_pos
  have := c.coupling_nonneg
  positivity

lemma minimum_le (c : Params) (z : Index) : minimumCost c (kSq c z) ≤ M c z := by
  rw [cost_formula,M_formula]
  have hv := c.visc_pos
  have ha := c.coupling_nonneg
  have hk : 0 ≤ kSq c z := sq_nonneg _
  have h := s_ge c z
  gcongr

lemma convex_cost (c : Params) : ConvexOn ℝ (Ici 0) (minimumCost c) := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul,cost_formula]
  have h : 0 ≤ c.μ*a*b*(x-y)^2 := by have := c.visc_pos; positivity
  rw [show b = 1-a by linarith only [hab]] at h ⊢
  linarith only [h]

/-- The quadratic remainder is nonnegative at each measured frequency.
The tangent is taken at the mean of the distribution under consideration. -/
lemma tangent_lower (c : Params) (r t : ℝ) :
    minimumCost c r + (2*c.μ*(π^2+r)+c.α)*(t-r) ≤ minimumCost c t := by
  rw [cost_formula,cost_formula]
  linarith only [mul_nonneg c.visc_pos.le (sq_nonneg (t-r))]

lemma jensen_sum {w : Index → ℝ} {r : ℝ} (hn : ∀ z, 0 ≤ w z)
    (hw : HasSum w 1) (hr : HasSum (fun z => kSq c z * w z) r)
    (hs : Summable (fun z => minimumCost c (kSq c z)*w z)) :
    minimumCost c r ≤ ∑' z, minimumCost c (kSq c z)*w z := by
  have h := (hw.mul_left (minimumCost c r)).add
    ((hr.sub (hw.mul_left r)).mul_left (2*c.μ*(π^2+r)+c.α))
  rw [mul_one,mul_one,sub_self,mul_zero,add_zero] at h
  refine hasSum_le (fun z => ?_) h hs.hasSum
  simpa only [add_mul,sub_mul,mul_assoc] using
    mul_le_mul_of_nonneg_right (tangent_lower c r (kSq c z)) (hn z)

lemma root_mean {a b : ℝ} (ha : 0 < a) :
    √(a*b) = a*√(b/a) := by
  rw [show a*b = a^2*(b/a) by field_simp,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha.le]

end Shared
open Shared SharedSpectrum

theorem shared_convex (c : Params) :
    ConvexOn ℝ (Ici 0) (SharedSpectrum.minimumCost c) ∧
    ∀ z, 0 < SharedSpectrum.minimumCost c (SharedSpectrum.kSq c z) ∧
      SharedSpectrum.minimumCost c (SharedSpectrum.kSq c z) ≤ SharedSpectrum.M c z := by
  exact ⟨convex_cost c,fun z => ⟨minimum_pos c (sq_nonneg _),minimum_le c z⟩⟩

theorem shared_jensen (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (T : ℝ) (hT : 0 < T) (hx : 0 < SharedSpectrum.X c u T) :
    let X := SharedSpectrum.X c u T
    let Y := SharedSpectrum.Y c u T
    let r := Y/X
    let w := fun z => SharedSpectrum.Z c u T z / X
    let m := SharedSpectrum.minimumCost c
    0 ≤ r ∧ HasSum w 1 ∧ HasSum (fun z => SharedSpectrum.kSq c z * w z) r ∧
    Summable (fun z => m (SharedSpectrum.kSq c z)*w z) ∧
    m r ≤ (∑' z, m (SharedSpectrum.kSq c z)*w z) ∧
    X*m r ≤ Variant.Q c u T ∧ √(X*Y) = X*√r ∧
    √(X*Y) ≤ Variant.Q c u T * √r / m r := by
  obtain ⟨hn,hs,hs',hQ,_,hy,_⟩ := shared_moments c u hu T hT
  intro X Y r w m
  have hr : 0 ≤ r := div_nonneg hy hx.le
  have hw : HasSum w 1 := by
    have h := hs.div_const X
    rw [show SharedSpectrum.X c u T / X = 1 from div_self hx.ne'] at h
    exact h
  have hk : HasSum (fun z => kSq c z * w z) r := by
    refine (hs'.div_const X).congr_fun fun z => ?_
    exact (mul_div_assoc _ _ _).symm
  have hpos (z) : 0 ≤ w z := div_nonneg (hn z) hx.le
  have hsum : HasSum (fun z => M c z * w z) (Variant.Q c u T / X) :=
    (hQ.div_const X).congr_fun fun z => (mul_div_assoc _ _ _).symm
  have hle (z) : m (kSq c z) * w z ≤ M c z * w z :=
    mul_le_mul_of_nonneg_right (minimum_le c z) (hpos z)
  have hsM : Summable (fun z => m (kSq c z)*w z) :=
    Summable.of_nonneg_of_le (fun z => mul_nonneg (minimum_pos c (sq_nonneg _)).le
      (hpos z)) hle hsum.summable
  have hj := jensen_sum hpos hw hk hsM
  have hb : X*m r ≤ Variant.Q c u T :=
    (le_div_iff₀' hx).mp (hj.trans (hasSum_le hle hsM.hasSum hsum))
  refine ⟨hr,hw,hk,hsM,hj,hb,root_mean hx,?_⟩
  rw [root_mean hx,le_div_iff₀ (minimum_pos c hr),mul_right_comm]
  exact mul_le_mul_of_nonneg_right hb (sqrt_nonneg _)

end Transport.Proofs
end
