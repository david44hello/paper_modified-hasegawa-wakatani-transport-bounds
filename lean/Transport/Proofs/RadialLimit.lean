/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.RadialMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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
namespace Radial
open Master Clip Channel

variable {c : Params} {u : Fields} {p : ℝ → ℝ} {t x T β γ : ℝ} {f g : Field} {m : ℤ}

variable {F : ℝ → ℂ} {v : ℕ → ℂ}

lemma polynomial_cont (N : ℕ) (v : ℕ → ℂ) : Continuous (Weight.polynomial N v) := by
  unfold Weight.polynomial
  fun_prop

lemma polynomial_bound (hv : Summable (fun i => ‖v i‖)) (N : ℕ) (x : ℝ) :
    ‖Weight.polynomial N v x‖ ≤ √2*(∑' i, ‖v i‖) := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range N, √2*‖v i‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (sqrt_nonneg _) (Real.abs_sin_le_one _)) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hv.sum_le_tsum _ (fun _ _ => norm_nonneg _)) (sqrt_nonneg _)

/-- The ordinary sine partial sums also converge in the weighted quadratic integral. -/
theorem polynomial_limit (hp : Weight.Admissible p)
    (hv : Summable (fun i => ‖v i‖))
    (h : ∀ x ∈ Icc (0:ℝ) 1, Tendsto (fun N => Weight.polynomial N v x) atTop (𝓝 (F x))) :
    Tendsto (fun N => ∫ x in (0:ℝ)..1, p x*‖Weight.polynomial N v x‖^2)
      atTop (𝓝 (∫ x, p x*‖F x‖^2 ∂interval)) := by
  simp_rw [interval_eq]
  let B := √2*(∑' i, ‖v i‖)
  apply tendsto_integral_of_dominated_convergence (fun x => ‖p x‖*B^2)
  · intro N
    exact (hp.1.mul_continuousOn ((polynomial_cont N v).norm.pow 2).continuousOn
      isCompact_Icc).aestronglyMeasurable
  · exact hp.1.norm.mul_const _
  · intro N
    apply Eventually.of_forall
    intro x
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (polynomial_bound hv N x) 2) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact ((h x hx).norm.pow 2).const_mul (p x)

def moment (c : Params) (f : Field) (t : ℝ) (p : ℝ → ℝ) (m : ℤ) :=
  ∫ x, p x*‖yCoef c (fluct c f) t m x‖^2 ∂interval

lemma sine_limit (hp : Weight.Admissible p) (hf : smooth f) (h0 : WallZero f)
    (pf : PeriodicY c f) (ht : 0 ≤ t) (hm : m ≠ 0) :
    Tendsto (fun N => ∫ x in (0:ℝ)..1,
      p x*‖Weight.polynomial N (fun i => mode c f t (m,i)) x‖^2)
      atTop (𝓝 (Radial.moment c f t p m)) := by
  apply polynomial_limit hp (radial_summable hf h0 c ht m)
  intro x hx
  rw [y_fluct hf pf ht hx hm]
  have hs : Summable (sine (yCoef c f t m)) :=
    (summable_norm_iff.mp (radial_summable hf h0 c ht m))
  exact (sine_reconstruct (y_cont hf c ht m) (y_wall _ h0 ht (by simp) m)
    (y_wall _ h0 ht (by simp) m) hs hx).tendsto_sum_nat

theorem sum_moment (hp : Weight.Admissible p) (hf : Regular f) (ht : 0 ≤ t) (c : Params) :
    HasSum (Radial.moment c f t p) (mean c (radialWeight p (fluct c f*fluct c f)) t) := by
  let v := fluct c f
  let F (m : ℤ) (x : ℝ) := p x * ‖yCoef c v t m x‖^2
  let G := fun x => p x*zonal c (v*v) t x
  have hr : Regular v := fluct_regular hf c
  have hi (m : ℤ) : Integrable (F m) interval :=
    hp.1.mul_continuousOn ((regular_y_cont hr c ht m).norm.pow 2) isCompact_Icc
  have hg : Integrable G interval := product_int hp (hr.prod hr) c ht
  have hs : ∀ᵐ x ∂interval, HasSum (fun m => F m x) (G x) :=
    (ae_restrict_mem measurableSet_Icc).mono fun x hx =>
      (y_parseval c (regular_slice hr ht hx)).mul_left _
  have hn (m : ℤ) : ∀ᵐ x ∂interval, ‖F m x‖ ≤ F m x :=
    (positive_ae hp).mono fun x hx => (Real.norm_of_nonneg (mul_nonneg hx (sq_nonneg _))).le
  have htotal : Integrable (fun x => ∑' m, F m x) interval :=
    hg.congr (hs.mono fun _ h => h.tsum_eq.symm)
  rw [mean_eq]
  exact hasSum_integral_of_dominated_convergence (μ := interval) (F := F) F
    (fun m => (hi m).aestronglyMeasurable) hn
    (hs.mono fun _ h => h.summable) htotal hs

end Radial
end Transport.Proofs
