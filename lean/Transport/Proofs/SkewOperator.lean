/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SkewSynthesis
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
namespace SpectralFlux
open SkewFlux
open scoped ComplexConjugate

variable {c : Params} {u : Fields} {p : ℝ → ℝ} {t x T β γ : ℝ} {f g : Field} {m : ℤ}

lemma eigen_pos (c : Params) (z : Index) : 0 < eigenvalue c z := by
  unfold eigenvalue spectrum
  positivity

lemma constant_pos : 0 < skewConstant := by unfold skewConstant; positivity

lemma symbol_norm (c : Params) (z : Index) :
    ‖symbol c z‖ = |waveNumber c z.1| / (1+eigenvalue c z) := by
  rw [symbol,norm_div,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_of_nonneg (by have := eigen_pos c z; positivity)]

lemma symbol_bound (c : Params) (z : Index) : ‖symbol c z‖ ≤ skewConstant := by
  rw [symbol_norm,skewConstant,div_le_div_iff₀
    (by have := eigen_pos c z; positivity) (by positivity)]
  have hπ : π^2 ≤ ((↑(z.2+1):ℝ)*π)^2 := by
    apply pow_le_pow_left₀ pi_pos.le
    apply le_mul_of_one_le_left pi_pos.le
    exact_mod_cast Nat.succ_pos z.2
  unfold eigenvalue spectrum
  nlinarith only [hπ,sq_nonneg (|waveNumber c z.1| - √(1+π^2)),
    Real.sq_sqrt (by positivity : 0 ≤ 1+π^2),sq_abs (waveNumber c z.1)]

lemma symbol_star (c : Params) (z : Index) : conj (symbol c z) = -symbol c z := by
  simp [symbol,neg_div]

lemma diag_point (c : Params) (a : Series) (z : Index) :
    ‖symbol c z * a z‖ ≤ ‖((↑skewConstant:ℂ) • a) z‖ := by
  rw [norm_mul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg constant_pos.le]
  exact mul_le_mul_of_nonneg_right (symbol_bound c z) (norm_nonneg _)

/-- Multiplication on both signs of the Fourier spectrum. -/
def diagonal (c : Params) : Series →ₗ[ℂ] Series where
  toFun a := ⟨fun z => symbol c z * a z,
    (lp.memℓp ((↑skewConstant:ℂ) • a)).mono' (diag_point c a)⟩
  map_add' a b := lp.ext (funext fun z => mul_add (symbol c z) (a z) (b z))
  map_smul' r a := lp.ext (funext fun z => mul_left_comm (symbol c z) r (a z))

lemma diagonal_bound (c : Params) (a : Series) : ‖diagonal c a‖ ≤ skewConstant * ‖a‖ := by
  have h : ‖diagonal c a‖ ≤ ‖(↑skewConstant:ℂ) • a‖ :=
    lp.norm_mono (by norm_num) (diag_point c a)
  rwa [norm_smul,Complex.norm_real,Real.norm_of_nonneg constant_pos.le] at h

def multiplier (c : Params) : Operator c :=
  (cellBasis c).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((diagonal c).mkContinuous skewConstant (diagonal_bound c)).comp
      (cellBasis c).repr.toContinuousLinearEquiv.toContinuousLinearMap)

lemma multiplier_formula (v : Space c) :
    (cellBasis c).repr (multiplier c v) = diagonal c ((cellBasis c).repr v) := by
  exact (cellBasis c).repr.apply_symm_apply _

lemma multiplier_spec (c : Params) : IsMultiplier c (multiplier c) := by
  intro v z
  apply mul_left_cancel₀ (scale_ne c)
  rw [← transform,multiplier_formula,mul_left_comm,← transform]
  rfl

lemma multiplier_unique {K : Operator c} (hK : IsMultiplier c K) : K = multiplier c := by
  apply ContinuousLinearMap.ext
  intro v
  apply SpectralFlux.ext
  intro z
  rw [hK v z,multiplier_spec c v z]

lemma multiplier_norm (c : Params) : ‖multiplier c‖ ≤ skewConstant := by
  refine ContinuousLinearMap.opNorm_le_bound _ constant_pos.le ?_
  intro v
  rw [← (cellBasis c).repr.norm_map (multiplier c v),multiplier_formula]
  exact (diagonal_bound c _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

lemma diagonal_skew (c : Params) (a b : Series) :
    inner ℂ a (diagonal c b) = -inner ℂ (diagonal c a) b := by
  rw [← (lp.hasSum_inner (𝕜 := ℂ) a (diagonal c b)).tsum_eq,
    ← (lp.hasSum_inner (𝕜 := ℂ) (diagonal c a) b).tsum_eq,← tsum_neg]
  refine tsum_congr fun z => ?_
  change inner ℂ (a z) (symbol c z * b z) = -inner ℂ (symbol c z * a z) (b z)
  rw [RCLike.inner_apply,RCLike.inner_apply,map_mul,symbol_star]
  ring

lemma multiplier_skew (v w : Space c) :
    inner ℂ v (multiplier c w) = -inner ℂ (multiplier c v) w := by
  rw [← (cellBasis c).repr.inner_map_map v _,← (cellBasis c).repr.inner_map_map _ w,
    multiplier_formula,multiplier_formula,diagonal_skew]

end SpectralFlux
open SpectralFlux

theorem skew_operator (c : Params) :
    ∃! K : SkewFlux.Operator c, SkewFlux.IsMultiplier c K := by
  exact ⟨multiplier c,multiplier_spec c,fun _ => multiplier_unique⟩

theorem skew_adjoint (c : Params) (K : SkewFlux.Operator c) (hK : SkewFlux.IsMultiplier c K) :
    (∀ z, ‖SkewFlux.symbol c z‖ ≤ skewConstant) ∧ ‖K‖ ≤ skewConstant ∧
    ∀ v w : SkewFlux.Space c, inner ℂ v (K w) = -inner ℂ (K v) w := by
  rw [multiplier_unique hK]
  exact ⟨symbol_bound c,multiplier_norm c,multiplier_skew⟩

end Transport.Proofs
end
