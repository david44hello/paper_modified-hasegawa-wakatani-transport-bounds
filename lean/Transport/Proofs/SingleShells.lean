/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SingleMeasured
public import Transport.Proofs.PositiveFlux
public import Transport.Proofs.RealReconstruction
import Mathlib.Tactic.FunProp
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
namespace SingleCalculation
open SingleMode
open scoped ComplexConjugate

variable {c : Params} {A a : ℂ} {w x y t ν Γ G : ℝ}

open Channel SkewFlux
variable {u : Fields} {m : ℕ}

lemma frequency_integer (hL : c.Ly = 2*π) (m : ℕ) : waveNumber c m = m := by
  rw [waveNumber,hL]
  push_cast
  field_simp

lemma shell_pos (hL : c.Ly = 2*π) (u : Fields) (t : ℝ) (m : ℕ) :
    shell c u t (m+1) = 2*modalFlux c u t m/(c.D*c.G) := by
  have h : waveNumber c ((m:ℤ)+1) = ↑(m+1:ℕ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using frequency_integer hL (m+1)
  simp only [shell,modalFlux,ite_eq_right (by omega : m+1 ≠ 0),h,
    Nat.cast_add,Nat.cast_one,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_natCast]
  ring

lemma finish_shells {F : ℕ → ℝ} {v : ℝ} (h : HasSum F v)
    (N : ℕ) (ht : ∀ i, N < i → F i = 0) : (∑ i ∈ Finset.range (N+1), F i) = v := by
  rw [← h.tsum_eq]
  exact (tsum_eq_sum fun i hi => ht i (by simp only [Finset.mem_range] at hi; omega)).symm

lemma x_coefficient (hu : Master.Test c u) (ht : 0 ≤ t) (m : ℕ) (hx : x ∈ Ioo (0:ℝ) 1) :
    deriv (yCoeff c u.φ t m) x = yCoef c (dx u.φ) t m x :=
  (y_dx hu.p c ht _ hx).deriv

lemma y_coefficient (hL : c.Ly = 2*π) (hu : Master.Test c u) (ht : 0 ≤ t)
    (m : ℕ) (hx : x ∈ Ioo (0:ℝ) 1) :
    ‖yCoef c (dy u.φ) t m x‖^2 = (m:ℝ)^2*‖yCoeff c u.φ t m x‖^2 := by
  by_cases hm : m = 0
  · subst m
    simp [y_dy_zero hu.p hu.pp ht (Ioo_subset_Icc_self hx)]
  rw [y_dy hu.p hu.pp ht (Ioo_subset_Icc_self hx) (by exact_mod_cast hm : (m:ℤ) ≠ 0),
    show signedWave c m = m from frequency_integer hL m]
  simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  rfl

lemma kinetic_eq (hL : c.Ly = 2*π) (hu : Master.Test c u) (ht : 0 ≤ t) (m : ℕ) :
    kinetic c u t m = (if m=0 then (1:ℝ) else 2)/2 * Channel.gradient c u.φ t m := by
  dsimp only [kinetic,Channel.gradient,moment,mass]
  erw [← intervalIntegral.integral_add (((y_cont hu.p.dx c ht m).norm.pow 2).intervalIntegrable_of_Icc zero_le_one)
    (((y_cont hu.p.dy c ht m).norm.pow 2).intervalIntegrable_of_Icc zero_le_one)]
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro x hx
  dsimp only [Pi.pow_apply]
  rw [x_coefficient hu ht m hx,y_coefficient hL hu ht m hx,add_comm]

lemma kinetic_sum (hL : c.Ly = 2*π) (hu : Master.Test c u) (ht : 0 ≤ t) :
    HasSum (kinetic c u t) (gradSq c u.φ t/2) := by
  have h : HasSum (Channel.gradient c u.φ t) (gradSq c u.φ t) :=
    (moments_exact hu.p.dx c ht).add (moments_exact hu.p.dy c ht)
  have hh := (pair_series h).div_const 2
  have he (m : ℤ) : Channel.gradient c u.φ t (-m) = Channel.gradient c u.φ t m :=
    congrArg₂ (· + ·) ((real_fourier_norm c _ hu.p.dx t ht).1 m)
      ((real_fourier_norm c _ hu.p.dy t ht).1 m)
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one,kinetic_eq hL hu ht 0]
  simp only [Nat.cast_zero,↓reduceIte]
  rw [show gradSq c u.φ t/2-1/2*Channel.gradient c u.φ t 0 =
    (gradSq c u.φ t - Channel.gradient c u.φ t 0)/2 by ring]
  refine hh.congr_fun fun i => ?_
  rw [kinetic_eq hL hu ht,ite_eq_right (by omega : i+1 ≠ 0),he]
  push_cast
  ring

end SingleCalculation
open SingleCalculation
open scoped ComplexConjugate

theorem single_shells (c : Params) (hL : c.Ly = 2*π) (u : Fields)
    (hu : SpatialTest c u) (t : ℝ) (ht : 0 ≤ t) :
    let F := SingleMode.shell c u t
    F 0 = 0 ∧ HasSum F (flux c u t/(c.D*c.G)) ∧
    ∀ N : ℕ, (∀ m : ℕ, N < m → ∀ x ∈ Icc (0:ℝ) 1,
      SkewFlux.yCoeff c u.φ t m x = 0) →
      (∑ m ∈ Finset.range (N+1), F m) = flux c u t/(c.D*c.G) := by
  intro F
  have h₀ : F 0 = 0 := by simp [F,SingleMode.shell]
  have h : HasSum F (flux c u t/(c.D*c.G)) := by
    rw [← hasSum_nat_add_iff' 1,Finset.sum_range_one,h₀,sub_zero]
    exact ((positive_modal_flux c u hu t ht).div_const _).congr_fun (shell_pos hL u t)
  refine ⟨h₀,h,fun N hN => finish_shells h N ?_⟩
  intro i hi
  have hz : (∫ x in (0:ℝ)..1, star (SkewFlux.yCoeff c u.n t i x) *
      (-Complex.I * (i:ℂ) * SkewFlux.yCoeff c u.φ t i x)) = 0 := by
    refine Eq.trans (b := ∫ _ in (0:ℝ)..1, (0:ℂ)) ?_ (by simp)
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    exact fun x hx => by rw [hN i hi x (Ioo_subset_Icc_self hx),mul_zero,mul_zero]
  simp only [F,SingleMode.shell,hz,Complex.zero_re,mul_zero]

theorem single_kinetic_shells (c : Params) (hL : c.Ly = 2*π) (u : Fields)
    (hu : SpatialTest c u) (t : ℝ) (ht : 0 ≤ t) :
    let K := SingleMode.kinetic c u t
    (∀ m, 0 ≤ K m) ∧ HasSum K (gradSq c u.φ t/2) ∧
    ∀ N : ℕ, (∀ m : ℕ, N < m → ∀ x ∈ Icc (0:ℝ) 1,
      SkewFlux.yCoeff c u.φ t m x = 0) →
      (∑ m ∈ Finset.range (N+1), K m) = gradSq c u.φ t/2 := by
  intro K
  have hs := Master.test_of_spatial hu
  have h := kinetic_sum hL hs ht
  refine ⟨fun m => ?_,h,fun N hN => finish_shells h N ?_⟩
  · unfold K
    rw [kinetic_eq hL hs ht]
    exact mul_nonneg (by split <;> norm_num) (Channel.gradient_nonneg _ _ _ _)
  · intro i hi
    let p := SkewFlux.yCoeff c u.φ t i
    have hz : (∫ x in (0:ℝ)..1, (i:ℝ)^2*‖p x‖^2+‖deriv p x‖^2) = 0 := by
      refine Eq.trans (b := ∫ _ in (0:ℝ)..1, (0:ℝ)) ?_ (by simp)
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro x hx
      have he : p =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using hN i hi y (Ioo_subset_Icc_self hy)
      simp [he.eq_of_nhds,he.deriv_eq]
    change (if i=0 then (1:ℝ) else 2)/2 * _ = _
    exact mul_eq_zero_of_right _ hz

end Transport.Proofs
end
