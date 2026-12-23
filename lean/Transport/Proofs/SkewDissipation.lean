/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SkewCauchy
public import Transport.Proofs.MomentTime
public import Transport.Proofs.ExactEnergy
import Mathlib.MeasureTheory.Constructions.Polish.Basic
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

open Channel Master

def dissipation (c : Params) (u : Fields) (t : ℝ) (z : SkewFlux.Index) :=
  Weight.H c (eigenvalue c z) * ‖coeff c (Lifted.w c u) t z‖^2

lemma dissipation_nonneg (c : Params) (u : Fields) (t : ℝ) (z : SkewFlux.Index) :
    0 ≤ dissipation c u t z :=
  mul_nonneg (c.coupling_nonneg.trans (Weighted.H_ge c (SpectralFlux.eigen_pos c z).le))
    (sq_nonneg _)

lemma per_mode (hu : Test c u) (ht : 0 ≤ t) (z : SkewFlux.Index) :
    dissipation c u t z ≤ c.D*loss c u.n t z + c.D*‖mode c u.ζ t z‖^2 +
      c.α*‖coeff c (Lifted.w c u) t z‖^2 := by
  have hD := c.diff_pos
  obtain ⟨m,i⟩ := z
  rw [dissipation,w_mode hu ht,loss]
  by_cases hm : m = 0
  · simp only [hm,↓reduceIte,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_add,add_zero]
    positivity
  have hs := Channel.eigen_pos c (m,i)
  have hz : mode c u.ζ t (m,i) = -(eigen c (m,i):ℂ)*mode c u.φ t (m,i) :=
    spatial_lap (u := u) hu.p hu.pp hu.wp hu.wz ht hm i
  have he : eigenvalue c (m,i) = eigen c (m,i) := by
    simp [eigenvalue,eigen,spectrum,waveNumber,signedWave]
  simp only [hm,↓reduceIte,he,hz,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,Weight.H]
  have h := orthogonal c.D c.α _ hs (mode c u.n t (m,i)) (mode c u.φ t (m,i))
  linarith only [h,show 0 ≤ c.D*eigen c (m,i)/(1+eigen c (m,i)) *
    ‖-(eigen c (m,i):ℂ)*mode c u.φ t (m,i) - mode c u.n t (m,i)‖^2 by positivity]

lemma dissipation_bound (hu : Test c u) (ht : 0 ≤ t) :
    Summable (dissipation c u t) ∧
      (∑' z, dissipation c u t z) ≤ c.D*gradSq c u.n t +
        c.D*normSq c u.ζ t + c.α*normSq c (Lifted.w c u) t := by
  obtain ⟨B,hB,hN⟩ := mode_gradient hu.n hu.wn hu.pn ht
  have hZ := mode_norm hu.z (wall_base hu.wz ht) c ht
  have hw : baseZero (Lifted.w c u) t := fun y => by
    simp [Lifted.w,fluct_base c hu.wn ht y,fluct_base c hu.wp ht y]
  have hW : HasSum (fun z => ‖coeff c (Lifted.w c u) t z‖^2) (normSq c (Lifted.w c u) t) := by
    simp_rw [coeff_mode (w_regular hu) hw c ht]
    exact regular_norm_sum (w_regular hu) hw c ht
  have h := ((hN.mul_left c.D).add (hZ.mul_left c.D)).add (hW.mul_left c.α)
  have hsum := Summable.of_nonneg_of_le (dissipation_nonneg c u t) (per_mode hu ht) h.summable
  refine ⟨hsum,(hasSum_le (per_mode hu ht) hsum.hasSum h).trans ?_⟩
  exact add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left hB c.diff_pos.le) _) _

lemma coeff_time (hf : Regular f) (c : Params) (z : SkewFlux.Index) :
    ContinuousOn (fun t => coeff c f t z) (Ici 0) := by
  have hc : Continuous (fun v : ℝ × ℝ => Channel.basis z.2 v.2) := by
    unfold Channel.basis
    fun_prop
  have h := ModalTime.parameter_integral isClosed_Ici
    (fun v : ℝ × ℝ => yCoef c f v.1 z.1 v.2 * Channel.basis z.2 v.2)
    ((ModalTime.y_time hf c z.1).mul hc.continuousOn)
  simp only [coeff,coefficient,Onset.sineCoeff,intervalIntegral.integral_of_le zero_le_one]
  simp only [integral_Icc_eq_integral_Ioc] at h
  exact h

end SpectralFlux
end Transport.Proofs
end
