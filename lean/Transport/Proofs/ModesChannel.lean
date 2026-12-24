/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.PoloidalRegularity
public import Transport.Proofs.SineSeries
public import Transport.Proofs.SharpStrain
public import Transport.Proofs.Velocity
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

variable {f g : Field} {c : Params} {t x : ℝ} {m : ℤ} {u : Fields}

lemma coeff_linear {a b : ℝ} (hab : a < b) {F G H : ℝ → ℂ}
    (hf : ContinuousOn F (Icc a b)) (hg : ContinuousOn G (Icc a b))
    (r : ℂ) (he : ∀ x ∈ Icc a b, H x = F x + r*G x) (n : ℤ) :
    fourierCoeffOn hab H n = fourierCoeffOn hab F n + r * fourierCoeffOn hab G n := by
  let w (x : ℝ) := fourier (-n) (x : AddCircle (b-a))
  have hw : ContinuousOn w (Icc a b) :=
    ((map_continuous (fourier (-n))).comp (AddCircle.continuous_mk' _)).continuousOn
  have hi : (∫ x in a..b, w x * H x) = (∫ x in a..b, w x * F x) +
      r * ∫ x in a..b, w x * G x := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (f := fun x => w x * F x) (g := fun x => r*(w x*G x))
        ((hw.mul hf).intervalIntegrable_of_Icc hab.le)
        (((hw.mul hg).const_mul r).intervalIntegrable_of_Icc hab.le)]
    apply intervalIntegral.integral_congr_Ioo_of_le hab.le
    intro x hx
    dsimp only
    rw [he x (Ioo_subset_Icc_self hx)]
    ring
  simp only [fourierCoeffOn_eq_integral, Complex.real_smul, smul_eq_mul]
  unfold w at hi
  rw [hi]
  ring

theorem y_wall (c : Params) (hw : WallZero f) (ht : 0 ≤ t) (hx : x ∈ ({0,1} : Set ℝ)) (m : ℤ) :
    yCoef c f t m x = 0 := by
  rw [yCoef,fourierCoeffOn_eq_integral]
  simp [hw t ht x hx]

theorem y_lap (hf : smooth f) (pf : PeriodicY c f) (ht : 0 ≤ t)
    (hm : m ≠ 0) (hx : x ∈ Icc (0:ℝ) 1) :
    yCoef c (lap f) t m x = yCoef c (dx (dx f)) t m x +
      (-((signedWave c m:ℂ)^2))*yCoef c f t m x := by
  have he : yCoef c (lap f) t m x = yCoef c (dx (dx f)) t m x + 1*yCoef c (dy (dy f)) t m x :=
    coeff_linear c.period_pos
      (Complex.continuous_ofReal.comp (hf.dx.dx.around ht hx)).continuousOn
      (Complex.continuous_ofReal.comp (hf.dy.dy.around ht hx)).continuousOn 1
      (by intros; simp [lap]) m
  rw [he,y_dy hf.dy pf.dy ht hx hm,y_dy hf pf ht hx hm,one_mul,← mul_assoc,← sq,
    mul_pow,Complex.I_sq,mul_neg_one]

theorem odd_deriv {F G : ℝ → ℂ} (hf : ContinuousOn F (Icc 0 1))
    (hg : ContinuousOn G (Icc 0 1)) (h0 : F 0 = 0) (h1 : F 1 = 0)
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt F (G x) x) (i : ℕ) :
    reflectCoef 1 G ((i:ℤ)+1) =
      ((π:ℂ)*((i:ℂ)+1)*Complex.I)*reflectCoef (-1) F ((i:ℤ)+1) := by
  simpa using reflectCoef_deriv (σ := -1) hf hg (by simp [h0]) (by simp [h1])
    (by simp) hd (show (i:ℤ)+1 ≠ 0 by omega)

theorem zeta_wall (hu : Solution c u .stressFree) : WallZero u.ζ :=
  fun t ht x hx y => (hu.boundary t ht x hx y).2.2

theorem sine_lap (hu : Solution c u .stressFree) (ht : 0 ≤ t) (hm : m ≠ 0) (i : ℕ) :
    sine (yCoef c u.ζ t m) i =
      -(spectrum (i+1) |signedWave c m| : ℂ) * sine (yCoef c u.φ t m) i := by
  let F := yCoef c u.φ t m
  let G := yCoef c (dx u.φ) t m
  let H := yCoef c (dx (dx u.φ)) t m
  have hf := hu.potential_smooth
  have hc := y_cont hf c ht m
  have hg := y_cont hf.dx c ht m
  have hh := y_cont hf.dx.dx c ht m
  have h0 : F 0 = 0 := y_wall c hu.zeroφ ht (by simp) m
  have h1 : F 1 = 0 := y_wall c hu.zeroφ ht (by simp) m
  have hl (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      yCoef c u.ζ t m x = H x + (-((signedWave c m:ℂ)^2))*F x :=
    y_lap hf hu.periodicφ ht hm hx
  have hH : H 0 = 0 := by
    have h := hl 0 ⟨le_rfl,zero_le_one⟩
    rw [y_wall c (zeta_wall hu) ht (by simp) m,h0,mul_zero,add_zero] at h
    exact h.symm
  have hG := odd_deriv hc hg h0 h1 (fun x hx => y_dx hf c ht m hx) i
  have he := reflectCoef_deriv (σ := 1) hg hh (one_mul _) (one_mul _) (by
    change -1*H 0 = H 0; simp [hH]) (fun x hx => y_dx hf.dx c ht m hx)
    (show (i:ℤ)+1 ≠ 0 by omega)
  rw [hG] at he
  push_cast at he
  rw [← mul_assoc,← sq,mul_pow,Complex.I_sq,mul_neg_one] at he
  have hlin : reflectCoef (-1) (yCoef c u.ζ t m) ((i:ℤ)+1) =
      reflectCoef (-1) H ((i:ℤ)+1) + (-((signedWave c m:ℂ)^2))*reflectCoef (-1) F ((i:ℤ)+1) := by
    apply coeff_linear (neg_lt_self zero_lt_one)
      (reflect_cont hh (by change -1*H 0 = H 0; simp [hH]))
      (reflect_cont hc (by change -1*F 0 = F 0; simp [h0]))
    intro z hz
    unfold reflect
    split
    · next h => rw [hl _ ⟨(neg_pos.mpr h).le, neg_le.mpr hz.1⟩]; ring
    · next h => rw [hl _ ⟨le_of_not_gt h,hz.2⟩]
  unfold sine
  rw [hlin,he,spectrum,sq_abs]
  unfold F
  push_cast
  ring

end Transport.Proofs.Channel
