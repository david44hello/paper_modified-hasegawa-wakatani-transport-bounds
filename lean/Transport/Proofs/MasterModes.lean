/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.MasterParseval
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

theorem gradient_projected_sum (hf : smooth f) (h0 : WallZero f) (pf : PeriodicY c f)
    (ht : 0 ≤ t) :
    ∃ B ≤ projectedGrad c f t, HasSum (loss c f t) B := by
  obtain ⟨B,_,hb⟩ := mode_gradient hf h0 pf ht
  refine ⟨B,?_,hb⟩
  rw [← hb.tsum_eq,hb.summable.tsum_prod]
  apply hb.summable.prod.tsum_le_of_sum_le
  intro S
  have he : ∑ m ∈ S, ∑' i, loss c f t (m,i) =
      ∑ m ∈ S.erase 0, ∑' i, loss c f t (m,i) := by
    by_cases h : (0:ℤ) ∈ S
    · rw [← Finset.sum_erase_add _ _ h]
      simp [loss]
    · rw [Finset.erase_eq_of_notMem h]
  rw [he]
  calc
    _ ≤ ∑ m ∈ S.erase 0, gradient c f t m := by
      refine Finset.sum_le_sum fun m hmem => ?_
      have hm := (Finset.mem_erase.mp hmem).1
      simp only [loss, hm, ↓reduceIte,eigen,mode]
      exact (gradient_sine hf h0 pf ht hm).tsum_eq.le.trans (sub_le_self _ (sq_nonneg _))
    _ ≤ projectedGrad c f t := by
      rw [projectedGrad]
      simp only [gradient,Finset.sum_add_distrib]
      exact add_le_add (projected_sum hf.dx pf.dx ht S) (projected_sum hf.dy pf.dy ht S)

theorem radial_summable (hf : smooth f) (h0 : WallZero f) (c : Params) (ht : 0 ≤ t) (m : ℤ) :
    Summable (fun i : ℕ => ‖mode c f t (m,i)‖) := by
  have hs := ((moment_x hf h0 c ht m).summable.add StrainKernel.freq_sum).div_const 2
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) hs
  let r := StrainKernel.freq i
  let x := ‖mode c f t (m,i)‖
  change x ≤ (r^2 * x^2 + 1 / r^2)/2
  have hr : 0 < r := StrainKernel.freq_pos i
  field_simp
  nlinarith only [sq_nonneg (r^2*x-1)]

lemma fluct_mode (hf : smooth f) (pf : PeriodicY c f) (ht : 0 ≤ t) (p : Index) :
    mode c (fluct c f) t p = if p.1 = 0 then 0 else mode c f t p := by
  split
  · next hm =>
    have he : mode c (fluct c f) t p = (0:ℂ)*mode c f t p := by
      apply sine_scale
      intro x hx
      rw [hm,y_zero,zonal,fluct_integral c (hf.around ht hx),zero_div,Complex.ofReal_zero,zero_mul]
    rw [he,zero_mul]
  · next hm =>
    have he : mode c (fluct c f) t p = (1:ℂ)*mode c f t p :=
      sine_scale _ (fun _ hx => by rw [one_mul]; exact y_fluct hf pf ht hx hm) _
    rw [he,one_mul]

lemma fluct_base (c : Params) (hf : WallZero f) (ht : 0 ≤ t) : baseZero (fluct c f) t :=
  fun _ => by simp [fluct,zonal,hf t ht 0 (by simp)]

theorem spatial_lap (hf : smooth u.φ) (pf : PeriodicY c u.φ)
    (hw : WallZero u.φ) (hz : WallZero u.ζ) (ht : 0 ≤ t) (hm : m ≠ 0) (i : ℕ) :
    sine (yCoef c u.ζ t m) i =
      -(spectrum (i+1) |signedWave c m| : ℂ) * sine (yCoef c u.φ t m) i := by
  let F := yCoef c u.φ t m
  let G := yCoef c (dx u.φ) t m
  let H := yCoef c (dx (dx u.φ)) t m
  have hc := y_cont hf c ht m
  have hg := y_cont hf.dx c ht m
  have hh := y_cont hf.dx.dx c ht m
  have h0 : F 0 = 0 := y_wall c hw ht (by simp) m
  have h1 : F 1 = 0 := y_wall c hw ht (by simp) m
  have hl (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      yCoef c u.ζ t m x = H x + (-((signedWave c m:ℂ)^2))*F x :=
    y_lap hf pf ht hm hx
  have hH : H 0 = 0 := by
    have h := hl 0 ⟨le_rfl,zero_le_one⟩
    rw [y_wall c hz ht (by simp) m,h0,mul_zero,add_zero] at h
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

end Transport.Proofs.Master
