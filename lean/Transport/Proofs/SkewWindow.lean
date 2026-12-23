/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SkewFlux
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

open Skew

lemma window_abs (hu : Solution c u .stressFree) (hT : 0 < T) :
    |avg (flux c u) T| ≤ skewConstant * rms c (W c u) T * rms c (Q c u) T := by
  refine abs_le.mpr ⟨?_,flux_bound hu hT⟩
  obtain ⟨hw,hq⟩ := flux_equal hu hT
  have he (f : Field) : corr c f ((-1:ℝ) • dy u.φ) T = -corr c f (dy u.φ) T := by
    rw [corr_comm,corr_scale,corr_comm,neg_one_mul]
  have hn : rms c ((-1:ℝ) • dy u.φ) T ≤ skewConstant * rms c (W c u-Q c u) T := by
    rw [rms_scale c (dy u.φ) T (-1),abs_neg,abs_one,one_mul]
    exact elliptic hu hT
  have hb := flux_pair (regW hu) (regQ hu) (Regular.scale hu.potential_smooth.dy.cont (-1))
    hT constant_pos.le (by rw [he,he,hw,hq]) hn
  rw [he,hw] at hb
  exact neg_le.mp hb

lemma rms_w (c : Params) (u : Fields) (T : ℝ) :
    rms c (W c u) T = rms c (Lifted.w c u) T := by
  have h : W c u = (-1:ℝ) • Lifted.w c u := by simp [W,Lifted.w]
  rw [h,rms_scale,abs_neg,abs_one,one_mul]

lemma rms_q (hu : Solution c u .stressFree) (hT : 0 < T) :
    rms c (Q c u) T = rms c (q c u) T := by
  unfold rms corr avg
  congr 2
  apply intervalIntegral.integral_congr_Ioo_of_le hT.le
  intro t ht
  apply mean_congr
  intro x hx y
  simp only [q,Q,Pi.mul_apply,Pi.sub_apply,fluct_sub_eq c (f := u.ζ)
    hu.potential_smooth.lap.cont hu.density_smooth.cont ht.1.le (Ioo_subset_Icc_self hx)]

end SpectralFlux
open SpectralFlux

theorem skew_window (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (T : ℝ) (hT : 0 < T) :
    |avg (flux c u) T| ≤ skewConstant * √(avg (normSq c (Lifted.w c u)) T) *
      √(avg (normSq c (SkewFlux.q c u)) T) := by
  have h := window_abs hu hT
  rw [rms_w,rms_q hu hT] at h
  exact h

end Transport.Proofs
end
