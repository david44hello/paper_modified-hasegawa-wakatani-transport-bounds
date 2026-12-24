/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ModalSine
public import Transport.Proofs.ModalForm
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
namespace FourierForm
open Master Channel
open scoped ComplexConjugate

variable {c : Params} {u : Fields} {P : Profile} {t x T β γ : ℝ} {f g : Field} {m : ℤ}

lemma opposite_frequency (hu : Test c u) (h : P.Valid) (ht : 0 ≤ t) (hm : m ≠ 0) :
    fiber c P u t (-m) = fiber c P u t m := by
  have he : signedWave c (-m) = -signedWave c m := by simp [signedWave,neg_div]
  have hn := block_limit hu h ht (neg_ne_zero.mpr hm)
  simp only [he,conjugate_modes hu.n hu.wn c ht m,conjugate_modes hu.q hu.wq c ht m,
    block_conj] at hn
  exact tendsto_nhds_unique hn (block_limit hu h ht hm)

lemma positive_sum (hu : Test c u) (h : P.Valid) (ht : 0 ≤ t) :
    HasSum (fun m : ℕ => 2*fiber c P u t ((m:ℤ)+1)) (P.form c u t) := by
  have hs := pair_series (signed_sum hu ht P)
  rw [fiber_zero hu ht P,sub_zero] at hs
  refine hs.congr_fun fun m => ?_
  rw [two_mul,opposite_frequency hu h ht (by omega : (m:ℤ)+1 ≠ 0)]

lemma physical_coeff (hf : smooth f) (hw : WallZero f) (c : Params) (ht : 0 ≤ t) (m : ℕ) :
    Onset.sineCoeff (fun x => fourierCoeffOn c.period_pos (fun y => (f t x y : ℂ)) ((m:ℤ)+1)) =
      radialSeq c f t ((m:ℤ)+1) := by
  funext i
  exact (sine_integral (y_cont hf c ht _) (y_wall c hw ht (by simp) _) i).symm

end FourierForm
open Master FourierForm Channel

theorem smooth_modal_identity (c : Params) (u : Fields) (hu : SpatialTest c u)
    (P : Profile) (h : P.Valid) (t : ℝ) (ht : 0 ≤ t) :
    let coeff := fun (f : Field) (m : ℕ) => Onset.sineCoeff (fun x =>
      fourierCoeffOn c.period_pos (fun y => (f t x y : ℂ)) ((m:ℤ)+1))
    ∃ Q : ℕ → ℝ, (∀ m : ℕ,
      Tendsto (fun N => P.block c (wave c (m+1)) N (coeff u.n m) (coeff (u.ζ-u.n) m))
        atTop (𝓝 (Q m))) ∧ HasSum (fun m => 2*Q m) (P.form c u t) := by
  intro coeff
  have hs := test_of_spatial hu
  refine ⟨fun m => fiber c P u t ((m:ℤ)+1),fun m => ?_,positive_sum hs h ht⟩
  have hw : wave c (m+1) = signedWave c ((m:ℤ)+1) := by
    unfold wave signedWave
    push_cast
    rfl
  unfold coeff
  rw [hw,physical_coeff hs.n hs.wn c ht m,physical_coeff hs.q hs.wq c ht m]
  exact block_limit hs h ht (by omega)

end Transport.Proofs
