/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.NeutralTie
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Filter Set
open scoped Topology
namespace Transport.Proofs
namespace Stability
open Neutral

variable {c : Params} {r s t k R h : ℝ} {j m : ℕ}

def reduced (x r : ℝ) := coupled r (spectrum 1 x) x

def lossRatio (m : ℕ) (h r : ℝ) :=
  min (reduced (leftWave m h) r) (reduced (rightWave m h) r) /
    min (tone (leftWave m h)) (tone (rightWave m h))

lemma distinct (hm : 1 ≤ m) (hh : 0 < h) :
    matching (spectrum 1 (leftWave m h)) ≠ matching (spectrum 1 (rightWave m h)) := by
  have hu := Near.spectral_pos le_rfl (leftWave m h)
  have hv := Near.spectral_pos le_rfl (rightWave m h)
  have ht : spectrum 1 (leftWave m h) < spectrum 1 (rightWave m h) := by
    have hx := left_pos hm hh
    have hxy := between m hh
    unfold spectrum
    gcongr
  unfold matching
  intro he
  rw [div_eq_div_iff (by positivity) (by positivity)] at he
  linarith only [he,ht]

lemma strict_loss (hm : 1 ≤ m) (hh : 0 < h) (ht : tie m h) (hr : r ∈ Icc (0:ℝ) 1) :
    lossRatio m h r < 1 := by
  have hx := left_pos hm hh
  have hy := hx.trans (between m hh)
  have hs := Near.spectral_pos le_rfl (leftWave m h)
  have hu := Near.spectral_pos le_rfl (rightWave m h)
  change tone (leftWave m h) = tone (rightWave m h) at ht
  rw [lossRatio,min_eq_left ht.le,div_lt_one (tone_pos hx)]
  by_cases he : r = matching (spectrum 1 (leftWave m h))
  · have hn : r ≠ matching (spectrum 1 (rightWave m h)) := he.symm ▸ distinct hm hh
    rw [ht]
    exact lt_of_le_of_lt (min_le_right _ _)
      (lt_of_le_of_ne (compare_lead r hu hy) (mt (match_iff hr hu hy).mp hn))
  · exact lt_of_le_of_lt (min_le_left _ _)
      (lt_of_le_of_ne (compare_lead r hs hx) (mt (match_iff hr hs hx).mp he))

lemma reduced_cont {X : Type*} [TopologicalSpace X] {k r : X → ℝ} {x : X}
    (hk : ContinuousAt k x) (hr : ContinuousAt r x) (hx : 0 < k x) :
    ContinuousAt (fun x => reduced (k x) (r x)) x := by
  have hs := Near.spectral_pos le_rfl (k x)
  have hn : 1+spectrum 1 (k x) ≠ 0 := by positivity
  have he := hx.ne'
  unfold reduced coupled lead
  have hc : ContinuousAt (fun y => spectrum 1 (k y)) x := by unfold spectrum; fun_prop
  fun_prop (disch := first | exact hn | exact he)

lemma ratio_cont (hm : 1 ≤ m) (hh : 0 < h) (r : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => lossRatio m z.1 z.2) (h,r) := by
  have hx := left_pos hm hh
  have hy := hx.trans (between m hh)
  have h1 : ContinuousAt (fun z : ℝ × ℝ => leftWave m z.1) (h,r) := by unfold leftWave; fun_prop
  have h2 : ContinuousAt (fun z : ℝ × ℝ => rightWave m z.1) (h,r) := by unfold rightWave; fun_prop
  have ht (k : ℝ → ℝ) (hk : Continuous k) (hp : 0 < k h) :
      ContinuousAt (fun z : ℝ × ℝ => tone (k z.1)) (h,r) := by
    have hn := hp.ne'
    unfold tone lead spectrum
    fun_prop (disch := exact hn)
  refine ((reduced_cont h1 continuousAt_snd hx).min (reduced_cont h2 continuousAt_snd hy)).div
    ((ht (leftWave m) (by unfold leftWave; fun_prop) hx).min
      (ht (rightWave m) (by unfold rightWave; fun_prop) hy)) ?_
  exact (lt_min (tone_pos hx) (tone_pos hy)).ne'

lemma uniform_loss (hm : 1 ≤ m) (hh : 0 < h) (ht : tie m h) :
    ∃ q ∈ Ioo (0:ℝ) 1, ∀ᶠ z in 𝓝 h, ∀ r ∈ Icc (0:ℝ) 1, lossRatio m z r < q := by
  have hc : Continuous (lossRatio m h) := continuous_iff_continuousAt.mpr fun r =>
    (ratio_cont hm hh r).comp (f := fun y => (h,y)) (by fun_prop)
  obtain ⟨a,ha,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc.continuousOn
  obtain ⟨q,hq,hq'⟩ := exists_between (max_lt zero_lt_one (strict_loss hm hh ht ha))
  refine ⟨q,⟨(le_max_left _ _).trans_lt hq,hq'⟩,?_⟩
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun r hr => ?_
  exact (ratio_cont hm hh r).eventually
    (gt_mem_nhds ((hmax hr).trans_lt ((le_max_right _ _).trans_lt hq)))

end Stability
end Transport.Proofs
