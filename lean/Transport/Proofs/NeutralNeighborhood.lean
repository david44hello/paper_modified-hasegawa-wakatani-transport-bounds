/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.NeutralUniform
public import Transport.Proofs.NeutralSpacing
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

lemma loss_bound (hm : 1 ≤ m) (hh : 0 < h) (hb : Bracket m h) (hL : c.Ly = 2*π/h)
    {q : ℝ} (hr : lossRatio m h r < q) : threshold c (coupled r) ≤ q*threshold c lead := by
  have hx := left_pos hm hh
  have hy := hx.trans (between m hh)
  have hl := threshold_upper (coupled_nonneg c r) le_rfl hm
  have hu := threshold_upper (coupled_nonneg c r) le_rfl (by omega : 1 ≤ m+1)
  rw [spacing hL hh m] at hl
  rw [spacing_next hL hh m] at hu
  rw [bracket_minimum hm hh hb hL]
  exact le_trans (le_min hl hu)
    ((div_lt_iff₀ (lt_min (tone_pos hx) (tone_pos hy))).mp hr).le

lemma nearby (hm : 1 ≤ m) (hh : 0 < h) (ht : tie m h) :
    ∀ᶠ x : ℝ in 𝓝 h, 0 < x ∧ Bracket m x := by
  have hl : Continuous (leftWave m) := by unfold leftWave; fun_prop
  have hu : Continuous (rightWave m) := by unfold rightWave; fun_prop
  obtain ⟨h1,h2⟩ := straddle hm hh ht
  exact (lt_mem_nhds hh).and ((hl.continuousAt.eventually (gt_mem_nhds h1)).and
    (hu.continuousAt.eventually (lt_mem_nhds h2)))

end Stability
open Stability

theorem tie_obstruction (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 0 < h) (ht : Neutral.tie m h) :
    ∃ q ∈ Ioo (0:ℝ) 1, ∀ᶠ L : ℝ in 𝓝 (2*π/h), 0 < L ∧ ∀ c : Params, c.Ly = L →
      (∀ r ∈ Icc (0:ℝ) 1, threshold c (Neutral.coupled r) ≤ q*threshold c Neutral.lead) ∧
      (L ≠ 2*π/h → ∃ l : ℕ, Neutral.UniqueMin c Neutral.lead 1 l) := by
  obtain ⟨q,hq,hu⟩ := uniform_loss hm hh ht
  refine ⟨q,hq,?_⟩
  have hl : 0 < 2*π/h := by positivity
  have he : Tendsto (fun L : ℝ => 2*π/L) (𝓝 (2*π/h)) (𝓝 h) := by
    have h1 : ContinuousAt (fun L : ℝ => 2*π/L) (2*π/h) :=
      continuousAt_const.div continuousAt_id hl.ne'
    have h2 := h1.tendsto
    simpa only [show 2*π/(2*π/h) = h by field_simp] using h2
  filter_upwards [lt_mem_nhds hl,he.eventually hu,he.eventually (nearby hm hh ht)]
    with L hL hratio hx
  refine ⟨hL,fun c hc => ?_⟩
  have hc' : c.Ly = 2*π/(2*π/L) := by rw [hc]; field_simp
  refine ⟨fun r hr => loss_bound hm hx.1 hx.2 hc' (hratio r hr),
    fun hn => unique_neighbor hm hx.1 hx.2 hc' ?_⟩
  intro h'
  have heq := (crossing_strict hm).injOn hx.1 hh
    (((tie_criterion hm hx.1).mp h').trans ((tie_criterion hm hh).mp ht).symm)
  apply hn
  rw [← heq]
  field_simp

end Transport.Proofs
