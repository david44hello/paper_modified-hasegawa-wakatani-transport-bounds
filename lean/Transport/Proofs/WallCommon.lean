/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.WallSequence
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace Transport.Proofs
open MeasureTheory



namespace WallLimits

lemma optimized {c : Params} {L w : ℝ} (hw : 0 ≤ w)
    (h : ∀ δ, layer δ → 1+L/(c.D*c.G) ≤ 1/(2*δ)+δ^3*(w/c.D)^2/15) :
    L ≤ layerConstant*c.G*√(c.D*w) := by
  have hd := c.diff_pos
  have hh := (strain_width_bound _ _ (div_nonneg hw hd.le) h).1
  apply ((div_le_iff₀ (mul_pos hd c.drop_pos)).mp hh).trans_eq
  have he : √(c.D*w) = c.D*√(w/c.D) := Shared.root_mean hd
  rw [he]
  ring

lemma combined {c : Params} {L w : ℝ} (hw : 0 ≤ w) (hl : 0 ≤ L)
    (hs : w ≤ factor c * (c.G/2+c.d*√(c.G*L/c.D)))
    (h : ∀ δ, layer δ → 1+L/(c.D*c.G) ≤ 1/(2*δ)+δ^3*(w/c.D)^2/15) :
    WallLaw c L := by
  refine ⟨hl,fun δ hδ => (h δ hδ).trans (add_le_add le_rfl ?_)⟩
  have hd := c.diff_pos
  have hp := hδ.1
  rw [div_pow]
  refine le_trans (b := δ^3*((factor c * (c.G/2+c.d*√(c.G*L/c.D)))^2/c.D^2)/15)
    (by gcongr) ?_
  rw [mul_pow,factor_sq]
  exact le_of_eq (by ring)

end WallLimits

theorem strain_common_sequence (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (ha : 0 < c.α) (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) (hT : Tendsto t atTop atTop)
    (hf : Tendsto (avg (flux c u) ∘ t) atTop (𝓝 (limsup (avg (flux c u)) atTop))) :
    let L := limsup (avg (flux c u)) atTop
    let W := limsup (WallStrain.W c u ∘ t) atTop
    let Q := limsup (Variant.Q c u ∘ t) atTop
    IsBoundedUnder (· ≤ ·) atTop (Variant.Q c u ∘ t) ∧
    IsBoundedUnder (· ≤ ·) atTop (WallStrain.W c u ∘ t) ∧
    0 ≤ W ∧ 0 ≤ Q ∧ √Q ≤ c.G/2 + c.d*√(c.G*L/c.D) ∧
    W ≤ 1/√(3*π)*c.R^((1:ℝ)/4)*√Q ∧
    (∀ δ, layer δ → 1+L/(c.D*c.G) ≤ 1/(2*δ)+δ^3*(W/c.D)^2/15) ∧
    L ≤ layerConstant*c.G*√(c.D*W) ∧ L^2 ≤ c.a^2+c.b^2*√L := by
  intro L W Q
  obtain ⟨hb,hq,hq'⟩ := WallLimits.q_limit hu ht hT hf
  obtain ⟨hw,hw',he⟩ := WallLimits.w_limit hu ha ht hT hb
  have hg (δ) (hδ : layer δ) := WallLimits.common_width hu ht hT hf hw hδ
  have hn : 0 ≤ L := (from_lift c _ (channel_lift c u _ hu)).2.2.2
  have hs := he.trans (mul_le_mul_of_nonneg_left hq' (WallLimits.factor_nonneg c))
  exact ⟨hb,hw,hw',hq,hq',he,hg,WallLimits.optimized hw' hg,
    wall_quadratic c L ha (WallLimits.combined hw' hn hs hg)⟩

end Transport.Proofs
end
