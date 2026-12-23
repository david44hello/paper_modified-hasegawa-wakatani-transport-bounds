/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Edge
public import Transport.Proofs.EdgePieces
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

namespace Edges
open Edge
variable {δ a b m : ℝ} {f g : ℝ → ℝ}

lemma profile_cont (A δ : ℝ) : Continuous (profile A δ) := by
  change Continuous (fun x : ℝ => A*(1-x)+Layers.bias A δ x)
  exact (continuous_const.mul (continuous_const.sub continuous_id)).add (Layers.bias_cont _ _)

lemma left (A : ℝ) (h : layer δ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) δ) :
    profile A δ x = -A/(2*δ)*x + A := by
  change A*(1-x) + Layers.bias A δ x = _
  rw [Layers.bias_left A h hx,Layers.slope]
  ring

lemma right (A : ℝ) (h : layer δ) {x : ℝ} (hx : x ∈ Icc (1-δ) 1) :
    profile A δ x = -A/(2*δ)*x + A/(2*δ) := by
  change A*(1-x) + Layers.bias A δ x = _
  rw [Layers.bias_right A h hx,Layers.slope]
  ring

lemma middle (A : ℝ) (h : layer δ) {x : ℝ} (hx : x ∈ Icc δ (1-δ)) :
    profile A δ x = 0*x + A/2 := by
  change A*(1-x) + Layers.bias A δ x = _
  rw [Layers.bias_middle A h hx]
  ring

lemma affine_parts (A : ℝ) {r : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (h : ∀ x ∈ Icc a b, profile A δ x = m*x+r)
    (hc : ContinuousOn f (Icc 0 1)) (hd : ContinuousOn g (Icc 0 1))
    (hfg : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f (g x) x) :
    (∫ x in a..b, profile A δ x*g x) =
      profile A δ b*f b - profile A δ a*f a - m*(∫ x in a..b, f x) := by
  have hs := Icc_subset_Icc ha hb
  have h1 := ((hc.mono hs).const_mul m).intervalIntegrable_of_Icc (μ := volume) hab
  have h2 : IntervalIntegrable (fun x => profile A δ x*g x) volume a b :=
    ((profile_cont A δ).continuousOn.mul (hd.mono hs)).intervalIntegrable_of_Icc hab
  have hp (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt (profile A δ) m x := by
    have he : HasDerivAt (fun z => m*z+r) m x := by
      simpa using! (((hasDerivAt_id' x).const_mul m).add_const r)
    exact he.congr_of_eventuallyEq (Filter.mem_of_superset (Icc_mem_nhds hx.1 hx.2)
      (fun z hz => h z hz))
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    ((profile_cont A δ).continuousOn.mul (hc.mono hs))
    (fun x hx => (hp x hx).mul (hfg x ⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩)) (h1.add h2)
  change (∫ x in a..b, m*f x + profile A δ x*g x) = _ at ht
  rw [intervalIntegral.integral_add h1 h2,intervalIntegral.integral_const_mul] at ht
  simp only [Pi.mul_apply] at ht
  linarith only [ht]

lemma trace (A : ℝ) (h : layer δ) :
    Lifted.Trace A (profile A δ) (derivative A δ) := by
  have hδ := h.1
  have hm : δ ≤ 1-δ := by linarith [h.2]
  have hr : 1-δ ≤ 1 := by linarith
  refine ⟨by rw [left A h ⟨le_rfl,hδ.le⟩]; ring,by rw [right A h ⟨hr,le_rfl⟩]; ring,
    (profile_cont _ _).continuousOn,deriv_int _ _,deriv_sq _ _,?_⟩
  intro ψ ψ' hc hd hh
  have hi : ContinuousOn (fun x => profile A δ x*ψ' x) (Icc 0 1) :=
    (profile_cont _ _).continuousOn.mul hd
  rw [Layers.split h hi,Layers.band,affine_parts A le_rfl hδ.le (hm.trans hr)
      (fun _ hx => left A h hx) hc hd hh,
    affine_parts A (hδ.le.trans hm) hr le_rfl (fun _ hx => right A h hx) hc hd hh,
    affine_parts A hδ.le hm hr (fun _ hx => middle A h hx) hc hd hh,test A h hc,Edge.band]
  ring

end Edges

theorem layer_profile (A δ : ℝ) (hδ : layer δ) :
    Lifted.Trace A (Edge.profile A δ) (Edge.derivative A δ) ∧
    Lifted.cost (Edge.derivative A δ) = A^2/(2*δ) ∧
    ∀ x ∈ Icc (0:ℝ) 1, Edge.profile A δ x ∈ uIcc 0 A := by
  refine ⟨Edges.trace A hδ,Edges.square A hδ,?_⟩
  intro x hx
  let m := min x δ + max 0 (x-(1-δ))
  have hd := hδ.1
  have hm : 0 ≤ m := add_nonneg (le_min hx.1 hd.le) (le_max_left _ _)
  have hu : m ≤ 2*δ := (add_le_add (min_le_right x δ)
    (max_le hd.le (by linarith [hx.2] : x-(1-δ) ≤ δ))).trans_eq (by ring)
  have h1 : 0 ≤ 1-m/(2*δ) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hu)
  have h2 : 1-m/(2*δ) ≤ 1 := sub_le_self _ (by positivity)
  have he : Edge.profile A δ x = A*(1-m/(2*δ)) := by unfold m Edge.profile; ring
  rw [he]
  rcases le_total 0 A with hp|hp
  · rw [uIcc_of_le hp]
    exact ⟨mul_nonneg hp h1,mul_le_of_le_one_right hp h2⟩
  · rw [uIcc_of_ge hp]
    exact ⟨by linarith only [mul_le_mul_of_nonpos_left h2 hp],mul_nonpos_of_nonpos_of_nonneg hp h1⟩

end Transport.Proofs
end
