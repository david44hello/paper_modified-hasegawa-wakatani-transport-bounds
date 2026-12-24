/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.OnsetAbsorb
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
namespace Near
open Onset

variable {c : Params} {r s t k δ K₀ h η : ℝ} {j m : ℕ}

variable {n φ : ℕ → ℂ}

lemma energy_sum (c : Params) (hr : r ∈ Ioo (0:ℝ) 1) (hw : Domain k n φ) :
    Summable (fun i => energyAt c r (spectrum (i+1) k) (n i) (φ i)) := by
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_)
    ((hw.1.add hw.2).mul_left (c.D+c.α))
  · have hs := spectral_pos (by omega : 1 ≤ i+1) k
    have ha := a_pos c hr hs
    have hb := b_pos c hr hs
    unfold energyAt
    positivity
  let s := spectrum (i+1) k
  have hs : 1 ≤ s := spectral_one (by omega : 1 ≤ i+1) k
  have hr0 := hr.1
  have hr1 := sub_pos.mpr hr.2
  have hD := c.diff_pos
  have hα := c.coupling_nonneg
  have ha : a c r s ≤ (c.D+c.α)*s := by
    unfold a
    linarith only [mul_le_mul_of_nonneg_right (by linarith : 1-r ≤ s) hα]
  have hb : b c r s ≤ (c.D+c.α)*s^3 := by
    have hx : 1-r+r*s ≤ s := by nlinarith only [mul_nonneg hr1.le (sub_nonneg.mpr hs)]
    have hy : 1-r ≤ s^3 := by linarith [one_le_pow₀ hs (n := 3)]
    unfold b
    calc
      _ ≤ s*c.D*s^2+s^3*c.α := by gcongr
      _ = _ := by ring
  exact (add_le_add (mul_le_mul_of_nonneg_right ha (sq_nonneg ‖n i‖))
    (mul_le_mul_of_nonneg_right hb (sq_nonneg ‖φ i‖))).trans_eq (by
      change _ = (c.D+c.α)*(s*‖n i‖^2+s^3*‖φ i‖^2)
      ring)

variable (H : Setup c r δ K₀ h η)

include H in
lemma Setup.diag_sum (hm : 1 ≤ m) (hw : Domain (wave c m) n φ) :
    Summable (Onset.diagonal c r h η (wave c m) n φ) := by
  rw [← summable_nat_add_iff 1]
  have he := (summable_nat_add_iff 1).mpr (energy_sum c H.hr hw)
  refine (he.mul_left 2).of_norm_bounded fun i => ?_
  have lo (z : ℕ → ℂ) : 0 ≤ Onset.diagonal c r h η (wave c m) n z (i+1) := by
    have h1 := share_nonneg c H.hr H.gap.1 (wave c m) n z (i+1)
    have h2 := H.noncritical_floor hm (i+1) (.inl (by omega)) n z
    unfold halfShare at h1
    linarith only [h1,h2]
  rw [Real.norm_of_nonneg (lo φ)]
  have hneg := lo (-φ)
  have hz (x y : ℂ) : realPair x (-y) = -realPair x y := by simp [realPair]; ring
  simp only [Onset.diagonal,Pi.neg_apply,norm_neg,mul_neg Complex.I,hz] at hneg
  dsimp only [Onset.diagonal,energyAt]
  linarith only [hneg]

include H in
lemma Setup.edge_sum (hk : 0 < k) (hw : Domain k n φ) :
    Summable (edge r η k n φ) := by
  have hs : Summable (halfShare c r δ k n φ) := (energy_sum c H.hr hw).mul_left _
  refine (hs.add ((summable_nat_add_iff 2).mpr hs)).of_norm_bounded fun i => ?_
  rw [Real.norm_eq_abs]
  refine abs_le'.mpr ⟨?_,H.ordinary_edge hk n φ i⟩
  let N := Function.update n i (-n i)
  let V := Function.update φ i (-φ i)
  have h1 : N i = -n i := by simp [N]
  have h2 : V i = -φ i := by simp [V]
  have h3 : N (i+2) = n (i+2) := by simp [N]
  have h4 : V (i+2) = φ (i+2) := by simp [V]
  have hz : edge r η k N V i = -edge r η k n φ i := by
    simp only [edge,h1,h2,h3,h4]
    simp [realPair]
    ring
  have hx := H.ordinary_edge hk N V i
  rw [hz,neg_neg] at hx
  simpa only [halfShare,energyAt,h1,h2,h3,h4,norm_neg] using! hx

include H in
lemma Setup.form_limit (hm : 1 ≤ m) (hw : Domain (wave c m) n φ) :
    let k := wave c m
    Tendsto (fun N => (profile c r h η).block c k N n (Onset.pv k n φ))
      atTop (𝓝 (value c r h η k n φ)) := by
  have hd := (H.diag_sum hm hw).hasSum.tendsto_sum_nat
  have hs : Tendsto (fun N : ℕ => N-2) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b+2)] with N hN using by omega
  have ho := (H.edge_sum (wave_pos c hm) hw).hasSum.tendsto_sum_nat.comp hs
  refine ((hd.add ho).div_const h).congr' (Eventually.of_forall fun N => ?_)
  exact (div_eq_iff H.step.1.ne').mpr
    ((onset_split c r h η _ H.step.1 N n φ).symm.trans (mul_comm _ _))

end Near
open Near

theorem onset_domain (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (δ K₀ : ℝ) (gap : Onset.Gap c r δ K₀)
    (h : ℝ) (hh : h ∈ Ioc (0:ℝ) (Onset.radius c r δ K₀))
    (hg : c.G = Onset.critical c r + h)
    (m : ℕ) (hm : 1 ≤ m) (n φ : ℕ → ℂ) (hw : Onset.Domain (wave c m) n φ) :
    let η := Onset.root (Onset.K8 c r δ K₀) h
    let k := wave c m
    Summable (Onset.diagonal c r h η k n φ) ∧ Summable (Onset.edge r η k n φ) ∧
    Tendsto (fun N => (Onset.profile c r h η).block c k N n (Onset.pv k n φ))
      atTop (𝓝 (Onset.value c r h η k n φ)) ∧
    0 ≤ Onset.value c r h η k n φ := by
  intro η k
  have H : Setup c r δ K₀ h η := ⟨he,ha,hr,gap,hh,hg,rfl⟩
  have ht := H.form_limit hm hw
  exact ⟨H.diag_sum hm hw,H.edge_sum (wave_pos c hm) hw,ht,
    ge_of_tendsto ht (Eventually.of_forall (H.finite hm n φ))⟩

end Transport.Proofs
