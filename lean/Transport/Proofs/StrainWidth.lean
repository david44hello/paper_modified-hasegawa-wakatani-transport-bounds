/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Coefficients
public import Transport.Proofs.Optimize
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

namespace StrainWidth

lemma layer_power : layerConstant^4 = 32/405 := by
  unfold layerConstant
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma layer_pos : 0 < layerConstant := by unfold layerConstant; positivity

lemma fourth {m : ℝ} (hm : 0 < m) :
    ((5/2:ℝ)^((1:ℝ)/4)/√m)^4 = 5/(2*m^2) := by
  rw [div_pow,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 5/2),
    show (√m)^4 = m^2 by rw [show (4:ℕ)=2*2 by rfl,pow_mul,Real.sq_sqrt hm.le]]
  norm_num
  ring

lemma difference {δ d m : ℝ} (hδ : 0 < δ) (hd : 0 < d) (hm : 0 < m)
    (he : d^4 = 5/(2*m^2)) :
    (1/(2*δ) + δ^3*m^2/15) - (1/(2*d) + d^3*m^2/15) =
      (δ-d)^2*(δ^2+2*d*δ+3*d^2)/(6*δ*d^4) := by
  have ht : m^2 = 5/(2*d^4) := by
    field_simp at he ⊢
    linarith
  rw [ht]
  field_simp
  ring

end StrainWidth

theorem strain_width_high (m : ℝ) (hm : √40 ≤ m) :
    let d := (5/2:ℝ)^((1:ℝ)/4)/√m
    let F := fun δ : ℝ => 1/(2*δ) + δ^3*m^2/15
    layer d ∧ F d = layerConstant*√m ∧
    ∀ δ > 0, F d ≤ F δ ∧ (F d = F δ ↔ δ = d) := by
  intro d F
  have hp : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hd : 0 < d := by unfold d; positivity
  have he : d^4 = 5/(2*m^2) := StrainWidth.fourth hp
  have hw : d ≤ 1/2 := by
    apply (pow_le_pow_iff_left₀ hd.le (by norm_num) (by decide : (4:ℕ) ≠ 0)).mp
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hm 2
    rw [Real.sq_sqrt (by norm_num)] at hs
    rw [he,div_le_iff₀ (by positivity)]
    linarith
  refine ⟨⟨hd,hw⟩,?_,?_⟩
  · have hval : F d = 2/(3*d) := by
      unfold F
      field_simp at he ⊢
      linarith
    have hl := StrainWidth.layer_pos
    rw [hval]
    apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
    rw [div_pow,mul_pow,he,mul_pow,StrainWidth.layer_power,
      show (√m)^4 = m^2 by rw [show (4:ℕ)=2*2 by rfl,pow_mul,Real.sq_sqrt hp.le]]
    field_simp
    norm_num
  · intro δ hδ
    by_cases h : δ = d
    · subst δ
      simp
    have hs : F d < F δ := by
      apply sub_pos.mp
      unfold F
      rw [StrainWidth.difference hδ hd hp he]
      have := sub_ne_zero.mpr h
      positivity
    exact ⟨hs.le,iff_of_false hs.ne h⟩

theorem strain_width_low (m : ℝ) (hm : m ∈ Ico (0:ℝ) (√40)) :
    1/(2*(1/2:ℝ)) + (1/2:ℝ)^3*m^2/15 - 1 = m^2/120 ∧
    m^2/120 ≤ layerConstant*√m := by
  obtain ⟨hp,hl⟩ := hm
  have hc := StrainWidth.layer_pos
  refine ⟨by ring,?_⟩
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
  rw [div_pow,mul_pow,StrainWidth.layer_power,
    show (√m)^4 = m^2 by rw [show (4:ℕ)=2*2 by rfl,pow_mul,Real.sq_sqrt hp]]
  have hs := pow_le_pow_left₀ hp hl.le 2
  rw [Real.sq_sqrt (by norm_num)] at hs
  have ht := pow_le_pow_left₀ (sq_nonneg _) hs 3
  linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg m),sq_nonneg m]

theorem strain_width_bound (m X : ℝ) (hm : 0 ≤ m)
    (h : ∀ δ, layer δ → 1+X ≤ 1/(2*δ)+δ^3*m^2/15) :
    X ≤ layerConstant*√m ∧ (√40 ≤ m → 1+X ≤ layerConstant*√m) := by
  rcases lt_or_ge m (√40) with hl|hh
  · obtain ⟨he,hu⟩ := strain_width_low m ⟨hm,hl⟩
    exact ⟨(by linarith only [h (1/2) ⟨by norm_num,le_rfl⟩,he,hu]),
      fun hx => (hl.not_ge hx).elim⟩
  · obtain ⟨hd,he,_⟩ := strain_width_high m hh
    have ht := (h _ hd).trans_eq he
    exact ⟨by linarith only [ht],fun _ => ht⟩

end Transport.Proofs
end
