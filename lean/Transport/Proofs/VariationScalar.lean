/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.DomeWeighted
public import Transport.Defs.Variation
public import Transport.Proofs.NeutralScalar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Set
open scoped Topology
namespace Transport.Proofs

namespace ScalarRate

def form (a b : ℝ) (w n φ : ℂ) :=
  (star n*(w*φ)).re - a*‖n‖^2 - b*‖φ‖^2

lemma complete (a b : ℝ) (w n φ : ℂ) :
    4*a*form a b w n φ =
      (‖w‖^2-4*a*b)*‖φ‖^2 - ‖(↑(2*a):ℂ)*n-w*φ‖^2 := by
  simp [form,Complex.sq_norm,Complex.normSq_apply]
  ring

lemma witness (a b : ℝ) (w : ℂ) :
    form a b w w (↑(2*a)) = a*(‖w‖^2-4*a*b) := by
  simp [form,Complex.sq_norm,Complex.normSq_apply,mul_pow,sq_abs]
  ring

lemma strict (a b : ℝ) (w : ℂ) (ha : 0 < a) :
    (∀ n φ : ℂ, (n ≠ 0 ∨ φ ≠ 0) → form a b w n φ < 0) ↔ ‖w‖^2 < 4*a*b := by
  constructor
  · intro h
    have ht := h w (↑(2*a)) (.inr (Complex.ofReal_ne_zero.mpr (by positivity)))
    rw [witness] at ht
    apply sub_neg.mp
    apply lt_of_mul_lt_mul_left _ ha.le
    rwa [mul_zero]
  · intro h n φ hne
    by_cases hz : φ = 0
    · have hn := hne.resolve_right (not_not.mpr hz)
      have hn' := norm_pos_iff.mpr hn
      simp [form, hz, mul_pos ha (sq_pos_of_pos hn')]
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 4*a)
    rw [mul_zero, complete]
    exact sub_neg.mpr ((mul_neg_of_neg_of_pos (sub_neg.mpr h)
      (sq_pos_of_pos (norm_pos_iff.mpr hz))).trans_le (sq_nonneg _))

lemma closed (a b : ℝ) (w : ℂ) (ha : 0 < a) :
    (∀ n φ : ℂ, form a b w n φ ≤ 0) ↔ ‖w‖^2 ≤ 4*a*b := by
  constructor
  · intro h
    have ht := h w (↑(2*a))
    rw [witness] at ht
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right ht ha)
  · intro h n φ
    apply nonpos_of_mul_nonpos_right _ (by positivity : 0 < 4*a)
    rw [complete]
    exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr h) (sq_nonneg _)).trans (sq_nonneg _))

end ScalarRate

theorem scalar_strict_iff (c : Params) (ε s k : ℝ) (hε : 0 < ε) (hs : 0 < s) :
    (∀ n φ : ℂ, (n ≠ 0 ∨ φ ≠ 0) → Variation.rate c ε s k n φ < 0) ↔
      ε^2*c.G^2*k^2+c.α^2*(1+ε)^2 < 4*ε*(c.D*s+c.α)*(c.μ*s^2+c.α) := by
  let w : ℂ := ↑(c.α*(1+ε))-Complex.I*↑(ε*c.G*k)
  have hw : ‖w‖^2 = ε^2*c.G^2*k^2+c.α^2*(1+ε)^2 := (dome_weighted_mode c ε s k 0 0).1
  have hD := c.diff_pos
  have ha := c.coupling_nonneg
  rw [← hw, mul_assoc 4 ε]
  have he (n φ : ℂ) : Variation.rate c ε s k n φ =
      ScalarRate.form (ε*(c.D*s+c.α)) (c.μ*s^2+c.α) w n φ :=
    (dome_weighted_mode c ε s k n φ).2
  simp_rw [he]
  exact ScalarRate.strict _ _ _ (by positivity)

theorem scalar_nonpositive_iff (c : Params) (ε s k : ℝ) (hε : 0 < ε) (hs : 0 < s) :
    (∀ n φ : ℂ, Variation.rate c ε s k n φ ≤ 0) ↔
      ε^2*c.G^2*k^2+c.α^2*(1+ε)^2 ≤ 4*ε*(c.D*s+c.α)*(c.μ*s^2+c.α) := by
  let w : ℂ := ↑(c.α*(1+ε))-Complex.I*↑(ε*c.G*k)
  have hw : ‖w‖^2 = ε^2*c.G^2*k^2+c.α^2*(1+ε)^2 := (dome_weighted_mode c ε s k 0 0).1
  have hD := c.diff_pos
  have ha := c.coupling_nonneg
  rw [← hw, mul_assoc 4 ε]
  have he (n φ : ℂ) : Variation.rate c ε s k n φ =
      ScalarRate.form (ε*(c.D*s+c.α)) (c.μ*s^2+c.α) w n φ :=
    (dome_weighted_mode c ε s k n φ).2
  simp_rw [he]
  exact ScalarRate.closed _ _ _ (by positivity)

theorem scalar_smaller (c : Params) (ε : ℝ) (hε : 0 < ε) (h : Variation.Nonpositive c ε)
    (g : ℝ) (hg : g ∈ Ioo 0 c.G) :
    (Growth.atDrop c g).G = g ∧ smallTest (Growth.atDrop c g) ε := by
  have hG : (Growth.atDrop c g).G = g := ite_eq_left hg.1
  refine ⟨hG, ?_⟩
  intro j m hj hm
  have hs : 0 < spectrum j (wave c m) := by unfold spectrum; positivity
  have hk : 0 < wave c m := by unfold wave; have := c.period_pos; positivity
  have hd := (scalar_nonpositive_iff c ε _ _ hε hs).mp (h j m hj hm)
  let s := spectrum j (wave c m)
  let k := wave c m
  change ε^2*(Growth.atDrop c g).G^2*k^2+c.α^2*(1+ε)^2 <
    4*ε*(c.D*s+c.α)*(c.μ*s^2+c.α)
  rw [hG]
  refine lt_of_lt_of_le ?_ hd
  exact add_lt_add_left (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hg.2 hg.1.le (by decide : 2 ≠ 0))
      (sq_pos_of_pos hε)) (sq_pos_of_pos hk)) _

theorem scalar_closed_obstruction (ξ : ℝ) (hξ : 0 < ξ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : Params, c.μ = c.D → c.Ly = 2*π →
      c.R ∈ Ioo (0:ℝ) δ → ∀ ε : ℝ, 0 < ε → Variation.Nonpositive c ε →
      c.G ≤ (Neutral.scalarLimit+ξ)*Neutral.linear c := by
  obtain ⟨δ,hδ,h⟩ := scalar_obstruction.2 ξ hξ
  refine ⟨δ,hδ,?_⟩
  intro c he hL hR ε hε htest
  let B := (Neutral.scalarLimit+ξ)*Neutral.linear c
  have upper (g : ℝ) (hg : g ∈ Ioo 0 c.G) : g ≤ B := by
    obtain ⟨heq,hs⟩ := scalar_smaller c ε hε htest g hg
    have h' := h (Growth.atDrop c g) he hL hR ε hε hs
    rw [heq] at h'
    exact h'
  by_contra! hgt
  have hb : max 0 B < c.G := max_lt c.drop_pos hgt
  obtain ⟨g,hg,hg'⟩ := exists_between hb
  exact (lt_of_le_of_lt (le_max_right _ _) hg).not_ge
    (upper g ⟨lt_of_le_of_lt (le_max_left _ _) hg,hg'⟩)

end Transport.Proofs
end
