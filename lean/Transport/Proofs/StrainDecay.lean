/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.StrainSubstitution
public import Transport.Proofs.Decay
public import Transport.Proofs.DecayWeighted
public import Transport.Proofs.EdgeDecay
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



namespace StrainWidth

lemma spectral_lower {j : ℕ} (hj : 1 ≤ j) (k : ℝ) : π^2 ≤ spectrum j k := by
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  exact (pow_le_pow_left₀ pi_pos.le (le_mul_of_one_le_left pi_pos.le hj') 2).trans
    (le_add_of_nonneg_right (sq_nonneg _))

lemma price_margin : 1920/(27*π^3)+4/π^6 < 230/100 := by
  have h : (31415/10000:ℝ) ≤ π := by linarith [Real.pi_gt_d20]
  refine lt_of_le_of_lt (b := 1920/(27*(31415/10000:ℝ)^3)+4/(31415/10000:ℝ)^6)
    ?_ (by norm_num)
  gcongr

end StrainWidth

theorem strain_mode_margin (j : ℕ) (hj : 1 ≤ j) (k : ℝ) :
    let s := spectrum j k
    27/4*π^4*k^2 ≤ s^3 ∧
    480*π*k^2 + 4 ≤ (1920/(27*π^3)+4/π^6)*s^3 ∧
    (1920/(27*π^3)+4/π^6)*s^3 < 230/100*s^3 := by
  intro s
  have hs : π^2 ≤ s := StrainWidth.spectral_lower hj k
  have hp : 0 < s := lt_of_lt_of_le (by positivity) hs
  have h1 : 27/4*π^4*k^2 ≤ s^3 := by
    by_cases hk : k = 0
    · rw [hk]
      simpa using pow_nonneg hp.le 3
    have h := (le_div_iff₀ (abs_pos.mpr hk)).mp (energy_symbol j hj k hk).2
    have ht := pow_le_pow_left₀ (by positivity) h 2
    change (3*√3*π^2/2*|k|)^2 ≤ (s*√s)^2 at ht
    rw [mul_pow,div_pow,mul_pow,mul_pow,Real.sq_sqrt (by norm_num),sq_abs,mul_pow,
      Real.sq_sqrt hp.le] at ht
    linarith only [ht]
  refine ⟨h1,?_,mul_lt_mul_of_pos_right StrainWidth.price_margin (by positivity)⟩
  rw [add_mul]
  apply add_le_add
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
    field_simp
    linarith
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hs 3)
      (by positivity))
    field_simp
    exact le_rfl

theorem strain_small_test (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (hl : lowDrive c) (hr : c.R ≤ 1) :
    let g := c.G/c.D
    c.R^2*g^2 ≤ 480*π ∧
    allModes c (fun s k => c.R^2*g^2*k^2 + (1+c.R^2)^2 < 4*(s+c.R)*(s^2+c.R)) ∧
    smallTest c (c.R^2) := by
  intro g
  have hR : 0 < c.R := div_pos ha c.visc_pos
  have h1 : c.R^2*g^2 ≤ 480*π := by
    have hl' : g^2*√c.R < 480*π := hl
    have hs : c.R ≤ √c.R := Real.le_sqrt_of_sq_le (by nlinarith)
    exact le_trans (by rw [mul_comm]; gcongr; nlinarith) hl'.le
  have h2 : allModes c (fun s k =>
      c.R^2*g^2*k^2 + (1+c.R^2)^2 < 4*(s+c.R)*(s^2+c.R)) := by
    intro j m hj _
    let s := spectrum j (wave c m)
    have hs : 0 < s := lt_of_lt_of_le (by positivity) (StrainWidth.spectral_lower hj (wave c m))
    have h3 : (1+c.R^2)^2 ≤ 4 := by
      calc
        _ ≤ (1+(1:ℝ)^2)^2 := by gcongr
        _ = 4 := by norm_num
    obtain ⟨_,hm,ht⟩ := strain_mode_margin j hj (wave c m)
    refine lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) h3)
      (lt_of_le_of_lt hm (ht.trans ?_))
    change 230/100*s^3 < 4*(s+c.R)*(s^2+c.R)
    have hn : 0 ≤ 4*c.R*(s+s^2+c.R) := by positivity
    linarith only [hn,pow_pos hs 3]
  refine ⟨h1,h2,?_⟩
  intro j m hj hm
  let k := wave c m
  let s := spectrum j k
  have hd := c.diff_pos
  have hl' : (c.R^2)^2*c.G^2*k^2 + c.α^2*(1+c.R^2)^2 =
      c.α^2*(c.R^2*g^2*k^2+(1+c.R^2)^2) := by
    unfold g
    rw [Params.R,he]
    field_simp
  have hr' : 4*c.R^2*(c.D*s+c.α)*(c.μ*s^2+c.α) =
      c.α^2*(4*(s+c.R)*(s^2+c.R)) := by
    rw [Params.R,he]
    field_simp
  change (c.R^2)^2*c.G^2*k^2 + c.α^2*(1+c.R^2)^2 < 4*c.R^2*(c.D*s+c.α)*(c.μ*s^2+c.α)
  rw [hl',hr']
  exact mul_lt_mul_of_pos_left (h2 j m hj hm) (by positivity)

theorem strain_low_decay (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) (hl : lowDrive c) : Decay c u := by
  rcases le_or_gt c.R 1 with hr|hr
  · have hR : 0 < c.R := div_pos ha c.visc_pos
    exact decay_weighted c u hu (c.R^2) (by positivity) (strain_small_test c he ha hl hr).2.2
  · obtain ⟨_,_,h,h'⟩ := strain_threshold c ha
    exact decay_energy c u hu he ha ((div_lt_iff₀ c.diff_pos).mp ((h hl hr).trans h'))

end Transport.Proofs
end
