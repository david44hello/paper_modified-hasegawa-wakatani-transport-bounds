/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.DomeDecimals
public import Transport.Proofs.CoupledRate
public import Transport.Proofs.DecayWeighted
public import Transport.Proofs.Conduction
import Mathlib.Order.ConditionallyCompleteLattice.Finset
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
namespace Comparison
open Neutral Stability

variable {c : Params} {r s t k R h ε : ℝ} {j m : ℕ}

private lemma scalar_test_iff (c : Params) (hε : 0 < ε) (s : ℝ) (hk : 0 < k) :
    c.G < Dome.scalarMode c ε s k ↔
      ε^2*c.G^2*k^2 + c.α^2*(1+ε)^2 < 4*ε*(c.D*s+c.α)*(c.μ*s^2+c.α) := by
  have hG := c.drop_pos
  rw [Dome.scalarMode, lt_div_iff₀ (by positivity), Real.lt_sqrt (by positivity)]
  constructor <;> intro h <;> linarith only [h]

private lemma sample_pos (i : Fin 150) : 0 < Dome.sampleR i := by
  unfold Dome.sampleR
  positivity

private lemma plotted_bound (c : Params) :
    ∃ j : Fin 122, IsGreatest (Set.range (fun l => threshold c (Dome.scalarMode c
      (Dome.sampleWeight l)))) (threshold c (Dome.scalarMode c (Dome.sampleWeight j))) ∧
      Dome.solid c = max (Neutral.energy c (465/1000))
        (threshold c (Dome.scalarMode c (Dome.sampleWeight j))) := by
  let f j := threshold c (Dome.scalarMode c (Dome.sampleWeight j))
  obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := f)
  refine ⟨j,⟨mem_range_self j,?_⟩,?_⟩
  · rintro _ ⟨l,rfl⟩
    exact (le_ciSup (Set.finite_range f).bddAbove l).trans_eq hj.symm
  · exact congrArg (max (Neutral.energy c (465/1000))) hj.symm

/-- The exact scaled squared drive of mode (1,2) at the illustrated parameters. -/
private def value (x : ℝ) :=
  (1+x+2*x^2/10000)^2 * (1+x+x^2/10000)/4

private lemma value_interval :
    value target ∈ Ioo (100*(2876215/1000000:ℝ)^2) (100*(2876225/1000000:ℝ)^2) := by
  have hl : 138696044010/10000000000 ≤ target := by unfold target; linarith only [pi_lower]
  have hu : target ≤ 138696044011/10000000000 := by unfold target; linarith only [pi_upper]
  have hp := target_pos
  constructor
  · refine lt_of_lt_of_le (b := value (138696044010/10000000000)) (by norm_num [value]) ?_
    unfold value
    gcongr
  · refine lt_of_le_of_lt (b := value (138696044011/10000000000)) ?_ (by norm_num [value])
    unfold value
    gcongr

private lemma site_interval (hd : c.D = 1/1000) (ha : c.α = 10) (hR : c.R = 10000) :
    modeLinear c target 2 ∈ Ioo (2876215/1000000:ℝ) (2876225/1000000) := by
  have hp := target_pos
  have h : modeLinear c target 2 ^ 2 = value target/100 := by
    rw [modeLinear, hd,ha,hR,div_pow,mul_pow,mul_pow,
      Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    unfold value
    ring
  constructor
  · apply lt_of_pow_lt_pow_left₀ 2 (linear_pos (by linarith : 0 < c.α) hp (by norm_num)).le
    rw [h]
    linarith only [value_interval.1]
  · apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [h]
    linarith only [value_interval.2]

end Comparison
open Comparison Stability Neutral

theorem dome_scalar_threshold (c : Params) (ε : ℝ) (hε : 0 < ε) :
    (c.G < threshold c (Dome.scalarMode c ε) → smallTest c ε) ∧
    (smallTest c ε → c.G ≤ threshold c (Dome.scalarMode c ε)) := by
  have hnn : allModes c (fun s k => 0 ≤ Dome.scalarMode c ε s k) := by
    intro j m _ hm
    have := Near.wave_pos c hm
    unfold Dome.scalarMode
    positivity
  constructor
  · intro h j m hj hm
    exact (scalar_test_iff c hε _ (Near.wave_pos c hm)).mp
      (h.trans_le (threshold_upper hnn hj hm))
  · intro h
    exact threshold_lower fun j m hj hm =>
      ((scalar_test_iff c hε _ (Near.wave_pos c hm)).mpr (h _ _ hj hm)).le

theorem dome_figure_samples (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (hd : c.D = 1/1000) (hL : c.Ly = 2*π)
    (i : Fin 150) (hR : c.R = Dome.sampleR i) :
    (∃ j : Fin 122, IsGreatest (Set.range (fun l => threshold c (Dome.scalarMode c
      (Dome.sampleWeight l)))) (threshold c (Dome.scalarMode c (Dome.sampleWeight j)))) ∧
    (c.G < Dome.solid c → Decay c u) ∧
    (Neutral.linear c < c.G → Solution c ⟨0,0⟩ .stressFree ∧
      ∃ j m : ℕ, 1 ≤ j ∧ 1 ≤ m ∧ ∃ z : ℂ,
        Neutral.Eigen c (spectrum j (wave c m)) (wave c m) z ∧ 0 < z.re) := by
  have ha : 0 < c.α := by
    have hr : 0 < c.R := hR.symm ▸ sample_pos i
    rw [Params.R, he, hd] at hr
    linarith
  have hg (hG : linear c < c.G) : ∃ j m : ℕ, 1 ≤ j ∧ 1 ≤ m ∧ ∃ z : ℂ,
      Eigen c (spectrum j m) m z ∧ 0 < z.re := by
    simpa only [lattice_integer hL] using (linear_threshold c he ha).2.2.2.mpr hG
  obtain ⟨j,hj,heq⟩ := plotted_bound c
  refine ⟨⟨j,hj⟩,fun hG => ?_,fun hG => ⟨(conduction c .stressFree).1,
    by simpa only [lattice_integer hL] using hg hG⟩⟩
  rw [heq, lt_max_iff] at hG
  rcases hG with h|h
  · exact decay_nl c u hu he ha (465/1000) (by constructor <;> norm_num) h
  · have hjp : 0 < Dome.sampleWeight j := by unfold Dome.sampleWeight; positivity
    exact decay_weighted c u hu _ hjp ((dome_scalar_threshold c _ hjp).1 h)

theorem dome_figure_onset (c : Params) (he : c.μ = c.D) (hd : c.D = 1/1000)
    (hL : c.Ly = 2*π) (hR : c.R = 10000) :
    Neutral.UniqueMin c (modeLinear c) 1 2 ∧
    Neutral.linear c ∈ Ioo (2876215/1000000:ℝ) (2876225/1000000) ∧
    Neutral.linear c < 16/5 ∧ Neutral.linear c < 10 := by
  have ha : c.α = 10 := by
    rw [Params.R,he,hd] at hR
    linarith
  have hα : 0 < c.α := by linarith
  have hD := c.diff_pos
  have ht := site_interval hd ha hR
  have hu : modeLinear c target 2 / √(c.α*c.D) < √850 := by
    rw [ha,hd,div_lt_iff₀ (by positivity)]
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
    exact (pow_le_pow_left₀ (linear_pos hα target_pos (by norm_num)).le ht.2.le 2).trans_lt
      (by norm_num)
  have hm : UniqueMin c (modeLinear c) 1 2 := by
    apply selected hL (by positivity : 0 < √(c.α*c.D)) hu
    intro s k hs hk
    have hpos : 0 < c.R := by linarith
    refine (compare_lead preferred hs hk).trans ?_
    rw [modeLinear,lead,le_div_iff₀ (by positivity),div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hk.le
    rw [mul_comm _ (√(c.α*c.D)), ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
      (by positivity)) (Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity)))
      (Real.sqrt_nonneg _) (by positivity)
  have heq : linear c = modeLinear c target 2 := by
    rw [linear,← hm.1.2.2,(distinguished hL).2,(distinguished hL).1]
  rw [heq]
  exact ⟨hm,ht,by linarith [ht.2],by linarith [ht.2]⟩

end Transport.Proofs
end
