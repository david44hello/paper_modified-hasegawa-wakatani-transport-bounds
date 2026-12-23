/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.NeutralScalar
public import Transport.Defs.Dome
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

private lemma ratio_upper (c : Params) (hε : 0 < ε) (hs : 0 < s) (k : ℝ) :
    Dome.ratio c ε s k ≤
      (ε^2*c.G^2*k^2+c.α^2*(1+ε)^2)/(4*ε*c.D*c.μ*s^3) := by
  have hD := c.diff_pos
  have hμ := c.visc_pos
  have ha := c.coupling_nonneg
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  rw [show 4*ε*c.D*c.μ*s^3 = 4*ε*(c.D*s)*(c.μ*s^2) by ring]
  gcongr <;> linarith

private lemma tail_bound (c : Params) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ allModes c (fun s k =>
      k^2 ≤ s ∧ 0 ≤ Dome.ratio c ε s k ∧ Dome.ratio c ε s k ≤ C/s^2) := by
  have hD := c.diff_pos
  have hμ := c.visc_pos
  have ha := c.coupling_nonneg
  have hG := c.drop_pos
  refine ⟨(ε^2*c.G^2+c.α^2*(1+ε)^2)/(4*ε*c.D*c.μ),by positivity,?_⟩
  intro j m hj _
  let k := wave c m
  let s := spectrum j k
  have hs : 1 ≤ s := Near.spectral_one hj k
  have hp := zero_lt_one.trans_le hs
  have hk : k^2 ≤ s := le_add_of_nonneg_left (sq_nonneg _)
  refine ⟨hk,?_,(ratio_upper c hε hp k).trans ?_⟩
  · change 0 ≤ Dome.ratio c ε s k
    unfold Dome.ratio
    positivity
  calc
    _ ≤ ((ε^2*c.G^2+c.α^2*(1+ε)^2)*s)/(4*ε*c.D*c.μ*s^3) := by
      rw [add_mul]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact add_le_add (mul_le_mul_of_nonneg_left hk (by positivity))
        (le_mul_of_one_le_right (by positivity) hs)
    _ = _ := by change _ = _ / s^2; field_simp

private lemma finite_box (c : Params) (C : ℝ) :
    {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ spectrum p.1 (wave c p.2) ≤ C}.Finite := by
  obtain ⟨N,hN⟩ := exists_nat_gt C
  obtain ⟨M,hM⟩ := exists_nat_gt (C*c.Ly/(2*π))
  refine ((Set.finite_Iic N).prod (Set.finite_Iic M)).subset ?_
  rintro ⟨j,m⟩ ⟨hj,hm,hs⟩
  change spectrum j (wave c m) ≤ C at hs
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j from hj)
  have hw := Near.wave_pos c (show 1 ≤ m from hm)
  have hL := c.period_pos
  have hπ := Real.pi_gt_three
  have h1 : (j:ℝ) ≤ j*π := le_mul_of_one_le_right (by positivity) (by linarith)
  have hjC : (j:ℝ) ≤ C := by unfold spectrum at hs; nlinarith [sq_nonneg (wave c m)]
  have hwC : wave c m ≤ C := by
    unfold spectrum at hs
    nlinarith [sq_nonneg (wave c m-1), mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (j:ℝ))]
  have hmC : (m:ℝ) ≤ C*c.Ly/(2*π) := by
    rw [le_div_iff₀ (by positivity),mul_comm (m:ℝ)]
    exact (div_le_iff₀ hL).mp hwC
  exact ⟨by exact_mod_cast (show (j:ℝ) ≤ ↑N from hjC.trans hN.le),
    by exact_mod_cast (show (m:ℝ) ≤ ↑M from hmC.trans hM.le)⟩

end Comparison
open Comparison Stability

theorem dome_ratio_tail (c : Params) (ε : ℝ) (hε : 0 < ε) :
    (∃ C : ℝ, 0 < C ∧ allModes c (fun s k =>
      k^2 ≤ s ∧ 0 ≤ Dome.ratio c ε s k ∧ Dome.ratio c ε s k ≤ C/s^2)) ∧
    {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      1/2 < Dome.ratio c ε (spectrum p.1 (wave c p.2)) (wave c p.2)}.Finite := by
  have hb := tail_bound c hε
  refine ⟨hb, ?_⟩
  obtain ⟨C,_,hC⟩ := hb
  refine (finite_box c (2*C)).subset fun p h => ⟨h.1,h.2.1,?_⟩
  have hu := h.2.2.trans_le (hC _ _ h.1 h.2.1).2.2
  have hs := Near.spectral_one h.1 (wave c p.2)
  rw [lt_div_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le hs))] at hu
  nlinarith

theorem dome_ratio_explicit (c : Params) (ha : 0 < c.α) (hu : c.α ≤ √(c.D*c.μ))
    (hG : c.G ≤ c.D*c.μ/c.α) :
    let ε := c.α^2/(c.D*c.μ)
    ε ∈ Ioc (0:ℝ) 1 ∧ 1/(2*π^4) < 1 ∧ allModes c (fun s k =>
      Dome.ratio c ε s k ≤ (k^2+4)/(4*s^3) ∧ (k^2+4)/(4*s^3) ≤ 1/(2*π^4)) := by
  intro ε
  have hD := c.diff_pos
  have hμ := c.visc_pos
  have hG' := c.drop_pos
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1 := (div_le_one (by positivity)).mpr ((Real.le_sqrt ha.le (by positivity)).mp hu)
  have hprod : ε*c.G ≤ c.α := by
    calc
      _ ≤ ε*(c.D*c.μ/c.α) := mul_le_mul_of_nonneg_left hG he.le
      _ = c.α := by unfold ε; field_simp
  refine ⟨⟨he,he'⟩, (div_lt_one (by positivity)).mpr ?_, ?_⟩
  · linarith only [pow_le_pow_left₀ (by norm_num) Real.pi_gt_three.le 4]
  intro j m hj _
  let k := wave c m
  let s := spectrum j k
  have hs : π^2 ≤ s := Near.spectral_pi hj k
  have hp : 0 < s := Near.spectral_pos hj k
  have hk : k^2 ≤ s := le_add_of_nonneg_left (sq_nonneg _)
  refine ⟨(ratio_upper c he hp k).trans ?_, ?_⟩
  · calc
      _ ≤ (c.α^2*k^2+c.α^2*(1+1)^2)/(4*ε*c.D*c.μ*s^3) := by
        rw [← mul_pow]
        gcongr
      _ = (k^2+4)/(4*s^3) := by unfold ε; field_simp; ring
  · calc
      (k^2+4)/(4*s^3) ≤ (2*s)/(4*s^3) :=
        div_le_div_of_nonneg_right (by nlinarith [pi_gt_three]) (by positivity)
      _ = 1/(2*s^2) := by field_simp; norm_num
      _ ≤ 1/(2*π^4) := by
        rw [show π^4 = (π^2)^2 by ring]
        gcongr

end Transport.Proofs
end
