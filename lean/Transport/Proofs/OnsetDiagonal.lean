/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.OnsetCoercive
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

variable (H : Setup c r δ K₀ h η)

lemma gap_fraction {E G x : ℝ} (_hE : 0 < E) (hd : δ ∈ Ioc (0:ℝ) 1)
    (hx : (1+δ)*E^2 ≤ x^2) (hg : 0 ≤ G) (hu : G ≤ E + δ*E/5) :
    G^2 ≤ (1-δ/4)*x^2 := by
  have ht : (1+δ/5)^2 ≤ (1-δ/4)*(1+δ) := by
    nlinarith only [hd.1,mul_nonneg hd.1.le (sub_nonneg.mpr hd.2)]
  calc
    _ ≤ ((1+δ/5)*E)^2 := pow_le_pow_left₀ hg (by linarith only [hu]) _
    _ = (1+δ/5)^2*E^2 := mul_pow _ _ _
    _ ≤ (1-δ/4)*(1+δ)*E^2 := mul_le_mul_of_nonneg_right ht (sq_nonneg _)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hx (by linarith [hd.2])

include H in
lemma Setup.noncritical (hj : 1 ≤ j) (hm : 1 ≤ m) (hn : j ≠ 1 ∨ K₀ < wave c m) :
    (c.G+h-(if j=1 then η else 0))^2 ≤ (1-δ/4)*modeDrive c r j m ^ 2 := by
  by_cases h1 : j = 1
  · subst j
    rw [ite_eq_left rfl,H.drive]
    have hε := H.amplitude.2.2.2
    have hb : (critical c r+h+h-η)^2 ≤ critical c r ^ 2 :=
      pow_le_pow_left₀ (by linarith [hε.2]) (by linarith [hε.1]) _
    have hv := H.gap.2.2.2 m hm (hn.resolve_left (not_not.mpr rfl))
    have hy := sq_nonneg (modeDrive c r 1 m)
    have hz := mul_nonneg (sub_nonneg.mpr H.gap.1.2) hy
    exact hb.trans (by linarith only [hv,hz,hy])
  rw [ite_eq_right h1,sub_zero]
  exact gap_fraction H.crit H.gap.1 (H.gap.2.2.1 j (by omega) m hm)
    (add_nonneg c.drop_pos.le H.step.1.le) (by linarith only [H.drive,H.step_bound])

include H in
lemma Setup.det_fraction (hj : 1 ≤ j) (hm : 1 ≤ m)
    {g : ℝ} (hg : g^2 ≤ (1-δ/4)*modeDrive c r j m ^ 2) :
    let s := spectrum j (wave c m)
    (r*c.D*s^2-(1-r)*c.α)^2 + (wave c m*g)^2/4 ≤
      (1-kappa c r δ)^2*(a c r s * b c r s) := by
  let s := spectrum j (wave c m)
  have hs : 0 < s := spectral_pos hj _
  have hσ := sigma_le c H.hr (spectral_pi hj (wave c m))
  rw [chi,le_div_iff₀ (mul_pos (a_pos c H.hr hs) (b_pos c H.hr hs))] at hσ
  have hf := determinant_threshold c H.he H.ha r s (wave c m) H.hr hs (wave_pos c hm)
  change dissDet c.D c.α r s = wave c m ^ 2/4 * modeDrive c r j m ^ 2 at hf
  have hratio : (wave c m*g)^2/4 ≤ (1-δ/4)*dissDet c.D c.α r s := by
    rw [hf,mul_pow]
    linarith only [mul_le_mul_of_nonneg_left hg (sq_nonneg (wave c m))]
  have hκ : (1-kappa c r δ)^2 = 1-Onset.sigma c r*δ/4 := by
    rw [kappa,sub_sub_cancel,Real.sq_sqrt (sub_nonneg.mpr (fraction_range c H.hr H.gap.1).2.le)]
  have hδ := mul_le_mul_of_nonneg_left hσ H.gap.1.1.le
  rw [hκ]
  dsimp only [s] at hratio
  linarith only [hδ,hratio,det_identity c r (spectrum j (wave c m))]

include H in
lemma Setup.noncritical_floor (hm : 1 ≤ m) (i : ℕ) (hn : i ≠ 0 ∨ K₀ < wave c m)
    (n φ : ℕ → ℂ) :
    kappa c r δ * energyAt c r (spectrum (i+1) (wave c m)) (n i) (φ i) ≤
      Onset.diagonal c r h η (wave c m) n φ i := by
  have hs := spectral_pos (by omega : 1 ≤ i+1) (wave c m)
  have hd := H.det_fraction (by omega : 1 ≤ i+1) hm
    (H.noncritical (by omega : 1 ≤ i+1) hm (hn.imp_left (fun hi => by omega)))
  have hf := coercivity (a_pos c H.hr hs).le (b_pos c H.hr hs).le
    (sub_nonneg.mpr H.fraction.2) hd (n i) (φ i)
  simpa only [Onset.diagonal,energyAt,sub_sub_cancel,show i+1 = 1 ↔ i = 0 by omega] using hf

def firstCost (c : Params) (r δ η k : ℝ) := k^2*η^2*thirdCost c r/kappa c r δ

include H in
lemma Setup.critical_cost (hm : 1 ≤ m) (hk : wave c m ≤ K₀) :
    let k := wave c m
    let s := spectrum 1 k
    firstCost c r δ η k*(a c r s+b c r s) ≤ k^2/4*critical c r*(η-2*h) := by
  let T := spectrum 1 K₀
  let s := spectrum 1 (wave c m)
  have hw := wave_pos c hm
  have hs : 0 < s := spectral_pos le_rfl _
  have ht : s ≤ T := by unfold T s spectrum; gcongr
  have hk' := H.fraction.1
  have hE := H.crit
  have hc := third_pos c H.hr
  have hn : 0 ≤ firstCost c r δ η (wave c m) := by unfold firstCost; positivity
  refine (mul_le_mul_of_nonneg_left (add_le_add (a_mono c r ht) (b_mono c H.hr hs ht)) hn).trans_eq ?_
  rw [H.amplitude.2.2.1]
  unfold firstCost K8 T
  field_simp

include H in
lemma Setup.critical_floor (hm : 1 ≤ m) (hk : wave c m ≤ K₀) (n φ : ℕ → ℂ) :
    firstCost c r δ η (wave c m)*(‖n 0‖^2+‖φ 0‖^2) ≤
      Onset.diagonal c r h η (wave c m) n φ 0 := by
  let k := wave c m
  let s := spectrum 1 k
  have hs : 0 < s := spectral_pos le_rfl _
  have hk' := H.fraction.1
  have hc := third_pos c H.hr
  have hn : 0 ≤ firstCost c r δ η k := by unfold firstCost; positivity
  simp only [Onset.diagonal,zero_add,↓reduceIte]
  apply trace_floor (a_pos c H.hr hs) (b_pos c H.hr hs) hn
  have he := H.amplitude.2.2.2
  have hge := pow_le_pow_left₀ H.crit.le (critical_le c r le_rfl hm) 2
  have hsq : critical c r*(η-2*h)+(c.G+h-η)^2 ≤ modeDrive c r 1 m ^ 2 := by
    rw [H.drive]
    nlinarith only [hge,mul_nonneg he.1.le (sub_nonneg.mpr he.2)]
  refine (H.critical_cost hm hk).trans ?_
  rw [← det_identity,determinant_threshold c H.he H.ha r s k H.hr hs (wave_pos c hm)]
  have hh := mul_le_mul_of_nonneg_left hsq (sq_nonneg (wave c m))
  unfold modeDrive at hh
  unfold s k
  linarith only [hh]

end Near
end Transport.Proofs
