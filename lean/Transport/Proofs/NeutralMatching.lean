/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.NeutralDiscrete
public import Transport.Proofs.NeutralAdiabatic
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

lemma distinguished (hL : c.Ly = 2*π) :
    wave c 2 = 2 ∧ spectrum 1 (wave c 2) = target := by
  simp [lattice_integer hL,spectrum,target,show (2:ℝ)^2 = 4 by norm_num]

lemma selected {F : ℝ → ℝ → ℝ} (hL : c.Ly = 2*π) (h0 : 0 < R)
    (hF : F target 2 / R < √850)
    (h : ∀ s k : ℝ, 0 < s → 0 < k → coupled preferred s k ≤ F s k / R) :
    UniqueMin c F 1 2 := by
  have hf : allModes c (fun s k => 0 ≤ F s k) := by
    intro j m hj hm
    have hh := (coupled_nonneg c preferred j m hj hm).trans
      (h _ _ (Near.spectral_pos hj _) (Near.wave_pos c hm))
    simpa using (le_div_iff₀ h0).mp hh
  refine unique_criterion hf le_rfl (by decide) fun j m hj hm hn => ?_
  rw [(distinguished hL).2,(distinguished hL).1]
  exact (div_lt_div_iff_of_pos_right h0).mp
    (hF.trans_le ((away hL hj hm hn).trans (h _ _ (Near.spectral_pos hj _) (Near.wave_pos c hm))))

lemma preferred_value : coupled preferred target 2 = lead target 2 := match_eq target_pos _

lemma eventual_linear (he : c.μ = c.D) (hL : c.Ly = 2*π) :
    ∀ᶠ R : ℝ in atTop, UniqueMin (atRatio c R) (modeLinear (atRatio c R)) 1 2 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (lin_limit he target 2).eventually (gt_mem_nhds target_value)] with R hR h
  exact selected hL (scale_pos c hR) h fun _ _ hs hk =>
    (compare_lead preferred hs hk).trans (lin_lower he hR hs hk)

lemma eventual_energy (he : c.μ = c.D) (hL : c.Ly = 2*π) :
    ∀ᶠ R : ℝ in atTop, UniqueMin (atRatio c R) (modeNL (atRatio c R) preferred) 1 2 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (nl_limit he target_pos preferred 2).eventually
      (gt_mem_nhds (preferred_value.trans_lt target_value))] with R hR h
  exact selected hL (scale_pos c hR) h fun _ _ hs hk => nl_lower he hR hs hk preferred

end Stability
open Stability

theorem matching_lattice (c : Params) (hL : c.Ly = 2*π) :
    let r := Neutral.matching (π^2+4)
    r ∈ Ioo (0:ℝ) 1 ∧
    Neutral.UniqueMin c Neutral.lead 1 2 ∧
    Neutral.UniqueMin c (Neutral.coupled r) 1 2 ∧
    threshold c Neutral.lead = (5+π^2)*√(5+π^2)/2 ∧
    threshold c (Neutral.coupled r) = threshold c Neutral.lead := by
  intro r
  have hl : Neutral.UniqueMin c Neutral.lead 1 2 :=
    selected hL zero_lt_one (by rw [div_one]; exact target_value)
      (fun _ _ hs hk => by rw [div_one]; exact compare_lead preferred hs hk)
  have hn : Neutral.UniqueMin c (Neutral.coupled preferred) 1 2 :=
    selected hL zero_lt_one (by rw [div_one,preferred_value]; exact target_value)
      (fun _ _ _ _ => by rw [div_one])
  refine ⟨preferred_in,hl,hn,?_,?_⟩
  · rw [← hl.1.2.2,(distinguished hL).2,(distinguished hL).1,Neutral.lead,
      show 1+target = 5+π^2 by unfold target; ring]
  · change threshold c (Neutral.coupled preferred) = _
    rw [← hn.1.2.2,← hl.1.2.2,(distinguished hL).2,(distinguished hL).1,preferred_value]

theorem matching_limit (c : Params) (he : c.μ = c.D) (hL : c.Ly = 2*π) :
    let r := Neutral.matching (π^2+4)
    Tendsto (fun R => Neutral.linear (Neutral.atRatio c R) / √(R*c.D*c.D))
      atTop (𝓝 ((5+π^2)*√(5+π^2)/2)) ∧
    Tendsto (fun R => Neutral.energy (Neutral.atRatio c R) r / Neutral.linear (Neutral.atRatio c R))
      atTop (𝓝 1) := by
  obtain ⟨hr,_,_,hl,hn⟩ := matching_lattice c hL
  obtain ⟨hp,h1,_,h2⟩ := adiabatic_limits c he _ hr
  rw [hl] at h1
  rw [hn,div_self hp.ne'] at h2
  exact ⟨h1,h2⟩

end Transport.Proofs
