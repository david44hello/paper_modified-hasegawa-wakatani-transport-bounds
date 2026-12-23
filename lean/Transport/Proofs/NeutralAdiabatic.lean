/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.NeutralRatio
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

/-- An upper comparison needs just one nearly minimizing mode of the
limiting spectrum. The lower comparison holds simultaneously at all modes. -/
lemma infimum_limit (c : Params) (F : ℝ → ℝ → ℝ) (G : ℝ → ℝ → ℝ → ℝ)
    (hf : allModes c (fun s k => 0 ≤ F s k))
    (hl : ∀ R > 0, ∀ s k : ℝ, 0 < s → 0 < k → F s k ≤ G R s k / scale c R)
    (ht : ∀ s k : ℝ, 0 < s → 0 < k →
      Tendsto (fun R => G R s k / scale c R) atTop (𝓝 (F s k))) :
    Tendsto (fun R => threshold c (G R) / scale c R) atTop (𝓝 (threshold c F)) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    refine ha.trans_le ((le_div_iff₀ (scale_pos c hR)).mpr (threshold_lower ?_))
    intro j m hj hm
    refine (le_div_iff₀ (scale_pos c hR)).mp ?_
    exact (threshold_upper hf hj hm).trans (hl R hR _ _ (Near.spectral_pos hj _) (Near.wave_pos c hm))
  · unfold threshold at hb
    obtain ⟨i,hi⟩ := exists_lt_of_ciInf_lt hb
    obtain ⟨l,h⟩ := exists_lt_of_ciInf_lt hi
    have hj : 1 ≤ i+1 := by omega
    have hm : 1 ≤ l+1 := by omega
    have hs := Near.spectral_pos hj (wave c (l+1))
    have hk := Near.wave_pos c hm
    filter_upwards [eventually_gt_atTop (0:ℝ),(ht _ _ hs hk).eventually (gt_mem_nhds h)] with R hR hu
    have hn : allModes c (fun s k => 0 ≤ G R s k) := by
      intro j m hj' hm'
      have he := (hf j m hj' hm').trans (hl R hR _ _ (Near.spectral_pos hj' _) (Near.wave_pos c hm'))
      simpa using (le_div_iff₀ (scale_pos c hR)).mp he
    exact lt_of_le_of_lt
      (div_le_div_of_nonneg_right (threshold_upper hn hj hm) (scale_pos c hR).le) hu

lemma linear_limit (he : c.μ = c.D) :
    Tendsto (fun R => linear (atRatio c R)/scale c R) atTop (𝓝 (threshold c lead)) :=
  infimum_limit c lead (fun R => modeLinear (atRatio c R)) (lead_nonneg c)
    (fun _ hR _ _ hs hk => lin_lower he hR hs hk) (fun s k _ _ => lin_limit he s k)

lemma energy_limit (he : c.μ = c.D) (r : ℝ) :
    Tendsto (fun R => Neutral.energy (atRatio c R) r/scale c R) atTop
      (𝓝 (threshold c (coupled r))) :=
  infimum_limit c (coupled r) (fun R => modeNL (atRatio c R) r) (coupled_nonneg c r)
    (fun _ hR _ _ hs hk => nl_lower he hR hs hk r) (fun _ k hs _ => nl_limit he hs r k)

end Stability
open Stability

theorem adiabatic_limits (c : Params) (he : c.μ = c.D) (r : ℝ) (_hr : r ∈ Ioo (0:ℝ) 1) :
    0 < threshold c Neutral.lead ∧
    Tendsto (fun R => Neutral.linear (Neutral.atRatio c R) / √(R*c.D*c.D)) atTop
      (𝓝 (threshold c Neutral.lead)) ∧
    Tendsto (fun R => Neutral.energy (Neutral.atRatio c R) r / √(R*c.D*c.D)) atTop
      (𝓝 (threshold c (Neutral.coupled r))) ∧
    Tendsto (fun R => Neutral.energy (Neutral.atRatio c R) r / Neutral.linear (Neutral.atRatio c R))
      atTop (𝓝 (threshold c (Neutral.coupled r) / threshold c Neutral.lead)) := by
  have hl := linear_limit he
  have hn := energy_limit he r
  refine ⟨lead_lower c,hl,hn,?_⟩
  refine (hn.div hl (lead_lower c).ne').congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  exact div_div_div_cancel_right₀ (scale_pos c hR).ne' _ _

end Transport.Proofs
