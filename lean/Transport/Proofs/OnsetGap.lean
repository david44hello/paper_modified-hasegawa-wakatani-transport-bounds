/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.OnsetSpectrum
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

lemma large_gap (he : c.μ = c.D) (ha : 0 < c.α) (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ K₀ > 0, ∀ j : ℕ, 1 ≤ j → ∀ m : ℕ, 1 ≤ m → K₀ < wave c m →
      2*critical c r ^ 2 ≤ modeDrive c r j m ^ 2 := by
  let B := 4*(1-r)*r*c.D^2
  have hr0 := hr.1
  have hr1 := sub_pos.mpr hr.2
  have hD := c.diff_pos
  have hB : 0 < B := by unfold B; positivity
  refine ⟨max 1 (2*critical c r^2/B),by positivity,fun j hj m hm hk => ?_⟩
  have ⟨hk1,hk2⟩ := max_lt_iff.mp hk
  have hs : wave c m ≤ spectrum j (wave c m) :=
    (show wave c m ≤ wave c m ^ 2 by nlinarith).trans (le_add_of_nonneg_left (sq_nonneg _))
  have hs' : spectrum j (wave c m) ≤ spectrum j (wave c m)^3 :=
    le_self_pow₀ (spectral_one hj _) (by decide)
  exact ((div_le_iff₀' hB).mp (hk2.le.trans (hs.trans hs'))).trans (growth he ha hr hj hm)

lemma radial_gap (he : c.μ = c.D) (ha : 0 < c.α) (hr : r ∈ Ioo (0:ℝ) 1)
    (hδ : 0 < δ) (hgap : δ*(π^2+K₀^2) ≤ 3*π^2)
    (hj : 2 ≤ j) (hm : 1 ≤ m) (hK : wave c m ≤ K₀) :
    (1+δ)*critical c r ^ 2 ≤ modeDrive c r j m ^ 2 := by
  have hk := wave_pos c hm
  have hs := spectral_pos (by decide : 1 ≤ 1) (wave c m)
  have ht := spectral_pos (by omega : 1 ≤ j) (wave c m)
  have hsq : (2*π)^2 ≤ ((j:ℝ)*π)^2 := by gcongr; exact_mod_cast hj
  have hbound := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk.le hK 2) hδ.le
  have hl : (1+δ)*spectrum 1 (wave c m) ≤ spectrum j (wave c m) := by
    simp only [spectrum,Nat.cast_one,one_mul]
    linarith only [hbound,hgap,hsq]
  have hd := det_factor_le c hr hs (by nlinarith) (by positivity) hl
  rw [determinant_threshold c he ha r _ _ hr hs hk,
    determinant_threshold c he ha r _ _ hr ht hk] at hd
  have hv := pow_le_pow_left₀ (critical_pos he ha hr).le
    (critical_le c r (by decide : 1 ≤ 1) hm) 2
  refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 1+δ)).trans ?_
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hk)
  unfold modeDrive
  linarith only [hd]

end Near
open Near

theorem onset_spectrum (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
    0 < Onset.critical c r ∧
    (∀ m : ℕ, 1 ≤ m → StrictMono (fun i : ℕ => Onset.modeDrive c r (i+1) m)) ∧
    (∀ j m : ℕ, 1 ≤ j → 1 ≤ m →
      4*(1-r)*r*c.D^2*spectrum j (wave c m)^3 ≤ Onset.modeDrive c r j m ^ 2) ∧
    ∃ δ K₀, Onset.Gap c r δ K₀ := by
  refine ⟨critical_pos he ha hr,fun _ hm => radial_strict he ha hr hm,
    fun _ _ hj hm => growth he ha hr hj hm,?_⟩
  obtain ⟨K₀,hK,hl⟩ := large_gap he ha hr
  let δ := min 1 (3*π^2/(π^2+K₀^2))
  have hδ : δ ∈ Ioc (0:ℝ) 1 := ⟨by unfold δ; positivity,min_le_left _ _⟩
  refine ⟨δ,K₀,hδ,hK,fun j hj m hm => ?_,hl 1 le_rfl⟩
  rcases le_or_gt (wave c m) K₀ with h|h
  · exact radial_gap he ha hr hδ.1 ((le_div_iff₀ (by positivity)).mp (min_le_right _ _))
      hj hm h
  · exact le_trans (mul_le_mul_of_nonneg_right (by linarith [hδ.2] : 1+δ ≤ 2) (sq_nonneg _))
      (hl j (by omega) m hm h)

end Transport.Proofs
