/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.NeutralRoots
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

variable {F : ℝ → ℝ → ℝ} {x : ℝ}

lemma threshold_lower (hc : allModes c (fun s k => x ≤ F s k)) : x ≤ threshold c F :=
  le_ciInf fun i => le_ciInf fun l => hc (i+1) (l+1) (by omega) (by omega)

lemma threshold_upper (hc : allModes c (fun s k => 0 ≤ F s k)) (hj : 1 ≤ j) (hm : 1 ≤ m) :
    threshold c F ≤ F (spectrum j (wave c m)) (wave c m) := by
  let f := fun i l : ℕ => F (spectrum (i+1) (wave c (l+1))) (wave c (l+1))
  have h0 (i l : ℕ) : 0 ≤ f i l := hc _ _ (by omega) (by omega)
  have ho : BddBelow (Set.range fun i => ⨅ l, f i l) :=
    ⟨0,by rintro _ ⟨i,rfl⟩; exact le_ciInf (h0 i)⟩
  have hi : BddBelow (Set.range (f (j-1))) :=
    ⟨0,by rintro _ ⟨l,rfl⟩; exact h0 _ _⟩
  have h := (ciInf_le ho (j-1)).trans (ciInf_le hi (m-1))
  unfold f at h
  rw [Nat.sub_add_cancel hj,Nat.sub_add_cancel hm] at h
  exact h

lemma minimum_of_bound (hc : allModes c (fun s k => 0 ≤ F s k)) (hj : 1 ≤ j) (hm : 1 ≤ m)
    (hl : allModes c (fun s k => F (spectrum j (wave c m)) (wave c m) ≤ F s k)) :
    Minimum c F j m :=
  ⟨hj,hm,le_antisymm (threshold_lower hl) (threshold_upper hc hj hm)⟩

lemma lattice_integer (hL : c.Ly = 2*π) (m : ℕ) : wave c m = m := by
  rw [wave,hL]
  field_simp

lemma wave_tendsto (c : Params) : Tendsto (fun m : ℕ => wave c m) atTop atTop := by
  have hL := c.period_pos
  simpa only [wave,div_eq_inv_mul,mul_assoc] using!
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
      (show 0 < c.Ly⁻¹*(2*π) by positivity)

lemma linear_nonneg (ha : 0 < c.α) : allModes c (fun s k => 0 ≤ modeLinear c s k) :=
  fun _ _ hj hm => (linear_pos ha (Near.spectral_pos hj _) (Near.wave_pos c hm)).le

lemma linear_mono (ha : 0 < c.α) (hk : 0 < k) (hs : 0 < s) (hst : s ≤ t) :
    modeLinear c s k ≤ modeLinear c t k := by
  have hD := c.diff_pos
  have hR : 0 < c.R := div_pos ha c.visc_pos
  have ht := hs.trans_le hst
  unfold modeLinear
  gcongr

lemma radial_compare (hj : 1 ≤ j) (k : ℝ) : spectrum 1 k ≤ spectrum j k := by
  unfold spectrum
  gcongr

lemma lead_floor (hk : 0 < k) (hs : k^2 ≤ s) : k^2 ≤ lead s k := by
  have hw : k ≤ √(1+s) := Real.le_sqrt_of_sq_le (by linarith)
  rw [lead,le_div_iff₀ hk]
  exact mul_le_mul (by linarith) hw hk.le (by nlinarith)

lemma linear_floor (ha : 0 < c.α) (hk : 0 < k) (hs : k^2 ≤ s) :
    √(c.α*c.D)*k^2 ≤ modeLinear c s k := by
  have hD := c.diff_pos
  have hR := div_pos ha c.visc_pos
  have hn := (sq_nonneg k).trans hs
  refine (mul_le_mul_of_nonneg_left (lead_floor hk hs) (sqrt_nonneg _)).trans ?_
  unfold lead modeLinear Params.R
  rw [← mul_div_assoc,← mul_assoc]
  have h1 : 1+s ≤ 1+s+2*s^2/(c.α/c.μ) := le_add_of_nonneg_right (by positivity)
  have h2 : 1+s ≤ 1+s+s^2/(c.α/c.μ) := le_add_of_nonneg_right (by positivity)
  exact div_le_div_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left h1 (sqrt_nonneg _)) (Real.sqrt_le_sqrt h2)
    (sqrt_nonneg _) (by positivity)) hk.le

lemma linear_minimum (ha : 0 < c.α) : ∃ m, Minimum c (modeLinear c) 1 m := by
  let f (m : ℕ) := modeLinear c (spectrum 1 (wave c m)) (wave c m)
  have hx : Tendsto f cofinite atTop := by
    rw [Nat.cofinite_eq_atTop]
    have hD := c.diff_pos
    have h := ((wave_tendsto c).atTop_mul_atTop₀ (wave_tendsto c)).const_mul_atTop
      (show 0 < √(c.α*c.D) by positivity)
    apply tendsto_atTop_mono' atTop _ h
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [← sq]
    exact linear_floor ha (Near.wave_pos c hm) (le_add_of_nonneg_left (sq_nonneg _))
  obtain ⟨m,hm,hl⟩ := hx.exists_within_forall_le (Set.nonempty_Ici (a := 1))
  refine ⟨m,minimum_of_bound (linear_nonneg ha) le_rfl hm (fun i l hi hl' => ?_)⟩
  exact (hl l hl').trans (linear_mono ha (Near.wave_pos c hl')
    (Near.spectral_pos le_rfl _) (radial_compare hi _))

end Stability
end Transport.Proofs
