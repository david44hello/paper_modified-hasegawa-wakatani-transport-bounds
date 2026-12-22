/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Dissipation
public import Transport.Defs.Onset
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

lemma wave_pos (c : Params) (hm : 1 ≤ m) : 0 < wave c m := by
  have hL := c.period_pos
  have h : 0 < m := hm
  unfold wave
  positivity

lemma spectral_pi (hj : 1 ≤ j) (k : ℝ) : π^2 ≤ spectrum j k := by
  exact le_trans (pow_le_pow_left₀ pi_pos.le
    (le_mul_of_one_le_left pi_pos.le (by exact_mod_cast hj : (1:ℝ) ≤ j)) 2)
    (le_add_of_nonneg_right (sq_nonneg k))

lemma spectral_one (hj : 1 ≤ j) (k : ℝ) : 1 ≤ spectrum j k :=
  (show 1 ≤ π^2 by nlinarith [Real.pi_gt_three]).trans (spectral_pi hj k)

lemma spectral_pos (hj : 1 ≤ j) (k : ℝ) : 0 < spectrum j k :=
  zero_lt_one.trans_le (spectral_one hj k)

lemma nonneg (c : Params) (r : ℝ) (j m : ℕ) : 0 ≤ modeDrive c r j m := by
  have hL := c.period_pos
  unfold modeDrive modeNL spectrum wave
  positivity

lemma critical_le (c : Params) (r : ℝ) (hj : 1 ≤ j) (hm : 1 ≤ m) :
    critical c r ≤ modeDrive c r j m := by
  let F := fun i l : ℕ => modeDrive c r (i+1) (l+1)
  have hi (i : ℕ) : 0 ≤ ⨅ l, F i l := le_ciInf fun _ => nonneg _ _ _ _
  have ho : BddBelow (Set.range (fun i => ⨅ l, F i l)) :=
    ⟨0,by rintro _ ⟨i,rfl⟩; exact hi i⟩
  have hb : BddBelow (Set.range (F (j-1))) :=
    ⟨0,by rintro _ ⟨l,rfl⟩; exact nonneg _ _ _ _⟩
  have hh := (ciInf_le ho (j-1)).trans (ciInf_le hb (m-1))
  unfold F at hh
  rw [Nat.sub_add_cancel hj,Nat.sub_add_cancel hm] at hh
  exact hh

lemma det_lower (c : Params) (hr : r ∈ Ioo (0:ℝ) 1) (hs : 0 ≤ s) :
    (1-r)*r*c.D^2*s^4 ≤ dissDet c.D c.α r s := by
  have hD := c.diff_pos
  have ha := c.coupling_nonneg
  have hr0 := hr.1
  have hr1 := sub_pos.mpr hr.2
  rw [determinant_factor]
  calc
    _ = (1-r)*c.D*s*(r*s)*(c.D*s^2) := by ring
    _ ≤ _ := by gcongr <;> linarith [mul_nonneg ha (show 0 ≤ 1+s by linarith)]

lemma growth (he : c.μ = c.D) (ha : 0 < c.α) (hr : r ∈ Ioo (0:ℝ) 1)
    (hj : 1 ≤ j) (hm : 1 ≤ m) :
    4*(1-r)*r*c.D^2*spectrum j (wave c m)^3 ≤ modeDrive c r j m ^ 2 := by
  have hk := wave_pos c hm
  have hs := spectral_pos hj (wave c m)
  have h1 := det_lower c hr hs.le
  rw [determinant_threshold c he ha r _ (wave c m) hr hs hk] at h1
  have h2 : wave c m ^ 2 ≤ spectrum j (wave c m) := le_add_of_nonneg_left (sq_nonneg _)
  have hr0 := hr.1
  have hr1 := sub_pos.mpr hr.2
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hk)
  unfold modeDrive
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
  linarith only [h1]

lemma critical_pos (he : c.μ = c.D) (ha : 0 < c.α) (hr : r ∈ Ioo (0:ℝ) 1) :
    0 < critical c r := by
  have hr0 := hr.1
  have hr1 := sub_pos.mpr hr.2
  have hD := c.diff_pos
  have hb : 0 < 4*(1-r)*r*c.D^2 := by positivity
  refine (Real.sqrt_pos.mpr hb).trans_le (le_ciInf fun i => le_ciInf fun l => ?_)
  refine Real.sqrt_le_iff.mpr ⟨nonneg _ _ _ _,?_⟩
  exact le_trans (le_mul_of_one_le_right hb.le (one_le_pow₀ (spectral_one (by omega) _)))
    (growth he ha hr (by omega : 1 ≤ i+1) (by omega : 1 ≤ l+1))

lemma det_factor_le (c : Params) (hr : r ∈ Ioo (0:ℝ) 1) (hs : 0 < s)
    (hst : s ≤ t) {d : ℝ} (_hd : 0 ≤ d) (h : d*s ≤ t) :
    d*dissDet c.D c.α r s ≤ dissDet c.D c.α r t := by
  have ht := hs.trans_le hst
  have hr0 := hr.1
  have hr1 := sub_pos.mpr hr.2
  have ha := c.coupling_nonneg
  have hD := c.diff_pos
  rw [determinant_factor,determinant_factor]
  calc
    _ = (1-r)*c.D*(d*s)*(1+r*s)*(c.D*s^2+c.α*(1+s)) := by ring
    _ ≤ _ := by gcongr

lemma radial_strict (he : c.μ = c.D) (ha : 0 < c.α) (hr : r ∈ Ioo (0:ℝ) 1)
    (hm : 1 ≤ m) : StrictMono (fun i : ℕ => modeDrive c r (i+1) m) := by
  intro i l hil
  have hk := wave_pos c hm
  have hi := spectral_pos (by omega : 1 ≤ i+1) (wave c m)
  have hl := spectral_pos (by omega : 1 ≤ l+1) (wave c m)
  have hs : spectrum (i+1) (wave c m) < spectrum (l+1) (wave c m) := by
    unfold spectrum
    gcongr
  have hD := c.diff_pos
  have h0 := hr.1
  have h1 := sub_pos.mpr hr.2
  have hd : dissDet c.D c.α r (spectrum (i+1) (wave c m)) <
      dissDet c.D c.α r (spectrum (l+1) (wave c m)) := by
    rw [determinant_factor,determinant_factor]
    gcongr
  rw [determinant_threshold c he ha r _ _ hr hi hk,
    determinant_threshold c he ha r _ _ hr hl hk] at hd
  exact lt_of_pow_lt_pow_left₀ 2 (nonneg c r (l+1) m)
    (lt_of_mul_lt_mul_left hd (by positivity))

end Near
end Transport.Proofs
