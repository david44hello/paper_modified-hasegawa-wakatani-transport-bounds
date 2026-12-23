/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.NeutralAdjacent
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

lemma first_spacing (hh : 0 < h) (ht : tie 1 h) :
    h^2 = (1+π^2)*((4:ℝ)^((1:ℝ)/3)-1)/(4-(4:ℝ)^((1:ℝ)/3)) := by
  let z := (4:ℝ)^((1:ℝ)/3)
  have hz : 0 < z := by unfold z; positivity
  have hz3 : z^3 = 4 := by
    unfold z
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have h4 : z < 4 := lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by rw [hz3]; norm_num)
  have he : tone h = tone (2*h) := by
    change tone ((↑(1:ℕ):ℝ)*h) = tone (((↑(1:ℕ):ℝ)+1)*h) at ht
    norm_num at ht
    exact ht
  have ha := congrArg (fun x : ℝ => x^2) he
  rw [tone_sq hh,tone_sq (by positivity)] at ha
  have h1 := base_pos
  have hc : (base+(2*h)^2)^3 = (z*(base+h^2))^3 := by
    rw [mul_pow z (base+h^2),hz3]
    field_simp at ha
    linarith only [ha]
  have hb := (pow_left_inj₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp hc
  change h^2 = base*(z-1)/(4-z)
  rw [eq_div_iff (sub_pos.mpr h4).ne']
  linarith only [hb]

lemma tied_minima (hm : 1 ≤ m) (hh : 0 < h) (ht : tie m h) (hL : c.Ly = 2*π/h) :
    Minimum c lead 1 m ∧ Minimum c lead 1 (m+1) := by
  have hs := bracket_minimum hm hh (straddle hm hh ht) hL
  change tone (leftWave m h) = tone (rightWave m h) at ht
  rw [best,ht,min_self] at hs
  refine ⟨⟨le_rfl,hm,?_⟩,⟨le_rfl,by omega,?_⟩⟩
  · rw [spacing hL hh m,hs]
    exact ht
  · rw [spacing_next hL hh m,hs]
    rfl

lemma unique_neighbor (hm : 1 ≤ m) (hh : 0 < h) (hb : Bracket m h) (hL : c.Ly = 2*π/h)
    (hnt : ¬ tie m h) : ∃ l : ℕ, UniqueMin c lead 1 l := by
  have he : tone (leftWave m h) ≠ tone (rightWave m h) := hnt
  have hs := bracket_minimum hm hh hb hL
  unfold best at hs
  rcases he.lt_or_gt with h1|h1
  · rw [min_eq_left h1.le] at hs
    refine ⟨m,⟨le_rfl,hm,?_⟩,?_⟩
    · rw [spacing hL hh,hs]; rfl
    intro j l hv
    obtain ⟨rfl,hl|hl⟩ := bracket_indices hm hh hb hL hv
    · exact ⟨rfl,hl⟩
    · subst l
      have hx := hv.2.2
      rw [spacing_next hL hh,hs] at hx
      exact (he hx.symm).elim
  · rw [min_eq_right h1.le] at hs
    refine ⟨m+1,⟨le_rfl,by omega,?_⟩,?_⟩
    · rw [spacing_next hL hh,hs]; rfl
    intro j l hv
    obtain ⟨rfl,hl|hl⟩ := bracket_indices hm hh hb hL hv
    · subst l
      have hx := hv.2.2
      rw [spacing hL hh,hs] at hx
      exact (he hx).elim
    · exact ⟨rfl,hl⟩

end Stability
open Stability

theorem adjacent_ties (m : ℕ) (hm : 1 ≤ m) :
    ∃ h : ℝ, 0 < h ∧ Neutral.tie m h ∧
      (m = 1 → h^2 = (1+π^2)*((4:ℝ)^((1:ℝ)/3)-1)/(4-(4:ℝ)^((1:ℝ)/3))) ∧
      ∀ c : Params, c.Ly = 2*π/h →
        Neutral.Minimum c Neutral.lead 1 m ∧ Neutral.Minimum c Neutral.lead 1 (m+1) := by
  obtain ⟨h,hh,ht⟩ := tie_exists hm
  exact ⟨h,hh,ht,by rintro rfl; exact first_spacing hh ht,fun _ hL => tied_minima hm hh ht hL⟩

end Transport.Proofs
