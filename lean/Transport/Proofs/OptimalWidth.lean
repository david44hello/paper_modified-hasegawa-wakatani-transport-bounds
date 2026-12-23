/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.UniformWall
public import Transport.Proofs.Decay
public import Transport.Proofs.Lift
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



namespace Width

lemma cube {g : ℝ} (hg : 0 < g) :
    (π^((4:ℝ)/3)/g^((2:ℝ)/3))^3 = π^4/g^2 := by
  rw [div_pow,← Real.rpow_mul_natCast pi_pos.le,← Real.rpow_mul_natCast hg.le]
  norm_num

lemma difference {d δ g : ℝ} (hd : 0 < d) (hδ : 0 < δ) (hg : 0 < g)
    (he : d^3 = π^4/g^2) :
    (1/(2*δ) + δ^2*g^2/(4*π^4)) - (1/(2*d) + d^2*g^2/(4*π^4)) =
      (δ-d)^2*(δ+2*d)/(4*δ*d^3) := by
  rw [← (eq_div_iff (by positivity)).mp he]
  field_simp
  ring

end Width

theorem wirtinger_fixed (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) (δ : ℝ) (hδ : layer δ) :
    Upper (c.nu (avg (flux c u))) (1/(2*δ) + δ^2*(c.G/c.D)^2/(4*π^4)) := by
  obtain ⟨⟨hb,hl,_⟩,_⟩ := from_lift c _ (channel_lift c u _ hu)
  exact ⟨hb,hl,UniformWall.limit_window hu he ha hδ⟩

theorem wirtinger_optimal_width (g : ℝ) (hg : 2*√2*π^2 ≤ g) :
    let d := π ^ ((4:ℝ)/3) / g ^ ((2:ℝ)/3)
    let F := fun δ : ℝ => 1/(2*δ) + δ^2*g^2/(4*π^4)
    layer d ∧ F d = 3/(4*π^((4:ℝ)/3))*g^((2:ℝ)/3) ∧
    ∀ δ > 0, F d ≤ F δ ∧ (F d = F δ ↔ δ = d) := by
  intro d F
  have hp : 0 < g := lt_of_lt_of_le (by positivity) hg
  have hd : 0 < d := by unfold d; positivity
  have hc : d^3 = π^4/g^2 := Width.cube hp
  have hval : F d = 3/(4*d) := by
    change 1/(2*d) + d^2*g^2/(4*π^4) = _
    rw [← (eq_div_iff (by positivity)).mp hc]
    field_simp
    ring
  refine ⟨⟨hd,?_⟩,?_,?_⟩
  · have hb := pow_le_pow_left₀ (by positivity) hg 2
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num)] at hb
    apply (pow_le_pow_iff_left₀ hd.le (by norm_num) (by decide : (3:ℕ) ≠ 0)).mp
    rw [hc,div_le_iff₀ (by positivity)]
    linarith only [hb]
  · rw [hval]
    unfold d
    field_simp
  · intro δ hδ
    by_cases he : δ = d
    · subst δ
      simp
    have hs : F d < F δ := by
      apply sub_pos.mp
      rw [show F δ-F d = (δ-d)^2*(δ+2*d)/(4*δ*d^3) from Width.difference hd hδ hp hc]
      have hne := sub_ne_zero.mpr he
      positivity
    exact ⟨hs.le,iff_of_false hs.ne he⟩

theorem wirtinger_low_drive (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (hg : c.G/c.D < 2*√2*π^2) :
    Tendsto (c.nu (avg (flux c u))) atTop (𝓝 1) := by
  have hs : √(2:ℝ) < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact energy_nu_limit hu he ((div_lt_iff₀ c.diff_pos).mp
    (hg.trans (mul_lt_mul_of_pos_right (by linarith : 2*√(2:ℝ) < 4) (by positivity))))

end Transport.Proofs
end
