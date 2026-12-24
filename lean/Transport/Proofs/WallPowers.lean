/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.WallDissipation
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



namespace WallLimits

lemma power_rhs {a G ν L : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ G) (hd : 0 ≤ ν) (hl : 0 ≤ L) :
    ((2:ℝ)^(-(3:ℝ)/8)*ν^((3:ℝ)/8)*a^((1:ℝ)/16)*G^((23:ℝ)/16)*L^((1:ℝ)/16))^16 =
      (1:ℝ)/64 * ν^6*a*G^23*L := by
  simp only [mul_pow]
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_mul_natCast hd,
    ← Real.rpow_mul_natCast ha,← Real.rpow_mul_natCast hg,← Real.rpow_mul_natCast hl,
    show -(3:ℝ)/8*(↑(16:ℕ):ℝ) = -6 by norm_num,Real.rpow_neg (by norm_num)]
  norm_num [Real.rpow_ofNat]

lemma sixteen {a G ν L Z P : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ G) (hd : 0 ≤ ν)
    (hl : 0 ≤ L) (hz : 0 ≤ Z) (hp : 0 ≤ P)
    (hZ : Z ≤ G^2/4) (hP : ν*P ≤ √(a*G*L*Z)) :
    G*√ν*(Z*P)^((1:ℝ)/8) ≤
      (2:ℝ)^(-(3:ℝ)/8)*ν^((3:ℝ)/8)*a^((1:ℝ)/16)*G^((23:ℝ)/16)*L^((1:ℝ)/16) := by
  have hs := pow_le_pow_left₀ (mul_nonneg hd hp) hP 2
  rw [Real.sq_sqrt (by positivity)] at hs
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (16:ℕ) ≠ 0)).mp
  rw [power_rhs ha hg hd hl,mul_pow,mul_pow,
    show (√ν)^16 = ν^8 by rw [show (16:ℕ) = 2*8 by rfl,pow_mul,Real.sq_sqrt hd],
    ← Real.rpow_mul_natCast (mul_nonneg hz hp),show (1:ℝ)/8*(↑(16:ℕ):ℝ) = 2 by norm_num,
    Real.rpow_ofNat]
  calc
    _ = G^16*ν^6*Z^2 * (ν*P)^2 := by ring
    _ ≤ G^16*ν^6*Z^2 * (a*G*L*Z) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = G^17*ν^6*a*L * Z^3 := by ring
    _ ≤ G^17*ν^6*a*L * (G^2/4)^3 := by gcongr
    _ = _ := by ring

end WallLimits
open WallLimits

theorem strain_coupled_limit (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) :
    let Z := limsup (avg (normSq c (fluct c u.ζ))) atTop
    let P := limsup (avg (gradSq c u.ζ)) atTop
    let L := limsup (avg (flux c u)) atTop
    let D := layerConstant * (2/(3*π))^((1:ℝ)/4)
    c.D*P ≤ √(c.α*c.G*L*Z) ∧ √(c.α*c.G*L*Z) ≤ 1/2*√c.α*c.G^((3:ℝ)/2)*√L ∧
    L ≤ D*c.G*√c.D*(Z*P)^((1:ℝ)/8) ∧
    D*c.G*√c.D*(Z*P)^((1:ℝ)/8) ≤
      D*2^(-(3:ℝ)/8)*c.D^((3:ℝ)/8)*c.α^((1:ℝ)/16)*c.G^((23:ℝ)/16)*L^((1:ℝ)/16) := by
  intro Z P L D
  obtain ⟨hz,hp,_⟩ := equal_strain_bound hu he ha
  obtain ⟨_,hb,hl,hn⟩ := from_lift c _ (channel_lift c u _ hu)
  have hZ : Z ≤ c.G^2/4 := (strain_equal_moments c u hu he ha).1.2.2
  have hP := dissipation_limit hu he ha
  have hw := (strain_equal_limit c u hu he ha).2.2
  refine ⟨hP,moment_root ha hn hZ,?_,?_⟩
  · apply coupled_product hz hp
    intro δ hδ
    rw [normalized_limsup c hb hl]
    exact (hw δ hδ).2.2
  · have hD : 0 ≤ D := mul_nonneg StrainWidth.layer_pos.le (by positivity)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (sixteen ha.le c.drop_pos.le c.diff_pos.le hn hz hp hZ hP) hD

end Transport.Proofs
end
