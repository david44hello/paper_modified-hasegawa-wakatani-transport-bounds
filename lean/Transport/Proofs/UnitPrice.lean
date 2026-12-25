/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.KineticBound
public import Transport.Proofs.Lift
public import Transport.Proofs.ChannelLift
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


/-- Actual unit-weight comparison before applying a cosine improvement. -/
theorem unweighted_pv (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) (hL : c.Ly = 2*π) :
    Weight.Dominates (fun _ => 1) 1 Weight.envelope ∧
    Upper (avg (flux c u)) (c.G^3*Weight.B c/4) ∧
    Upper (c.nu (avg (flux c u))) (1+c.G^2*Weight.B c/(4*c.D)) := by
  have hp := Kinetic.plain
  have hd : Weight.Dominates (fun _ => 1) 1 Weight.envelope := by
    apply Kinetic.constant_test
    intro j hj
    rw [Weight.envelope]
    split
    · exact le_rfl
    · have hj' : (2:ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
      rw [div_le_iff₀ (by positivity)]
      nlinarith
  have hG := c.drop_pos
  have hD := c.diff_pos
  obtain ⟨_,h₁,h₂,_⟩ := from_lift c _ (channel_lift c u _ hu)
  have hB := (weight_maximum c ha).1
  have hh := Radial.limit hu he zero_le_one hp
    (show 0 ≤ c.G^2*Weight.B c*1 by positivity)
    (fun _ _ => Radial.scaled_test hd (mul_nonneg (sq_nonneg c.G) hB.le))
    (Radial.pv_modes hu he ha hL)
  have hf : limsup (avg (flux c u)) atTop ≤ c.G^3*Weight.B c/4 :=
    le_of_mul_le_mul_left (hh.trans_eq (by ring)) hG
  refine ⟨hd,⟨h₁,h₂,hf⟩,upper_nu c _ h₁ h₂ ?_⟩
  apply add_le_add le_rfl
  exact (div_le_div_of_nonneg_right hf (mul_pos hD hG).le).trans_eq (by field_simp)

/-- Continuous frequency comparison after omitting viscosity in H only. -/
theorem unweighted_continuous (α : ℝ) (ha : 0 < α) :
    let d := fun (j : ℕ) (k : ℝ) => k^2/((1+spectrum j k)^2*α)
    let b := 1/(4*(1+π^2)*α)
    d 1 (√(1+π^2)) = b ∧ ∀ j : ℕ, 1 ≤ j → ∀ k : ℝ, d j k ≤ b := by
  intro d b
  constructor
  · simp only [d,b,spectrum,Nat.cast_one,one_mul,Real.sq_sqrt (by positivity : 0 ≤ 1+π^2)]
    field_simp
    ring
  · intro j hj k
    unfold d b
    rw [div_le_div_iff₀ (by unfold spectrum; positivity) (by positivity)]
    have hs := Kinetic.first_spectral k j hj
    have hsq := pow_le_pow_left₀ (by positivity) (add_le_add_right hs 1) 2
    nlinarith only [mul_le_mul_of_nonneg_right hsq ha.le,
      mul_nonneg (sq_nonneg (1+π^2-k^2)) ha.le]

end Transport.Proofs
end
