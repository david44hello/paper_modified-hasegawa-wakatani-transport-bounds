/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.OnsetEigenvalues
public import Transport.Proofs.OnsetAlgebra
import Mathlib.Tactic.FunProp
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
namespace OnsetEstimates
open Onset Near

variable {c : Params} {r s t k δ K₀ h η : ℝ} {j m : ℕ}

lemma grow_modes (he : c.μ = c.D) (ha : 0 < c.α) (hr : r ∈ Ioo (0:ℝ) 1) (B : ℝ) :
    ∃ N : ℝ, ∀ j m : ℕ, 1 ≤ j → 1 ≤ m → N ≤ j+wave c m →
      B < modeDrive c r j m ^ 2 := by
  let A := 4*(1-r)*r*c.D^2
  have hA : 0 < A := by
    have hd := c.diff_pos
    have h₀ := hr.1
    have h₁ := sub_pos.mpr hr.2
    unfold A
    positivity
  refine ⟨2*(B/A+1),fun j m hj hm h => ?_⟩
  have h1 := spectral_one hj (wave c m)
  have hjp : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hu : (j:ℝ) ≤ j*π := le_mul_of_one_le_right (by positivity) (by linarith [pi_gt_three])
  have hs : B/A < spectrum j (wave c m) := by
    unfold spectrum
    nlinarith [sq_nonneg (wave c m-1)]
  apply lt_of_lt_of_le _ (growth he ha hr hj hm)
  have hpow := pow_le_pow_right₀ h1 (by decide : 1 ≤ (3:ℕ))
  rw [pow_one] at hpow
  exact (div_lt_iff₀' hA).mp (hs.trans_le hpow)

lemma finite_sublevel (he : c.μ = c.D) (ha : 0 < c.α) (hr : r ∈ Ioo (0:ℝ) 1) (B : ℝ) :
    {z : ℕ × ℕ | 1 ≤ z.1 ∧ 1 ≤ z.2 ∧ modeDrive c r z.1 z.2 ^ 2 ≤ B}.Finite := by
  obtain ⟨N,hN⟩ := grow_modes he ha hr B
  obtain ⟨j,hj⟩ := exists_nat_gt N
  obtain ⟨m,hm⟩ := exists_nat_gt (N*c.Ly/(2*π))
  refine ((Set.finite_Iic j).prod (Set.finite_Iic m)).subset ?_
  intro z hz
  have hl : (z.1:ℝ)+wave c z.2 < N :=
    lt_of_not_ge fun h => (hN _ _ hz.1 hz.2.1 h).not_ge hz.2.2
  have hu : (z.1:ℝ) ≤ j := by linarith [wave_pos c hz.2.1]
  have hv : wave c z.2 ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) z.1]
  have h₂ : (z.2:ℝ) ≤ m := by
    apply le_trans _ hm.le
    rw [le_div_iff₀ (by positivity),mul_comm (z.2:ℝ)]
    exact (div_le_iff₀ c.period_pos).mp hv
  exact ⟨by exact_mod_cast hu,by exact_mod_cast h₂⟩

end OnsetEstimates
open OnsetEstimates Near Onset

theorem onset_finite_modes (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
    StrictMonoOn (dissDet c.D c.α r) (Ioi 0) ∧
    (∀ B : ℝ, ∃ N : ℝ, ∀ j m : ℕ, 1 ≤ j → 1 ≤ m → N ≤ j+wave c m →
      B < Onset.modeDrive c r j m ^ 2) ∧
    {z : ℕ × ℕ | 1 ≤ z.1 ∧ 1 ≤ z.2 ∧
      Onset.modeDrive c r z.1 z.2 ^ 2 ≤ 2*Onset.critical c r ^ 2}.Finite := by
  refine ⟨?_,grow_modes he ha hr,finite_sublevel he ha hr _⟩
  intro s hs t ht h
  have hp : 0 < s := hs
  have ht' : 0 < t := ht
  have hD := c.diff_pos
  have h₀ := hr.1
  have h₁ := sub_pos.mpr hr.2
  rw [determinant_factor,determinant_factor]
  gcongr

theorem onset_entries (c : Params) (r h η k : ℝ) (hh : 0 < h) (n φ : ℕ → ℂ) :
    let P := Onset.profile c r h η
    (∀ i j : ℕ, cosEntry [(2,1)] i j =
      if i=0 ∧ j=0 then -1/2 else if i+2=j ∨ j+2=i then 1/2 else 0) ∧
    (∀ x, h*(P.aQ*P.pvSlope c x - (P.aE*P.densitySlope c x + P.lam/2)) =
      c.G+η*Real.cos (2*π*x)-(c.G-h)/2) ∧
    ∀ i : ℕ,
      let s := spectrum (i+1) k
      let z := Onset.mixed c r s k (Onset.effective c h η i)
      Onset.diagonal c r h η k n φ i =
        Onset.a c r s*‖n i‖^2 + Onset.b c r s*‖φ i‖^2 + 2*(star (n i)*z*φ i).re := by
  intro P
  refine ⟨?_,?_,?_⟩
  · intro i j
    rw [cosine_two,stencil]
    split_ifs <;> norm_num <;> omega
  · intro x
    simp only [P,profile,Profile.densitySlope,Profile.pvSlope,cosSeries,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,add_zero,Nat.cast_ofNat]
    field_simp
    ring
  · intro i
    dsimp only [Onset.diagonal,Onset.mixed,Onset.effective,realPair]
    simp only [Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im]
    ring

theorem onset_chi_continuous (c : Params) (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
    ContinuousOn (Onset.chi c r) (Ici (π^2)) ∧
    ∀ s ≥ π^2, 0 < Onset.chi c r s ∧ Onset.sigma c r ≤ Onset.chi c r s := by
  constructor
  · refine ContinuousOn.div (by unfold dissDet; fun_prop)
      (by unfold a b; fun_prop) ?_
    intro s hs
    have hp := (sq_pos_of_pos pi_pos).trans_le (mem_Ici.mp hs)
    exact (mul_pos (a_pos c hr hp) (b_pos c hr hp)).ne'
  · exact fun _ hs => ⟨(floor_pos c hr).trans_le (chi_range c hr hs).1, sigma_le c hr hs⟩

end Transport.Proofs
end
