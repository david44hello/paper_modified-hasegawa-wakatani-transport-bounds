/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SharedWindow
public import Transport.Proofs.Coefficients
import Mathlib.Topology.Order.LiminfLimsup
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
namespace Shared
open SkewFlux SharedSpectrum Master
open scoped ComplexConjugate

variable {c : Params} {u : Fields} {p : ℝ → ℝ} {t x T β γ : ℝ} {f g : Field} {m : ℤ}

lemma variance_bounded (hu : Solution c u .stressFree) :
    IsBoundedUnder (· ≤ ·) atTop (Variant.Q c u) := by
  obtain ⟨_,⟨B,hB⟩,_,_⟩ := from_lift c _ (channel_lift c u _ hu)
  have hG := c.drop_pos
  have hD := c.diff_pos
  have hμ := c.visc_pos
  have hd := mismatch_nonneg c
  have hk : 0 < c.κ := by unfold Params.κ; positivity
  let C := c.G/2 + c.d*√((c.G*B + energy c u 0)/c.D) +
    √(normSq c (u.pv c) 0/c.μ)/c.κ
  refine ⟨C^2,?_⟩
  change ∀ᶠ T in atTop, Variant.Q c u T ≤ C^2
  filter_upwards [eventually_ge_atTop (1:ℝ),
    show ∀ᶠ T in atTop, avg (flux c u) T ≤ B from hB] with T hT hF
  have ht := zero_lt_one.trans_le hT
  have he := div_le_self (energy_nonneg c u 0) hT
  have hv := div_le_self (normSq_nonneg c (u.pv c) 0) hT
  have hs : √(Variant.Q c u T) ≤ C := by
    refine (pv_mismatch c u hu T ht).2.trans ?_
    unfold C
    gcongr
  have hp : 0 ≤ Variant.Q c u T := avg_nonneg (normSq_nonneg _ _) ht
  simpa only [Real.sq_sqrt hp] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2

lemma Y_bounded (hu : Solution c u .stressFree) :
    IsBoundedUnder (· ≤ ·) atTop (Y c u) := by
  obtain ⟨B,hB⟩ := variance_bounded hu
  refine ⟨B/(c.μ*π^2),?_⟩
  change ∀ᶠ T in atTop, Y c u T ≤ B/(c.μ*π^2)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    show ∀ᶠ T in atTop, Variant.Q c u T ≤ B from hB] with T ht hh
  exact (shared_moments c u hu T ht).2.2.2.2.2.2.trans
    (div_le_div_of_nonneg_right hh (by have := c.visc_pos; positivity))

end Shared
open Shared

theorem shared_endpoint (c : Params) (u : Fields) (hu : Solution c u .stressFree) :
    IsBoundedUnder (· ≤ ·) atTop (Variant.Q c u) ∧
    IsBoundedUnder (· ≤ ·) atTop (SharedSpectrum.Y c u) ∧
    Tendsto (SharedSpectrum.remainder c u) atTop (𝓝 0) := by
  have hy := Y_bounded hu
  refine ⟨variance_bounded hu,hy,?_⟩
  obtain ⟨B,hB⟩ := hy
  have hk : 0 ≤ Variant.K c u 0 := div_nonneg (gradSq_nonneg _ _ _) (by norm_num)
  have he : Tendsto (fun T : ℝ => B * Variant.K c u 0/T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hl := he.sqrt
  rw [Real.sqrt_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    show ∀ᶠ T in atTop, SharedSpectrum.Y c u T ≤ B from hB] with T ht h
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h hk) ht.le)

end Transport.Proofs
end
