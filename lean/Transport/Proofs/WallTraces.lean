/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.WallProjected
public import Transport.Proofs.WallAbsolute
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
namespace WallEstimate
open WallStrain Channel
open scoped ComplexConjugate

variable {c : Params} {u : Fields} {δ t x T : ℝ} {f g : Field} {m : ℤ}

open Layers

lemma slice_cont (hf : Regular f) (c : Params) (ht : 0 ≤ t) :
    ContinuousOn (slice c f t) (Icc 0 1) :=
  (zonal_radial (hf.prod hf) c ht).sqrt

lemma product_abs (hf : Regular f) (hg : Regular g) (c : Params) (ht : 0 ≤ t)
    (hx : x ∈ Icc (0:ℝ) 1) :
    |zonal c (f*(-g)) t x| ≤ slice c g t x * slice c f t x :=
  optimize_pair (zonal_sq c g t x) (zonal_sq c f t x)
    (Edges.slice_abs c hf hg ht hx)

/-- Test against the endpoint slice and integrate its scalar pairing with the
radial derivative. The fixed slice is held constant in the radial variable. -/
lemma slice_test (hf : smooth f) (c : Params) (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1)
    {a b : ℝ} (hab : a ≤ b) (hs : Icc a b ⊆ Icc (0:ℝ) 1) {ε : ℝ} (he : |ε| = 1)
    (h : ∀ y, fluct c f t b y - fluct c f t a y = ε * fluct c f t x y) :
    slice c (fluct c f) t x ≤ ∫ r in a..b, slice c (fluct c (dx f)) t r := by
  let F := fluct c f
  let R := fluct c (dx f)
  let V : Field := fun _ _ y => F t x y
  have hr : Regular R := fluct_regular hf.dx.cont c
  have hv : Regular V :=
    ((regular_slice (fluct_regular hf.cont c) ht hx).comp
      (continuous_snd.comp continuous_snd)).continuousOn
  have eq (y) : (∫ r in a..b, (R * (-V)) t r y) = (-ε) * (F*F) t x y := by
    have hh : (∫ r in a..b, R t r y) = F t b y - F t a y := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
        ((regular_radial (fluct_regular hf.cont c) ht y).mono hs)
      · intro r hr'
        have hi : r ∈ Ioo (0:ℝ) 1 := by
          have ha := hs (left_mem_Icc.mpr hab)
          have hb := hs (right_mem_Icc.mpr hab)
          exact ⟨ha.1.trans_lt hr'.1,hr'.2.trans_le hb.2⟩
        exact (fluct_dx hf c ht (Ioo_subset_Icc_self hi) y).hasDerivAt
          (Icc_mem_nhds hi.1 hi.2)
      · exact ((regular_radial hr ht y).mono hs).intervalIntegrable_of_Icc hab
    change (∫ r in a..b, R t r y * (-F t x y)) = -ε*(F t x y * F t x y)
    rw [intervalIntegral.integral_mul_const,hh,h y]
    unfold F
    ring
  have hprod : Regular (R*(-V)) := hr.prod (show Regular (-V) from hv.neg)
  have hid : (∫ r in a..b, zonal c (R*(-V)) t r) = (-ε)*zonal c (F*F) t x := by
    rw [← strip_zonal c hab hs hprod ht,strip]
    simp_rw [eq]
    rw [intervalIntegral.integral_const_mul,mul_div_assoc]
    rfl
  have h0 : 0 ≤ ∫ r in a..b, slice c R t r :=
    intervalIntegral.integral_nonneg hab (fun _ _ => slice_nonneg _ _ _ _)
  rcases (slice_nonneg c F t x).eq_or_lt with hz|hp
  · exact hz.ge.trans h0
  apply le_of_mul_le_mul_left _ hp
  rw [← sq,slice_sq,← intervalIntegral.integral_const_mul]
  have h1 := ((zonal_radial hprod c ht).mono hs).intervalIntegrable_of_Icc (μ := volume) hab
  have h2 := ((slice_cont hr c ht).mono hs).intervalIntegrable_of_Icc (μ := volume) hab
  have hi := intervalIntegral.abs_integral_le_integral_abs
    (f := zonal c (R*(-V)) t) (μ := volume) hab
  rw [hid,abs_mul,abs_neg,he,one_mul,abs_of_nonneg (zonal_sq c F t x)] at hi
  refine hi.trans (intervalIntegral.integral_mono_on hab h1.abs (h2.const_mul _) ?_)
  exact fun r hh => product_abs hr hv c ht (hs hh)

end WallEstimate
open WallEstimate

theorem wall_slice_trace (c : Params) (f : Field) (hf : smooth f)
    (hw : ∀ t ≥ 0, ∀ x ∈ ({0,1} : Set ℝ), ∀ y, f t x y = 0)
    (t : ℝ) (ht : 0 ≤ t) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    let F := WallStrain.slice c (fluct c f) t
    let R := WallStrain.slice c (fluct c (dx f)) t
    F x ≤ (∫ r in (0:ℝ)..x, R r) ∧ F x ≤ (∫ r in x..1, R r) := by
  have h0 := fluct_wall c hw
  constructor
  · refine slice_test hf c ht hx hx.1 (Icc_subset_Icc le_rfl hx.2)
      (ε := 1) abs_one (fun y => ?_)
    simp [h0 t ht 0 (by simp) y]
  · refine slice_test hf c ht hx hx.2 (Icc_subset_Icc hx.1 le_rfl)
      (ε := -1) (by simp) (fun y => ?_)
    simp [h0 t ht 1 (by simp) y]

end Transport.Proofs
end
