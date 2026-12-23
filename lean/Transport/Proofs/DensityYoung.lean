/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.DensityLayer
public import Transport.Proofs.WallPair
public import Transport.Proofs.ShiftedPoincare
public import Transport.Proofs.WallRate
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



open Layers

theorem density_layer_young (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (δ : ℝ) (hδ : layer δ) (t : ℝ) (ht : 0 ≤ t) :
    let d := Edge.derivative c.G δ
    let b := Lifted.offset c.G (Edge.profile c.G δ)
    let g := Lifted.slope c.G d
    let H := Lifted.gradient c u.n g t
    let I := c.G/(2*δ)*(4*δ^2/π^2) * √(normSq c (dx (dy u.φ)) t) *
      √(normSq c (dx u.n - Lifted.radial g) t)
    let J := c.G*δ/π^2 * √(normSq c u.ζ t) * √H
    |Lifted.drift c u u.n d b t| ≤ I ∧ I ≤ J ∧
    J ≤ c.D/4*H + c.G^2*δ^2/(π^4*c.D)*normSq c u.ζ t := by
  intro d b g H I J
  let X := normSq c (dx (dy u.φ)) t
  let Y := normSq c (dx u.n - Lifted.radial g) t
  let Z := normSq c u.ζ t
  let L := walls c δ (u.n*dy u.φ) t
  let C := 4*δ^2/π^2
  have hp := hδ.1
  have hd := c.diff_pos
  have hg := c.drop_pos
  have hc : 0 < C := by unfold C; positivity
  have hx : 0 ≤ X := normSq_nonneg _ _ _
  have hy : 0 ≤ Y := normSq_nonneg _ _ _
  have hz : 0 ≤ Z := normSq_nonneg _ _ _
  have hY : Y = radialCost c u δ t :=
    add_right_cancel (Edges.gradient_density hu hδ ht)
  have hh : Y ≤ H := le_add_of_nonneg_right (normSq_nonneg _ _ _)
  have hH := hy.trans hh
  have hX : 4*X ≤ Z := mixed_partial hu.potential_smooth hu.periodicφ hu.zeroφ ht
  have hb : |L|/C ≤ √X * √Y := by
    apply optimize_pair hx hy
    intro k
    rw [← mul_div_assoc,div_le_iff₀' hc,hY]
    rcases le_total 0 L with h|h
    · rw [abs_of_nonneg h]
      exact pointwise hu hδ ht k
    · rw [abs_of_nonpos h,show 2*k*(-L) = 2*(-k)*L by ring,← neg_sq k]
      exact pointwise hu hδ ht (-k)
  have hL := (div_le_iff₀' hc).mp hb
  have hs : 2*√X ≤ √Z := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt hx]
    linarith only [hX]
  refine ⟨?_,?_,?_⟩
  · have he : Lifted.drift c u u.n d b t = c.G/(2*δ)*L := by
      unfold d b L
      rw [layer_convection c u _ hu _ hu.density_smooth _ _ hδ t ht,
        Edges.convection_eq hu hu.density_smooth hδ ht,
        Edges.band_walls c hδ (hu.density_smooth.mul hu.potential_smooth.dy) ht]
      ring
    rw [he,abs_mul,abs_of_pos (by positivity : 0 < c.G/(2*δ))]
    exact (mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ c.G/(2*δ))).trans_eq
      (by change _ = c.G/(2*δ)*C*√X*√Y; ring)
  · change c.G/(2*δ)*C*√X*√Y ≤ c.G*δ/π^2*√Z*√H
    rw [show c.G/(2*δ)*C*√X = c.G*δ/π^2*(2*√X) by unfold C; field_simp; ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity))
      (Real.sqrt_le_sqrt hh) (Real.sqrt_nonneg _) (by positivity)
  · let k := c.G*δ/π^2
    have hsq := sq_nonneg (√c.D*√H/2-k*√Z/√c.D)
    rw [sub_sq,div_pow,mul_pow,div_pow,mul_pow,Real.sq_sqrt hd.le,Real.sq_sqrt hH,
      Real.sq_sqrt hz,show 2*(√c.D*√H/2)*(k*√Z/√c.D) = k*√H*√Z by field_simp,
      show k^2*Z/c.D = c.G^2*δ^2/(π^4*c.D)*Z by unfold k; ring] at hsq
    change k*√Z*√H ≤ c.D/4*H + c.G^2*δ^2/(π^4*c.D)*Z
    linarith only [hsq]

end Transport.Proofs
end
