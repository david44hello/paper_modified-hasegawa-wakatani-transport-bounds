/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Edge
public import Transport.Proofs.EdgeAbsorb
public import Transport.Proofs.ProjectedWall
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

open Lifted WeakLift
namespace Edges
variable {A t δ : ℝ} {τ d : ℝ → ℝ} {f : Field}

lemma scaled_square (c : Params) (hf : smooth f) (h : Trace A τ d) (ht : 0 ≤ t) (k : ℝ) :
    0 ≤ normSq c f t - 2*k*mean c (radialWeight (Lifted.slope A d) f) t +
      k^2*(cost d - A^2) := by
  let g := Lifted.slope A d
  let p (x : ℝ) := k*g x
  have hi : IntegrableOn p (Icc 0 1) := (int_slope h).const_mul k
  have hs : IntegrableOn (fun x => p x^2) (Icc 0 1) := by
    simp only [p,mul_pow]
    exact (slope_square h).1.const_mul _
  have he : cost p = k^2 * cost g := by
    simp only [cost,p,mul_pow,intervalIntegral.integral_const_mul]
  have hw : radialWeight p f = k • radialWeight g f := by
    funext s x y
    simp only [p,radialWeight,Pi.smul_apply,smul_eq_mul,mul_assoc]
  have hh := normSq_nonneg c (f-radial p) t
  rw [shifted_norm c hf hi hs ht,he,hw,mean_smul] at hh
  unfold g at hh
  rw [(slope_square h).2] at hh
  linarith only [hh]

end Edges

theorem lifted_gradient_terms (c : Params) (f : Field) (hf : smooth f)
    (hw : ∀ t ≥ 0, ∀ x ∈ ({0,1} : Set ℝ), ∀ y, f t x y = 0)
    (A : ℝ) (τ d : ℝ → ℝ) (h : Lifted.Trace A τ d) (t : ℝ) (ht : 0 ≤ t) :
    let g := Lifted.slope A d
    gradSq c f t = Lifted.gradient c f g t + (Lifted.cost d-A^2) +
      2*Lifted.cross c f d g t ∧
    |Lifted.cross c f d g t| ≤ Lifted.gradient c f g t/4 + Lifted.cost d := by
  dsimp only
  rw [cross_eq c h hf hw ht,gradient_eq c hf h ht]
  simp only [gradSq,Pi.add_apply]
  refine ⟨by ring,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [Edges.scaled_square c hf.dx h ht (-1),normSq_nonneg c (dy f) t,sq_nonneg A]
  · linarith only [Edges.scaled_square c hf.dx h ht 3,normSq_nonneg c (dy f) t,sq_nonneg A]

theorem wall_width (c : Params) :
    let δ := min (1/2) (π^2*√(c.D*c.μ)/(√2*c.G))
    layer δ ∧ c.G^2*δ^2/(π^4*c.D) ≤ c.μ/2 := by
  intro δ
  have hd := c.diff_pos
  have hm := c.visc_pos
  have hg := c.drop_pos
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨⟨hδ,min_le_left _ _⟩,?_⟩
  have hb : δ*(√2*c.G) ≤ π^2*√(c.D*c.μ) :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have h := pow_le_pow_left₀ (by positivity) hb 2
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by positivity)] at h
  field_simp
  linarith only [h]

theorem layer_energy_rate (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 < t) :
    let δ := min (1/2) (π^2*√(c.D*c.μ)/(√2*c.G))
    let g := Lifted.slope c.G (Edge.derivative c.G δ)
    let θ := Lifted.shifted u.n (Lifted.offset c.G (Edge.profile c.G δ))
    deriv (fun s => (normSq c θ s + gradSq c u.φ s)/2) t +
      c.D/2*Lifted.gradient c u.n g t + c.μ/2*normSq c u.ζ t +
      c.α*normSq c (Lifted.w c u) t ≤ c.D*c.G^2/(2*δ) := by
  intro δ g θ
  let d := Edge.derivative c.G δ
  let b := offset c.G (Edge.profile c.G δ)
  let H := gradient c u.n g t
  let Z := normSq c u.ζ t
  have hd := c.diff_pos
  have hw : layer δ := (wall_width c).1
  have hh : Trace c.G (Edge.profile c.G δ) d := Edges.trace c.G hw
  have ht' := (density_single_lift c u hu _ _ hh t ht).deriv
  have hH : 0 ≤ H := add_nonneg (normSq_nonneg _ _ _) (normSq_nonneg _ _ _)
  have hZ : 0 ≤ Z := normSq_nonneg _ _ _
  let k := c.G*δ/π^2
  have hsq := sq_nonneg (√c.D*√H/2-k*√Z/√c.D)
  rw [sub_sq,div_pow,mul_pow,div_pow,mul_pow,Real.sq_sqrt hd.le,Real.sq_sqrt hH,
    Real.sq_sqrt hZ] at hsq
  rw [show 2*(√c.D*√H/2)*(k*√Z/√c.D) = k*√H*√Z by field_simp] at hsq
  have hm : k^2/c.D ≤ c.μ/2 := by
    unfold k
    convert! (wall_width c).2 using 1
    ring
  have hx : 2*|drift c u u.n d b t| ≤ 2*k*√H*√Z := by
    rw [show 2*k = 2*c.G*δ/π^2 by unfold k; ring]
    exact (density_wall_absorb c u _ hu δ hw t ht.le).1
  have hy := mul_le_mul_of_nonneg_left
    (neg_le_abs (cross c u.n d g t) |>.trans
      (lifted_gradient_terms c u.n hu.density_smooth hu.zeroN _ _ _ hh t ht.le).2) hd.le
  have hc : cost d = c.G^2/(2*δ) := Edges.square c.G hw
  change deriv (fun s => (normSq c (shifted u.n b) s+gradSq c u.φ s)/2) t +
    c.D/2*H + c.μ/2*Z + c.α*normSq c (w c u) t ≤ _
  change deriv (fun s => (normSq c (shifted u.n b) s+gradSq c u.φ s)/2) t =
    -c.D*H - c.μ*Z - c.α*normSq c (w c u) t - drift c u u.n d b t -
      c.D*cross c u.n d g t at ht'
  change c.D*(-cross c u.n d g t) ≤ c.D*(H/4+cost d) at hy
  rw [hc] at hy
  rw [ht',mul_div_assoc c.D (c.G^2)]
  rw [show k^2*Z/c.D = k^2/c.D*Z by ring] at hsq
  linarith only [hsq,hx,hy,neg_le_abs (drift c u u.n d b t),mul_le_mul_of_nonneg_right hm hZ]

theorem projected_velocity (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 ≤ t) :
    4*normSq c (dx (dy u.φ)) t ≤ normSq c (fluct c u.ζ) t := by
  exact Layers.projected_mixed hu ht

end Transport.Proofs
end
