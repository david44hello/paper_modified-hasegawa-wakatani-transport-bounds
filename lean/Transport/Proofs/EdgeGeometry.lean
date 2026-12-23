/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Edge
public import Transport.Proofs.WeakBalances
public import Transport.Proofs.Lift
public import Transport.Proofs.MixedPartial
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

theorem drift_geometry (c : Params) (u : Fields) (wall : Wall) (hu : Solution c u wall)
    (t : ℝ) (ht : 0 ≤ t) :
    (∀ x ∈ Icc (0:ℝ) 1, ∀ y, dx (dy u.φ) t x y = dy (dx u.φ) t x y) ∧
    ∀ x ∈ ({0,1} : Set ℝ), ∀ y, dy u.φ t x y = 0 ∧ dy (dy u.φ) t x y = 0 := by
  exact ⟨fun _ hx => hu.potential_smooth.dxdy ht hx,fun x hx y =>
    ⟨hu.zeroφ.dy t ht x hx y,hu.zeroφ.dy.dy t ht x hx y⟩⟩

theorem total_wall_values (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (t : ℝ) (ht : 0 ≤ t) (y : ℝ) :
    u.totalDensity c t 0 y = c.G ∧ u.totalDensity c t 1 y = 0 ∧
    u.pv c t 0 y = -c.G ∧ u.pv c t 1 y = 0 ∧
    ∀ x ∈ Icc (0:ℝ) 1, fluct c (u.pv c) t x y = fluct c u.ζ t x y - fluct c u.n t x y ∧
      fluct c (u.pv c) t x y = fluct c (u.ζ-u.n) t x y := by
  have h0 : u.ζ t 0 y = 0 := (hu.boundary t ht 0 (by simp) y).2.2
  have h1 : u.ζ t 1 y = 0 := (hu.boundary t ht 1 (by simp) y).2.2
  have hl : u.totalDensity c t 0 y = c.G := by
    simp [Fields.totalDensity,hu.zeroN t ht 0 (by simp) y]
  have hr : u.totalDensity c t 1 y = 0 := by
    simp [Fields.totalDensity,hu.zeroN t ht 1 (by simp) y]
  refine ⟨hl,hr,by simp [Fields.pv,h0,hl],by simp [Fields.pv,h1,hr],?_⟩
  intro x hx
  have hz : smooth u.ζ := hu.potential_smooth.lap
  exact ⟨fluctuating_pv hu ht hx y,(fluctuating_pv hu ht hx y).trans
    (fluct_sub_eq c hz.cont hu.density_smooth.cont ht hx y).symm⟩

theorem conduction_flux (c : Params) (t T : ℝ) :
    flux c ⟨0,0⟩ t = 0 ∧ avg (flux c ⟨0,0⟩) T = 0 := by
  simp [avg,flux,mean,zonal]

lemma fluct_radial_shift (c : Params) {f : Field} (hf : smooth f) (b : ℝ → ℝ)
    {x t : ℝ} (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    fluct c (Lifted.shifted f b) t x y = fluct c f t x y := by
  simp only [fluct,Lifted.shifted,zonal,Pi.sub_apply,Lifted.radial,
    intervalIntegral.integral_sub ((hf.around ht hx).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero,sub_div,mul_div_cancel_left₀ _ c.period_pos.ne']
  ring

theorem shifted_traces (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (τ d σ e : ℝ → ℝ) (h : Lifted.Trace c.G τ d) (hs : Lifted.Trace (-c.G) σ e)
    (t : ℝ) (ht : 0 ≤ t) :
    let θ := Lifted.shifted u.n (Lifted.offset c.G τ)
    let v := Lifted.shifted (u.ζ-u.n) (Lifted.offset (-c.G) σ)
    (∀ x ∈ Icc (0:ℝ) 1, ∀ y,
      θ t x y = u.totalDensity c t x y - τ x ∧ v t x y = u.pv c t x y - σ x ∧
      fluct c θ t x y = fluct c u.n t x y ∧ fluct c v t x y = fluct c (u.pv c) t x y) ∧
    ∀ x ∈ ({0,1} : Set ℝ), ∀ y, θ t x y = 0 ∧ v t x y = 0 := by
  intro θ v
  constructor
  · intro x hx y
    refine ⟨?_,?_,fluct_radial_shift c hu.density_smooth _ ht hx y,?_⟩
    · simp only [θ,Lifted.shifted,Lifted.offset,Lifted.radial,Fields.totalDensity,Pi.sub_apply]
      ring
    · simp only [v,Lifted.shifted,Lifted.offset,Lifted.radial,Fields.pv,Fields.totalDensity,Pi.sub_apply]
      ring
    · exact (fluct_radial_shift c (smooth_disturbance hu) _ ht hx y).trans
        ((total_wall_values c u hu t ht y).2.2.2.2 x hx).2.symm
  · intro x hx y
    have hn := hu.zeroN t ht x hx y
    have hz : u.ζ t x y = 0 := (hu.boundary t ht x hx y).2.2
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl <;>
      simp [θ,v,Lifted.shifted,Lifted.offset,Lifted.radial,h.left,h.right,hs.left,hs.right,hn,hz]

theorem flux_sequence (c : Params) (u : Fields) (wall : Wall) (hu : Solution c u wall) :
    let F := avg (flux c u)
    IsBoundedUnder (· ≤ ·) atTop F ∧ IsBoundedUnder (· ≥ ·) atTop F ∧
    0 ≤ limsup F atTop ∧ ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧ Tendsto t atTop atTop ∧
      Tendsto (F ∘ t) atTop (𝓝 (limsup F atTop)) := by
  obtain ⟨_,hb,hl,hn⟩ := from_lift c _ (channel_lift c u _ hu)
  obtain ⟨s,hs,ht⟩ := exists_seq_tendsto_limsup hl.isCoboundedUnder_le hb
  let t (i : ℕ) := max 1 (s i)
  have he : t =ᶠ[atTop] s := (ht.eventually (eventually_ge_atTop 1)).mono
    (fun _ h => max_eq_right h)
  intro F
  exact ⟨hb,hl,hn,t,fun _ => zero_lt_one.trans_le (le_max_left _ _),ht.congr' he.symm,
    hs.congr' (he.symm.mono fun _ h => congrArg F h)⟩

theorem mixed_gradient (c : Params) (f : Field) (hf : smooth f)
    (hp : ∀ t ≥ 0, ∀ x ∈ Icc (0:ℝ) 1, Function.Periodic (f t x) c.Ly)
    (hw : ∀ t ≥ 0, ∀ x ∈ ({0,1} : Set ℝ), ∀ y, f t x y = 0)
    (t : ℝ) (ht : 0 ≤ t) :
    mean c (dx (dx f)*dy (dy f)) t = normSq c (dx (dy f)) t ∧
    normSq c (lap f) t = normSq c (dx (dx f)) t + 2*normSq c (dx (dy f)) t +
      normSq c (dy (dy f)) t ∧
    4*normSq c (dx (dy f)) t ≤ normSq c (lap f) t := by
  have h1 := mixed_product (c := c) hf hp hw ht
  refine ⟨h1,?_,mixed_partial hf hp hw ht⟩
  let X := dx (dx f)
  let Y := dy (dy f)
  have hx : smooth X := hf.dx.dx
  have hy : smooth Y := hf.dy.dy
  change normSq c (X+Y) t = normSq c X t + _ + normSq c Y t
  rw [normSq,add_mul,mul_add,mul_add,mean_add ((hx.mul hx).add (hx.mul hy))
    ((hy.mul hx).add (hy.mul hy)) c ht,mean_add (hx.mul hx) (hx.mul hy) c ht,
    mean_add (hy.mul hx) (hy.mul hy) c ht,mul_comm Y X,← h1]
  unfold normSq X Y
  ring

end Transport.Proofs
end
