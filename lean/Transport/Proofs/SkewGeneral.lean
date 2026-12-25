/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SkewDissipation
import Mathlib.MeasureTheory.Constructions.Polish.Basic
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
namespace SpectralFlux
open SkewFlux
open scoped ComplexConjugate

variable {c : Params} {u : Fields} {p : ℝ → ℝ} {t x T β γ : ℝ} {f g : Field} {m : ℤ}

lemma total_meas (hu : Master.Test c u) (hT : 0 < T) :
    AEStronglyMeasurable (fun t => ∑' z, dissipation c u t z)
      (volume.restrict (Ioc 0 T)) := by
  refine (AEMeasurable.tsum (f := fun z t => dissipation c u t z) ?_).aestronglyMeasurable
  intro z
  have hc : ContinuousOn (fun t => dissipation c u t z) (Ici 0) :=
    ((coeff_time (w_regular hu) c z).norm.pow 2).const_mul _
  exact (time_int hc hT).1.aemeasurable

end SpectralFlux
open SpectralFlux

theorem skew_dissipation (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (T : ℝ) (hT : 0 < T) :
    let term := fun t z => Weight.H c (SkewFlux.eigenvalue c z) *
      ‖SkewFlux.coeff c (Lifted.w c u) t z‖^2
    let total := fun t => ∑' z, term t z
    (∀ t ≥ 0, Summable (term t) ∧ total t ≤ c.D*gradSq c u.n t +
      c.D*normSq c u.ζ t + c.α*normSq c (Lifted.w c u) t) ∧
    IntervalIntegrable total volume 0 T ∧
    avg total T ≤ c.G*avg (flux c u) T + energy c u 0/T := by
  have hs := Master.test_of_spatial (c := c) (u := u)
    ⟨hu.potential_smooth,hu.density_smooth,hu.periodic,hu.boundary⟩
  let F := fun t => c.D*gradSq c u.n t + c.D*normSq c u.ζ t + c.α*normSq c (Lifted.w c u) t
  have hd := (grad_cont hu.density_smooth c).const_mul c.D
  have hz : ContinuousOn (fun t => c.D*normSq c u.ζ t) (Ici 0) :=
    (norm_cont hu.potential_smooth.lap c).const_mul _
  have hw := (mismatch_cont hu).const_mul c.α
  have hi : IntervalIntegrable F volume 0 T := time_int ((hd.add hz).add hw) hT
  intro term total
  have ht : IntervalIntegrable total volume 0 T := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
    refine hi.1.mono' (total_meas hs hT) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hn : 0 ≤ total t := tsum_nonneg (SpectralFlux.dissipation_nonneg c u t)
    rw [Real.norm_of_nonneg hn]
    exact (dissipation_bound hs ht.1.le).2
  refine ⟨fun _ h => dissipation_bound hs h,ht,?_⟩
  have hb : avg total T ≤ avg F T := div_le_div_of_nonneg_right
    (intervalIntegral.integral_mono_on hT.le ht hi (fun _ h => (dissipation_bound hs h.1).2)) hT.le
  refine hb.trans ?_
  have he' := (perturbation_window c u hu T hT).1
  rw [he] at he'
  unfold F
  rw [avg_add (F := fun t => c.D*gradSq c u.n t + c.D*normSq c u.ζ t) (hd.add hz) hw hT,
    avg_add hd hz hT,avg_mul,avg_mul,avg_mul,he']
  exact add_le_add_right (div_le_div_of_nonneg_right (sub_le_self _ (energy_nonneg c u T)) hT.le) _

theorem skew_price_general (c : Params) (u : Fields) (hu : SpatialTest c u)
    (ha : 0 < c.α) (p : ℝ → ℝ) (hp : Weight.Admissible p) (γ : ℝ) (hg : 0 ≤ γ)
    (hd : ∀ m : ℕ, 1 ≤ m → Weight.Dominates p γ (fun j => Weight.d c j (wave c m)))
    (t : ℝ) (ht : 0 ≤ t) :
    let q := SkewFlux.q c u
    let term := fun z => ‖SkewFlux.symbol c z * SkewFlux.coeff c q t z‖^2 /
      Weight.H c (SkewFlux.eigenvalue c z)
    Summable term ∧ (∑' z, term z) ≤ γ*mean c (radialWeight p (q*q)) t := by
  have hs := Master.test_of_spatial hu
  exact ⟨cost_summable hs ha ht,cost_bound hs ha hp hg hd ht⟩

theorem skew_cauchy_general (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (ha : 0 < c.α) (p : ℝ → ℝ) (hp : Weight.Admissible p)
    (γ : ℝ) (hg : 0 ≤ γ)
    (hd : ∀ m : ℕ, 1 ≤ m → Weight.Dominates p γ (fun j => Weight.d c j (wave c m)))
    (T : ℝ) (hT : 0 < T) :
    let q := SkewFlux.q c u
    avg (flux c u) T ^ 2 ≤ γ*avg (mean c (radialWeight p (q*q))) T *
      (c.G*avg (flux c u) T + energy c u 0/T) := by
  exact cost_window hu he ha hp hg hd hT

end Transport.Proofs
end
