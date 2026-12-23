/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SkewDissipation
public import Transport.Defs.SharedSpectrum
public import Transport.Proofs.VariantKinetic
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

open SpectralFlux

lemma spatial (hu : Solution c u .stressFree) : SpatialTest c u :=
  ⟨hu.potential_smooth,hu.density_smooth,hu.periodic,hu.boundary⟩

lemma M_formula (c : Params) (z : Index) :
    M c z = c.μ*eigenvalue c z^2 + c.α*(1+eigenvalue c z) := rfl

lemma s_ge (c : Params) (z : Index) : π^2 + kSq c z ≤ eigenvalue c z := by
  unfold kSq eigenvalue spectrum
  refine add_le_add_left ?_ _
  exact pow_le_pow_left₀ pi_pos.le (le_mul_of_one_le_left pi_pos.le
    (by exact_mod_cast Nat.succ_pos z.2)) 2

lemma M_base (c : Params) (z : Index) : c.μ*π^4 ≤ M c z := by
  have h := (le_add_of_nonneg_right (sq_nonneg _)).trans (s_ge c z)
  have hα := c.coupling_nonneg
  rw [M_formula,show π^4 = (π^2)^2 by ring]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h 2) c.visc_pos.le).trans
    (le_add_of_nonneg_right (by have := eigen_pos c z; positivity))

lemma M_pos (c : Params) (z : Index) : 0 < M c z :=
  lt_of_lt_of_le (by have := c.visc_pos; positivity) (M_base c z)

lemma M_wave (c : Params) (z : Index) : c.μ*π^2*kSq c z ≤ M c z := by
  have hk : 0 ≤ kSq c z := sq_nonneg _
  have hα := c.coupling_nonneg
  have hs := eigen_pos c z
  rw [M_formula,mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ c.visc_pos.le)
    (le_add_of_nonneg_right (by positivity))
  rw [sq (eigenvalue c z)]
  exact mul_le_mul ((le_add_of_nonneg_right hk).trans (s_ge c z))
    ((le_add_of_nonneg_left (sq_nonneg π)).trans (s_ge c z)) hk hs.le

lemma pv_sum (hu : Test c u) (ht : 0 ≤ t) :
    HasSum (fun z => ‖pv c u t z‖^2) (normSq c (q c u) t) := by
  have hq := fluct_regular hu.q.cont c
  have hw := fluct_base c hu.wq ht
  simp only [pv,q,coeff_mode hq hw c ht]
  exact regular_norm_sum hq hw c ht

lemma pv_time (hu : Test c u) (z : Index) :
    ContinuousOn (fun t => pv c u t z) (Ici 0) :=
  coeff_time (fluct_regular hu.q.cont c) c z

lemma pv_y (hu : Test c u) (ht : 0 ≤ t) (z : Index) :
    coeff c (dy (q c u)) t z = Complex.I*↑(waveNumber c z.1)*pv c u t z := by
  rw [q,derivative_project,coeff_mode hu.q.dy.cont (Channel.wall_base hu.wq.dy ht) c ht,
    Channel.mode_dy hu.q hu.pq ht,pv,q,coeff_mode (fluct_regular hu.q.cont c)
      (fluct_base c hu.wq ht) c ht,fluct_mode hu.q hu.pq ht]
  by_cases hm : z.1 = 0
  · simp [hm,Channel.signedWave,waveNumber]
  rw [ite_eq_right hm,mul_comm _ Complex.I]
  rfl

lemma pv_identity (hu : Solution c u .stressFree) (hT : 0 < T) :
    avg (normSq c (q c u)) T = Variant.Q c u T := by
  have hz : smooth u.ζ := hu.potential_smooth.lap
  apply WeakLift.avg_eq_on hT
  intro t ht
  apply mean_congr
  intro x hx y
  have hh := Ioo_subset_Icc_self hx
  simp only [q,Pi.mul_apply,fluctuating_pv hu ht hh,
    fluct_sub_eq c hz.cont hu.density_smooth.cont ht hh]

end Shared
end Transport.Proofs
end
