/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SharedPairing
public import Transport.Proofs.SharedIntegration
public import Transport.Proofs.ModalAverages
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

lemma pair_cap (a b : ℂ) : ‖realPair a b‖ ≤ ‖a‖^2 + ‖b‖^2 := by
  rw [Real.norm_eq_abs]
  have he : realPair a b = (conj a * b).re := by simp [realPair]
  rw [he]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,RCLike.norm_conj]
  nlinarith only [sq_nonneg (‖a‖-‖b‖),sq_nonneg ‖a‖,sq_nonneg ‖b‖]

lemma pair_reduce (hu : Test c u) (ht : 0 ≤ t) (z : Index) :
    pairingTerm c u t z = realPair (coeff c (dy (u.ζ-u.n)) t z) (potential c u t z) := by
  have he (v a b : ℂ) (r : ℝ) :
      realPair v (a + r*b) = realPair v a + r*realPair v b := by
    simp [realPair]
    ring
  rw [pairingTerm,shifted,he,pairing_zero hu ht,mul_zero,add_zero,q,derivative_project]

lemma physical_norm (hf : Regular f) (hb : Channel.baseZero f t) (ht : 0 ≤ t) (c : Params) :
    HasSum (fun z => ‖coeff c f t z‖^2) (normSq c f t) := by
  simp_rw [coeff_mode hf hb c ht]
  exact regular_norm_sum hf hb c ht

lemma pairing_time (hu : Test c u) (z : Index) :
    ContinuousOn (fun t => pairingTerm c u t z) (Ici 0) := by
  have hd := coeff_time hu.q.dy.cont c z
  have hp := coeff_time (fluct_regular hu.p.cont c) c z
  apply ContinuousOn.congr _ (fun t ht => pair_reduce hu ht z)
  exact ((Complex.continuous_re.comp_continuousOn hd).mul
    (Complex.continuous_re.comp_continuousOn hp)).add
    ((Complex.continuous_im.comp_continuousOn hd).mul
      (Complex.continuous_im.comp_continuousOn hp))

lemma signed_average (hu : Test c u) (hT : 0 < T) :
    HasSum (fun z => avg (fun t => pairingTerm c u t z) T) (-avg (flux c u) T) := by
  let B := fun t z => ‖coeff c (dy (u.ζ-u.n)) t z‖^2 + ‖potential c u t z‖^2
  let H := fun t => normSq c (dy (u.ζ-u.n)) t + normSq c (fluct c u.φ) t
  have hs (t) (ht : 0 ≤ t) : HasSum (B t) (H t) :=
    (physical_norm hu.q.dy.cont (Channel.wall_base hu.wq.dy ht) ht c).add
      (physical_norm (fluct_regular hu.p.cont c) (fluct_base c hu.wp ht) ht c)
  have hi : IntervalIntegrable (fun t => ∑' z, B t z) volume 0 T := by
    have hc : ContinuousOn H (Ici 0) := (norm_cont hu.q.dy c).add (fluct_norm_cont hu.p c)
    apply (time_int hc hT).congr
    rw [uIoc_of_le hT.le]
    exact fun _ ht => (hs _ ht.1.le).tsum_eq.symm
  have he : -avg (flux c u) T = avg (fun t => -flux c u t) T := by
    rw [avg,avg,intervalIntegral.integral_neg,neg_div]
  rw [he]
  refine average_series (A := pairingTerm c u) (B := B) hT (pairing_time hu)
    ?_ (fun _ ht => (hs _ ht).summable) hi (fun _ ht => pairing_series hu ht)
  intro t ht z
  rw [pair_reduce hu ht]
  exact pair_cap _ _

end Shared
open Shared

theorem shared_flux_window (c : Params) (u : Fields) (hu : SpatialTest c u)
    (T : ℝ) (hT : 0 < T) :
    let J := SharedSpectrum.pairingTerm c u
    IntervalIntegrable (fun t => ∑' z, J t z) volume 0 T ∧
    avg (flux c u) T = -avg (fun t => ∑' z, J t z) T ∧
    HasSum (fun z => avg (fun t => J t z) T) (-avg (flux c u) T) := by
  have hs := Master.test_of_spatial hu
  intro J
  have he (t) (ht : 0 ≤ t) : (∑' z, J t z) = -flux c u t := (pairing_series hs ht).tsum_eq
  refine ⟨?_,?_,signed_average hs hT⟩
  · have hc : ContinuousOn (flux c u) (Ici 0) :=
      regular_mean_cont (f := -(u.n * dy u.φ)) (hs.n.mul hs.p.dy).cont.neg c
    apply (time_int hc.neg hT).congr
    rw [uIoc_of_le hT.le]
    exact fun _ ht => (he _ ht.1.le).symm
  · rw [ModalTime.avg_eq he hT,avg,avg,intervalIntegral.integral_neg,neg_div,neg_neg]

end Transport.Proofs
end
