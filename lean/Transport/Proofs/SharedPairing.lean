/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SharedCost
public import Transport.Proofs.PotentialSplit
public import Transport.Proofs.DirichletAdjoint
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

lemma normalized_pair (v w : Space c) :
    HasSum (fun z => realPair (coefficient c v z) (coefficient c w z)) (pairing c v w) := by
  refine ((Complex.hasSum_re (Shifted.inner_series v w)).div_const c.Ly).congr_fun fun z => ?_
  rw [transform,transform,RCLike.inner_apply,map_mul,show conj (scale c) = scale c from
    Complex.conj_ofReal _,mul_mul_mul_comm,← sq,scale_sq,Complex.re_ofReal_mul,
    mul_div_cancel_left₀ _ c.period_pos.ne']
  simp [realPair]
  ring

lemma skew_zero (a : ℂ) (k d : ℝ) :
    realPair (Complex.I*k*a) (a/d) = 0 := by
  rw [div_eq_mul_inv,← Complex.ofReal_inv]
  simp [realPair]
  ring

lemma pairing_zero (hu : Test c u) (ht : 0 ≤ t) (z : Index) :
    realPair (coeff c (dy (q c u)) t z) (inversePV c u t z) = 0 := by
  rw [pv_y hu ht,inversePV,skew_zero]

lemma pairing_mode (hu : Test c u) (ht : 0 ≤ t) (z : Index) :
    pairingTerm c u t z = realPair (density c u t z)
      (Complex.I*↑(waveNumber c z.1)*potential c u t z) := by
  have he (v a b : ℂ) (r : ℝ) :
      realPair v (a + r*b) = realPair v a + r*realPair v b := by
    simp [realPair]
    ring
  rw [pairingTerm,shifted,he,pairing_zero hu ht,mul_zero,add_zero,pv_y hu ht,pv_eq hu ht]
  simp [realPair]
  ring

lemma pairing_series (hu : Test c u) (ht : 0 ≤ t) :
    HasSum (pairingTerm c u t) (-flux c u t) :=
  (projected_pair hu ht).congr_fun (pairing_mode hu ht)

lemma inverse_sum (hu : Test c u) (ht : 0 ≤ t) :
    Summable (fun z => ‖inversePV c u t z‖^2) := by
  have := c.visc_pos
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun z => ?_)
    ((pv_sum hu ht).summable.div_const ((c.μ*π^4)^2))
  rw [inversePV,norm_div,Complex.norm_real,Real.norm_eq_abs,div_pow,sq_abs]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (pow_le_pow_left₀ (by positivity) (M_base c z) 2)

lemma shifted_coeff {R Φ : Space c} (hr : coefficient c R = inversePV c u t)
    (hp : Represents c Φ (fluct c u.φ) t) :
    coefficient c (Φ + (↑(c.α/2):ℂ) • R : Space c) = shifted c u t := by
  funext z
  rw [← Shifted.coord_apply,map_add,map_smul,Shifted.coord_apply,Shifted.coord_apply,
    coefficient_congr hp,hr]
  rfl

end Shared
open Shared

theorem shared_pairing (c : Params) (u : Fields) (hu : SpatialTest c u)
    (t : ℝ) (ht : 0 ≤ t) :
    let d := dy (SkewFlux.q c u)
    let r := SharedSpectrum.inversePV c u t
    (∀ z, realPair (SkewFlux.coeff c d t z) (r z) = 0) ∧
    HasSum (SharedSpectrum.pairingTerm c u t) (-flux c u t) ∧
    ∃ V R Φ : SkewFlux.Space c,
      SkewFlux.Represents c V d t ∧ SkewFlux.coefficient c R = r ∧
      SkewFlux.Represents c Φ (fluct c u.φ) t ∧
      SkewFlux.pairing c V R = 0 ∧
      flux c u t = -SkewFlux.pairing c V (Φ + (↑(c.α/2):ℂ) • R) := by
  have hs := Master.test_of_spatial hu
  have hd : Regular (dy (SkewFlux.q c u)) := by
    rw [SkewFlux.q,SpectralFlux.derivative_project]
    exact hs.q.dy.cont
  obtain ⟨V,hv⟩ := SpectralFlux.represent hd c ht
  obtain ⟨Φ,hp⟩ := SpectralFlux.represent (fluct_regular hs.p.cont c) c ht
  obtain ⟨R,hr,_⟩ := skew_synthesis c _ (inverse_sum hs ht)
  have he : SkewFlux.coefficient c V = SkewFlux.coeff c (dy (SkewFlux.q c u)) t :=
    SpectralFlux.coefficient_congr hv
  refine ⟨pairing_zero hs ht,pairing_series hs ht,V,R,Φ,hv,hr,hp,?_,?_⟩
  · have h := normalized_pair V R
    rw [he,hr] at h
    simp only [pairing_zero hs ht] at h
    exact h.unique hasSum_zero
  · have h := normalized_pair V (Φ + (↑(c.α/2):ℂ) • R)
    rw [he,shifted_coeff hr hp] at h
    exact neg_eq_iff_eq_neg.mp ((pairing_series hs ht).unique h)

end Transport.Proofs
end
