/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SkewOperator
public import Transport.Proofs.SkewCoordinates
public import Transport.Proofs.Elliptic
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

open Master

lemma cell_closed (c : Params) : measure c = volume.restrict (Layers.rect c 0 1) := by
  rw [cell_measure,radialMeasure,circleMeasure,restrict_Ioc_eq_restrict_Icc,
    restrict_Ioc_eq_restrict_Icc,Measure.prod_restrict,Layers.rect,Measure.volume_eq_prod]

lemma represent (hf : Regular f) (c : Params) (ht : 0 ≤ t) :
    ∃ v : Space c, Represents c v f t := by
  have hc : ContinuousOn (sectionAt f t) (cell c) :=
    hf.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hp => ⟨ht,hp.1,mem_univ _⟩)
  have hm : MemLp (sectionValue f t) 2 (measure c) :=
    cell_mem (Complex.continuous_ofReal.comp_continuousOn hc)
  exact ⟨hm.toLp _,hm.coeFn_toLp⟩

lemma physical_pair {v w : Space c} (hf : Regular f) (hg : Regular g) (ht : 0 ≤ t)
    (hv : Represents c v f t) (hw : Represents c w g t) :
    pairing c v w = mean c (f*g) t := by
  have hr : (∫ p, inner ℂ (v p) (w p) ∂measure c).re =
      ∫ p, (inner ℂ (v p) (w p)).re ∂measure c :=
    (integral_re (L2.integrable_inner (𝕜 := ℂ) v w)).symm
  rw [pairing,L2.inner_def,hr,
    regular_mean_eq (hf.prod hg) c ht,← cell_closed]
  congr 1
  apply integral_congr_ae
  unfold Represents at hv hw
  filter_upwards [hv,hw] with p hp hq
  simp only [hp,hq,RCLike.inner_apply',sectionValue,sectionAt,Pi.mul_apply,
    Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

lemma projected_velocity (hu : Test c u) (hf : Regular f) (ht : 0 ≤ t) :
    mean c (fluct c f * dy u.φ) t = mean c (f * dy u.φ) t := by
  have he (g : Field) : mean c (g * fluct c (dy u.φ)) t = mean c (g * dy u.φ) t := by
    apply mean_congr
    intro x hx y
    simp only [Pi.mul_apply,proj_dy hu.p hu.pp ht (Ioo_subset_Icc_self hx)]
  rw [← he f,projected_mean c hf hu.p.dy.cont ht,he]

lemma no_velocity (hu : Test c u) (ht : 0 ≤ t) :
    mean c (fluct c u.φ * dy u.φ) t = 0 := by
  rw [projected_velocity hu hu.p.cont ht]
  have h := parts_y hu.p hu.p hu.pp hu.pp ht
  rw [mul_comm (dy u.φ)] at h
  linarith only [h]

lemma physical_flux (hu : Test c u) (ht : 0 ≤ t) :
    flux c u t = -mean c (Lifted.w c u * dy u.φ) t := by
  rw [Lifted.w,sub_mul,regular_sub ((fluct_regular hu.n.cont c).prod hu.p.dy.cont)
    ((fluct_regular hu.p.cont c).prod hu.p.dy.cont) c ht,no_velocity hu ht,sub_zero,
    projected_velocity hu hu.n.cont ht,flux,mean_neg]

lemma swap_skew {K : Operator c} (hK : IsMultiplier c K) (v w : Space c) :
    pairing c v (K w) = -pairing c w (K v) := by
  have hr : (inner ℂ (K v) w).re = (inner ℂ w (K v)).re :=
    inner_re_symm (𝕜 := ℂ) (K v) w
  rw [pairing,pairing,(skew_adjoint c K hK).2.2,Complex.neg_re,hr,neg_div]

lemma self_skew {K : Operator c} (hK : IsMultiplier c K) (v : Space c) :
    pairing c v (K v) = 0 := by
  linarith only [swap_skew hK v v]

lemma velocity_vector (hu : SpatialTest c u) {K : Operator c} (hK : IsMultiplier c K)
    (ht : 0 ≤ t) {W Q Y : Space c} (hw : Represents c W (Lifted.w c u) t)
    (hq : Represents c Q (q c u) t) (hy : Represents c Y (dy (fluct c u.φ)) t) :
    Y = -K Q-K W := by
  apply (cellBasis c).repr.injective
  rw [map_sub,map_neg]
  apply lp.ext
  funext z
  change (cellBasis c).repr Y z = -(cellBasis c).repr (K Q) z - (cellBasis c).repr (K W) z
  rw [transform,transform,transform,hK Q z,hK W z,coefficient_congr hy,
    coefficient_congr hq,coefficient_congr hw]
  have he := (skew_coordinates c u hu t ht z).2
  unfold coeff at he
  rw [he]
  ring

lemma collapse {K : Operator c} (hK : IsMultiplier c K) (W Q : Space c) :
    -pairing c W (-K Q-K W) = pairing c W (K Q) := by
  have h : pairing c W (-K Q-K W) = -pairing c W (K Q) - pairing c W (K W) := by
    simp only [pairing,inner_sub_right,inner_neg_right,Complex.sub_re,Complex.neg_re]
    ring
  rw [h,self_skew hK,sub_zero,neg_neg]

end SpectralFlux
open SpectralFlux

theorem skew_flux (c : Params) (u : Fields) (hu : SpatialTest c u)
    (K : SkewFlux.Operator c) (hK : SkewFlux.IsMultiplier c K) (t : ℝ) (ht : 0 ≤ t) :
    ∃ W Q Y Φ : SkewFlux.Space c,
      SkewFlux.Represents c W (Lifted.w c u) t ∧ SkewFlux.Represents c Q (SkewFlux.q c u) t ∧
      SkewFlux.Represents c Y (dy (fluct c u.φ)) t ∧ SkewFlux.Represents c Φ (fluct c u.φ) t ∧
      Y = -K Q-K W ∧ SkewFlux.pairing c Φ Y = 0 ∧ SkewFlux.pairing c W (K W) = 0 ∧
      flux c u t = -mean c (Lifted.w c u * dy (fluct c u.φ)) t ∧
      flux c u t = -SkewFlux.pairing c W Y ∧ flux c u t = SkewFlux.pairing c W (K Q) ∧
      flux c u t = -SkewFlux.pairing c Q (K W) := by
  have hs := Master.test_of_spatial hu
  obtain ⟨W,hw⟩ := represent (w_regular hs) c ht
  obtain ⟨Q,hq⟩ := represent (fluct_regular hs.q.cont c) c ht
  obtain ⟨Y,hy⟩ := represent hs.p.dy.cont c ht
  obtain ⟨Φ,hφ⟩ := represent (fluct_regular hs.p.cont c) c ht
  have hyp := hy
  rw [← derivative_project c u.φ] at hyp
  have he := velocity_vector hu hK ht hw hq hyp
  have hflux := physical_flux hs ht
  have hpair : flux c u t = -SkewFlux.pairing c W Y := by
    rw [physical_pair (w_regular hs) hs.p.dy.cont ht hw hy,hflux]
  have hk : flux c u t = SkewFlux.pairing c W (K Q) := by rw [hpair,he,collapse hK]
  refine ⟨W,Q,Y,Φ,hw,hq,hyp,hφ,he,?_,self_skew hK W,?_,hpair,hk,hk.trans (swap_skew hK W Q)⟩
  · rw [physical_pair (fluct_regular hs.p.cont c) hs.p.dy.cont ht hφ hy,no_velocity hs ht]
  · rw [derivative_project,hflux]

end Transport.Proofs
end
