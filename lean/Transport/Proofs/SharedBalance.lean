/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SharedMoments
public import Transport.Proofs.SharedSigned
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

def exchange (c : Params) (u : Fields) := mean c (fluct c u.φ * Lifted.w c u)
def reduced (c : Params) (u : Fields) (t : ℝ) :=
  c.μ*normSq c (fluct c u.ζ) t - c.α*exchange c u t

lemma exchange_cont (hu : Test c u) : ContinuousOn (exchange c u) (Ici 0) :=
  regular_mean_cont ((fluct_regular hu.p.cont c).prod (w_regular hu)) c

lemma reduced_cont (hu : Test c u) : ContinuousOn (reduced c u) (Ici 0) :=
  ((fluct_norm_cont hu.z c).const_mul _).sub ((exchange_cont hu).const_mul _)

lemma reduced_window (hu : Solution c u .stressFree) (hT : 0 < T) :
    avg (reduced c u) T ≤ Variant.K c u 0/T := by
  have hs := test_of_spatial (spatial hu)
  have hZ := (norm_cont hs.z c).const_mul (-c.μ)
  have hW := (exchange_cont hs).const_mul c.α
  have hK : ContinuousOn (Variant.K c u) (Ici 0) := (grad_cont hs.p c).div_const 2
  let J := fun t => -c.μ*normSq c u.ζ t + c.α*exchange c u t
  have hj : ContinuousOn J (Ici 0) := hZ.add hW
  have he := integrate_rate hK hj (fun _ ht => (kinetic_density_tests c u hu _ ht).1) hT
  have hle : avg (reduced c u) T ≤ avg (fun t => (-1:ℝ)*J t) T := by
    refine avg_mono (reduced_cont hs) (hj.const_mul _) (fun t ht => ?_) hT
    unfold reduced J
    linarith only [mul_le_mul_of_nonneg_left (projected_le c hs.z.cont ht.le) c.visc_pos.le]
  rw [avg_mul,he,sub_div] at hle
  have hn : 0 ≤ Variant.K c u T := div_nonneg (gradSq_nonneg _ _ _) (by norm_num)
  linarith only [hle,div_nonneg hn hT.le]

lemma complete_scalar (d a : ℝ) (hd : 0 < d) (φ r : ℂ) :
    d*‖φ + ↑(a/2)*(r/↑d)‖^2 =
      d*‖φ‖^2 + a*realPair φ r + a^2/4*(‖r‖^2/d) := by
  rw [div_eq_mul_inv r,← Complex.ofReal_inv]
  simp only [realPair,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    zero_mul,sub_zero,zero_add,add_zero]
  field_simp
  ring

lemma completion (hu : Test c u) (ht : 0 ≤ t) (z : Index) :
    square c u t z =
      c.μ*‖coeff c (fluct c u.ζ) t z‖^2 - c.α*realPair (potential c u t z) (mismatch c u t z) +
        c.α^2/4 * first c u t z := by
  have he : coeff c (fluct c u.ζ) t z = pv c u t z + density c u t z := by
    rw [pv,q_mode hu ht,density,
      coeff_mode (fluct_regular hu.n.cont c) (fluct_base c hu.wn ht) c ht,
      coeff_mode (fluct_regular hu.z.cont c) (fluct_base c hu.wz ht) c ht,
      fluct_mode hu.n hu.pn ht,fluct_mode hu.z hu.pp.lap ht]
    split <;> simp
  rw [square,shifted,inversePV,complete_scalar _ _ (M_pos c z),first,he]
  apply congrArg (fun x => x + c.α^2/4 * (‖pv c u t z‖^2/M c z))
  rw [pv_eq hu ht,mismatch_eq hu ht,sub_add_cancel,M_formula,norm_mul,norm_neg,
    Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  simp [realPair,Complex.sq_norm,Complex.normSq_apply]
  ring

lemma square_series (hu : Test c u) (ht : 0 ≤ t) :
    HasSum (square c u t) (reduced c u t + c.α^2/4 * ∑' z, first c u t z) := by
  have hw : Channel.baseZero (Lifted.w c u) t := fun y => by
    simp [Lifted.w,fluct_base c hu.wn ht y,fluct_base c hu.wp ht y]
  have hp := fluct_base c hu.wp ht
  have hz := physical_norm (fluct_regular hu.z.cont c) (fluct_base c hu.wz ht) ht c
  have he : HasSum (fun z => realPair (potential c u t z) (mismatch c u t z)) (exchange c u t) := by
    simp only [potential,mismatch,coeff_mode (fluct_regular hu.p.cont c) hp c ht,
      coeff_mode (w_regular hu) hw c ht]
    exact regular_pair (fluct_regular hu.p.cont c) (w_regular hu) hp hw c ht
  have hs := ((hz.mul_left c.μ).sub (he.mul_left c.α)).add
    (((first_sum hu zero_lt_one).1 t ht).hasSum.mul_left (c.α^2/4))
  exact hs.congr_fun (completion hu ht)

lemma square_time (hu : Test c u) (z : Index) :
    ContinuousOn (fun t => square c u t z) (Ici 0) := by
  have hp := coeff_time (fluct_regular hu.p.cont c) c z
  have hq := (pv_time hu z).div_const (↑(M c z):ℂ)
  exact ((hp.add (hq.const_mul (↑(c.α/2):ℂ))).norm.pow 2).const_mul _

lemma square_average (hu : Test c u) (hT : 0 < T) :
    let S := fun t => ∑' z, square c u t z
    IntervalIntegrable S volume 0 T ∧
    avg S T = avg (reduced c u) T + c.α^2/4 * X c u T := by
  intro S
  let F := fun t => ∑' z, first c u t z
  obtain ⟨_,hi,hs⟩ := first_sum hu hT
  have hr := time_int (reduced_cont hu) hT
  have he (t) (ht : 0 ≤ t) : S t = reduced c u t + c.α^2/4 * F t :=
    (square_series hu ht).tsum_eq
  have hi' : IntervalIntegrable (fun t => c.α^2/4 * F t) volume 0 T :=
    hi.const_mul _
  constructor
  · apply (hr.add hi').congr
    rw [uIoc_of_le hT.le]
    exact fun _ ht => (he _ ht.1.le).symm
  · have hX : X c u T = avg F T := hs.tsum_eq
    rw [ModalTime.avg_eq he hT,hX,← avg_mul]
    unfold avg
    rw [intervalIntegral.integral_add hr hi',add_div]

end Shared
open Shared

theorem shared_square (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (T : ℝ) (hT : 0 < T) :
    let S := SharedSpectrum.square c u
    let total := fun t => ∑' z, S t z
    (∀ t ≥ 0, Summable (S t)) ∧ IntervalIntegrable total volume 0 T ∧
    HasSum (fun z => avg (fun t => S t z) T) (avg total T) ∧
    avg total T ≤ c.α^2/4*SharedSpectrum.X c u T + Variant.K c u 0/T := by
  have hs := Master.test_of_spatial (spatial hu)
  have hsum (t) (ht : 0 ≤ t) := (square_series hs ht).summable
  obtain ⟨hi,he⟩ := square_average hs hT
  refine ⟨hsum,hi,positive_average (A := SharedSpectrum.square c u) hT (square_time hs)
    (fun _ _ z => mul_nonneg (M_pos c z).le (sq_nonneg _)) hsum hi,?_⟩
  rw [he,add_comm]
  exact add_le_add_right (reduced_window hu hT) _

end Transport.Proofs
end
