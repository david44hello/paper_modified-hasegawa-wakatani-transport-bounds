/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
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

def first (c : Params) (u : Fields) (t : ℝ) (z : Index) :=
  ‖pv c u t z‖^2 / M c z

def second (c : Params) (u : Fields) (t : ℝ) (z : Index) :=
  ‖coeff c (dy (q c u)) t z‖^2 / M c z

lemma diagonal_average (hu : Test c u) (hT : 0 < T)
    {d W : Index → ℝ} {C : ℝ} {A : ℝ → Index → ℝ}
    (hd : ∀ z, 0 ≤ d z) (hb : ∀ z, d z ≤ C)
    (ha : ∀ t ≥ 0, ∀ z, A t z = d z * ‖pv c u t z‖^2)
    (hw : ∀ z, W z = d z * avg (fun t => ‖pv c u t z‖^2) T) :
    (∀ t ≥ 0, Summable (A t)) ∧ IntervalIntegrable (fun t => ∑' z, A t z) volume 0 T ∧
    HasSum W (avg (fun t => ∑' z, A t z) T) := by
  obtain ⟨hs,hi,he⟩ := weighted_average hu hT hd hb
  have h (t) (ht : 0 ≤ t) : (∑' z, A t z) = ∑' z, d z * ‖pv c u t z‖^2 :=
    tsum_congr (ha t ht)
  refine ⟨fun t ht => (hs t ht).congr fun z => (ha t ht z).symm,
    hi.congr ?_,?_⟩
  · rw [uIoc_of_le hT.le]
    exact fun _ ht => (h _ ht.1.le).symm
  · rw [ModalTime.avg_eq h hT]
    exact he.congr_fun hw

lemma first_sum (hu : Test c u) (hT : 0 < T) :
    (∀ t ≥ 0, Summable (first c u t)) ∧
    IntervalIntegrable (fun t => ∑' z, first c u t z) volume 0 T ∧
    HasSum (Z c u T) (avg (fun t => ∑' z, first c u t z) T) := by
  have := c.visc_pos
  refine diagonal_average hu hT (d := fun z => 1/M c z) (C := 1/(c.μ*π^4))
    (fun z => by have := M_pos c z; positivity)
    (fun z => one_div_le_one_div_of_le (by positivity) (M_base c z)) ?_ ?_
  · intro t _ z
    rw [first,one_div,inv_mul_eq_div]
  · intro z
    rw [Z,one_div,inv_mul_eq_div]

lemma second_eq (hu : Test c u) (ht : 0 ≤ t) (z : Index) :
    second c u t z = kSq c z/M c z * ‖pv c u t z‖^2 := by
  rw [second,pv_y hu ht,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs,kSq,mul_div_right_comm]

lemma second_sum (hu : Test c u) (hT : 0 < T) :
    (∀ t ≥ 0, Summable (second c u t)) ∧
    IntervalIntegrable (fun t => ∑' z, second c u t z) volume 0 T ∧
    HasSum (fun z => kSq c z * Z c u T z) (avg (fun t => ∑' z, second c u t z) T) := by
  have := c.visc_pos
  refine diagonal_average hu hT (d := fun z => kSq c z/M c z) (C := 1/(c.μ*π^2))
    (fun z => div_nonneg (sq_nonneg _) (M_pos c z).le) ?_
    (fun _ ht => second_eq hu ht) ?_
  · intro z
    rw [div_le_div_iff₀ (M_pos c z) (by positivity),one_mul,mul_comm]
    exact M_wave c z
  · intro z
    rw [Z,← mul_div_assoc,← mul_div_right_comm]

lemma Z_nonneg (c : Params) (u : Fields) (hT : 0 < T) (z : Index) : 0 ≤ Z c u T z :=
  div_nonneg (avg_nonneg (fun _ => sq_nonneg _) hT) (M_pos c z).le

lemma measured_Q (hu : Solution c u .stressFree) (hT : 0 < T) :
    HasSum (fun z => M c z * Z c u T z) (Variant.Q c u T) := by
  have hs := test_of_spatial (spatial hu)
  have he (t) (ht : 0 ≤ t) : (∑' z, ‖pv c u t z‖^2) = normSq c (q c u) t :=
    (pv_sum hs ht).tsum_eq
  have hi : IntervalIntegrable (fun t => ∑' z, ‖pv c u t z‖^2) volume 0 T := by
    apply (time_int (regular_norm_cont (fluct_regular hs.q.cont c) c) hT).congr
    rw [uIoc_of_le hT.le]
    exact fun _ ht => (he _ ht.1.le).symm
  have h := positive_average (A := fun t z => ‖pv c u t z‖^2) hT
    (fun z => (pv_time hs z).norm.pow 2) (fun _ _ _ => sq_nonneg _)
    (fun _ ht => (pv_sum hs ht).summable) hi
  rw [ModalTime.avg_eq he hT,pv_identity hu hT] at h
  exact h.congr_fun fun z => mul_div_cancel₀ _ (M_pos c z).ne'

end Shared
open Shared SharedSpectrum

theorem shared_moments (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (T : ℝ) (hT : 0 < T) :
    let Z := SharedSpectrum.Z c u T
    let X := SharedSpectrum.X c u T
    let Y := SharedSpectrum.Y c u T
    (∀ z, 0 ≤ Z z) ∧ HasSum Z X ∧ HasSum (fun z => SharedSpectrum.kSq c z * Z z) Y ∧
    HasSum (fun z => SharedSpectrum.M c z * Z z) (Variant.Q c u T) ∧
    0 ≤ X ∧ 0 ≤ Y ∧ Y ≤ Variant.Q c u T/(c.μ*π^2) := by
  have hs := Master.test_of_spatial (spatial hu)
  have h1 := (first_sum hs hT).2.2.summable.hasSum
  have h2 := (second_sum hs hT).2.2.summable.hasSum
  have hQ := measured_Q hu hT
  have hn := Z_nonneg c u hT
  refine ⟨hn,h1,h2,hQ,tsum_nonneg hn,
    tsum_nonneg (fun z => mul_nonneg (sq_nonneg _) (hn z)),?_⟩
  rw [le_div_iff₀' (by have := c.visc_pos; positivity)]
  refine hasSum_le (fun z => ?_) (h2.mul_left (c.μ*π^2)) hQ
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (M_wave c z) (hn z)

theorem shared_norms (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (T : ℝ) (hT : 0 < T) :
    let F := fun t z => ‖SharedSpectrum.pv c u t z‖^2 / SharedSpectrum.M c z
    let G := fun t z => ‖SkewFlux.coeff c (dy (SkewFlux.q c u)) t z‖^2 / SharedSpectrum.M c z
    (∀ t ≥ 0, Summable (F t) ∧ Summable (G t)) ∧
    IntervalIntegrable (fun t => ∑' z, F t z) volume 0 T ∧
    IntervalIntegrable (fun t => ∑' z, G t z) volume 0 T ∧
    avg (fun t => ∑' z, F t z) T = SharedSpectrum.X c u T ∧
    avg (fun t => ∑' z, G t z) T = SharedSpectrum.Y c u T := by
  have hs := Master.test_of_spatial (spatial hu)
  obtain ⟨h1,i1,s1⟩ := first_sum hs hT
  obtain ⟨h2,i2,s2⟩ := second_sum hs hT
  exact ⟨fun t ht => ⟨h1 t ht,h2 t ht⟩,i1,i2,s1.tsum_eq.symm,s2.tsum_eq.symm⟩

end Transport.Proofs
end
