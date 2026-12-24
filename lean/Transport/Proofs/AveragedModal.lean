/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ModalTimeForm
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
namespace ModalTime
open Channel Master FourierForm
open scoped ComplexConjugate

variable {c : Params} {u : Fields} {p : ℝ → ℝ} {t x T β γ : ℝ} {f g : Field} {m : ℤ}

lemma combined_sum (hu : Test c u) (P : Profile) (ht : 0 ≤ t) (m : ℤ) :
    HasSum (fun i => combined c P u t (m,i)) (fiber c P u t m) := by
  have hd := ((diagonal_exact hu ht P).summable.prod_factor m).hasSum
  have hv := ((variance_sum hu ht P).summable.prod_factor m).hasSum
  have hw := ((mixed_sum hu ht P).summable.prod_factor m).hasSum
  exact (hd.add (hv.mul_left P.γ)).add (hw.mul_left 2)

lemma continuous_fibers (hu : Test c u) (P : Profile) :
    (∀ m, ContinuousOn (fun t => fiber c P u t m) (Ici 0)) ∧
    ∀ T > 0, HasSum (fun m => avg (fun t => fiber c P u t m) T) (avg (P.form c u) T) := by
  obtain ⟨_,M,hc,hr,ha⟩ := form_series hu P
  have he (m : ℤ) (t : ℝ) (ht : 0 ≤ t) : fiber c P u t m = M m t :=
    (combined_sum hu P ht m).unique (hr t ht m)
  exact ⟨fun m => (hc m).congr (he m),fun T hT =>
    (ha T hT).congr_fun fun m => avg_eq (he m) hT⟩

lemma positive_average (hu : Test c u) {P : Profile} (h : P.Valid) (hT : 0 < T) :
    HasSum (fun m : ℕ => 2*avg (fun t => fiber c P u t ((m:ℤ)+1)) T)
      (avg (P.form c u) T) := by
  have hs := pair_series ((continuous_fibers hu P).2 T hT)
  have hz : avg (fun t => fiber c P u t 0) T = 0 :=
    (avg_eq (G := fun _ => 0) (fun _ ht => fiber_zero hu ht P) hT).trans (avg_const 0 hT)
  rw [hz,sub_zero] at hs
  refine hs.congr_fun fun m => ?_
  rw [two_mul]
  exact congrArg (fun r => avg (fun t => fiber c P u t ((m:ℤ)+1)) T + r)
    (avg_eq (fun _ ht => (opposite_frequency hu h ht (by omega : (m:ℤ)+1 ≠ 0)).symm) hT)

end ModalTime
open ModalTime Master Channel FourierForm

theorem averaged_modal_identity (c : Params) (u : Fields) (hu : SpatialTest c u)
    (P : Profile) (h : P.Valid) :
    ∃ Q : ℕ → ℝ → ℝ,
      (∀ m, ContinuousOn (Q m) (Ici 0)) ∧
      (∀ t ≥ 0, ∀ m : ℕ,
        let v := fun f i => SkewFlux.coeff c f t ((m:ℤ)+1,i)
        Tendsto (fun N => P.block c (wave c (m+1)) N (v u.n) (v (u.ζ-u.n))) atTop (𝓝 (Q m t))) ∧
      (∀ t ≥ 0, HasSum (fun m => 2*Q m t) (P.form c u t)) ∧
      ∀ T > 0, HasSum (fun m => 2*avg (Q m) T) (avg (P.form c u) T) := by
  have hs := test_of_spatial hu
  refine ⟨fun m t => fiber c P u t ((m:ℤ)+1),
    fun _ => (continuous_fibers hs P).1 _,?_,fun _ ht => positive_sum hs h ht,
    fun _ hT => positive_average hs h hT⟩
  intro t ht m
  have hw : wave c (m+1) = signedWave c ((m:ℤ)+1) := by
    unfold wave signedWave
    push_cast
    rfl
  dsimp only [SkewFlux.coeff,SkewFlux.coefficient,SkewFlux.sectionValue]
  rw [hw,physical_coeff hs.n hs.wn c ht m,physical_coeff hs.q hs.wq c ht m]
  exact block_limit hs h ht (by omega)

end Transport.Proofs
end
