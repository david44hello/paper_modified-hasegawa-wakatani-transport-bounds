/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SkewBasis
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

abbrev Series := lp (fun _ : Index => ℂ) 2

lemma series_mem {a : Index → ℂ} (ha : Summable (fun z => ‖a z‖^2)) :
    Memℓp (E := fun _ : Index => ℂ) a 2 := by
  apply memℓp_gen
  simpa using ha

lemma ext {v w : Space c} (h : ∀ z, coefficient c v z = coefficient c w z) : v = w := by
  apply (cellBasis c).repr.injective
  apply lp.ext
  funext z
  rw [transform,transform,h]

lemma realize (c : Params) (a : Series) :
    ∃ v : Space c, ∀ z, coefficient c v z = a z := by
  obtain ⟨v,hv⟩ := (cellBasis c).repr.surjective (scale c • a)
  refine ⟨v,fun z => mul_left_cancel₀ (scale_ne c) ?_⟩
  rw [← transform,hv]
  rfl

end SpectralFlux
open SpectralFlux

theorem skew_synthesis (c : Params) (a : SkewFlux.Index → ℂ)
    (ha : Summable (fun z => ‖a z‖^2)) :
    ∃! v : SkewFlux.Space c, SkewFlux.coefficient c v = a := by
  obtain ⟨v,hv⟩ := realize c ⟨a,series_mem ha⟩
  refine ⟨v,funext hv,fun w hw => ?_⟩
  exact SpectralFlux.ext fun z => (congrFun hw z).trans (hv z).symm

end Transport.Proofs
end
