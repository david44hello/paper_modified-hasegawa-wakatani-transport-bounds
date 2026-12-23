/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.DirichletDense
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
namespace Shifted
open SkewFlux Dirichlet
open scoped ComplexConjugate

variable {c : Params} {u : Fields} {p : ℝ → ℝ} {t x T β γ : ℝ} {f g : Field} {m : ℤ}

lemma jet_surjective (h : Space c) : ∃ v y, Jet c v h y := by
  obtain ⟨H,hH,ht⟩ := mem_closure_iff_seq_limit.mp (core_dense c h)
  change ∀ n, ∃ f g : Field, ∃ hf : SmoothZero c f, ∃ hg : SmoothZero c g,
    embed c (diff_shift.regular hf.1) (diff_shift.regular hg.1) = H n at hH
  choose F G hf hg he using hH
  exact jet_of_limit hf hg (ht.congr' (Eventually.of_forall fun n => (he n).symm))

def Spectral (c : Params) (v h : Space c) : Prop :=
  ∀ z, coord c z h = (weight c z:ℂ)*coord c z v

lemma input_unique {v w h : Space c} (hv : Spectral c v h) (hw : Spectral c w h) :
    v = w :=
  coord_ext fun z => mul_left_cancel₀ (weight_ne c z) ((hv z).symm.trans (hw z))

lemma output_unique {v h k : Space c} (hh : Spectral c v h) (hk : Spectral c v k) :
    h = k := coord_ext fun z => (hh z).trans (hk z).symm

lemma jet_iff (v h y : Space c) : Jet c v h y ↔ SymbolGraph c v h y := by
  refine ⟨jet_forward,fun hs => ?_⟩
  obtain ⟨w,b,hj⟩ := jet_surjective h
  have he := jet_forward hj
  have hw : w = v := input_unique (h := h) (fun z => (he z).1) (fun z => (hs z).1)
  subst w
  have hb : b = y := coord_ext fun z => (he z).2.trans (hs z).2.symm
  rwa [← hb]

lemma jet_exists_iff (v h : Space c) : (∃ y, Jet c v h y) ↔ Spectral c v h := by
  constructor
  · rintro ⟨y,hj⟩ z
    exact (jet_forward hj z).1
  · intro hv
    obtain ⟨w,y,hw⟩ := jet_surjective h
    have hwe : w = v := input_unique (fun z => (jet_forward hw z).1) hv
    exact ⟨y,hwe ▸ hw⟩

end Shifted
open Shifted

theorem dirichlet_jet (c : Params) (v h y : SkewFlux.Space c) :
    Dirichlet.Jet c v h y ↔
      ∀ z, SkewFlux.coefficient c h z =
          ↑(1+SkewFlux.eigenvalue c z)*SkewFlux.coefficient c v z ∧
        SkewFlux.coefficient c y z =
          Complex.I*↑(SkewFlux.waveNumber c z.1)*SkewFlux.coefficient c v z := by
  rw [jet_iff]
  simp only [SymbolGraph,coord_apply,weight]

end Transport.Proofs
end
