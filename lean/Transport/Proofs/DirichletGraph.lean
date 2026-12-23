/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.DirichletJet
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

open SpectralFlux

def spectralGraph (c : Params) : Submodule ℂ (Space c × Space c) where
  carrier := {p | Spectral c p.1 p.2}
  zero_mem' := by intro z; simp
  add_mem' := by
    intro p q hp hq z
    simp only [Prod.fst_add,Prod.snd_add,map_add,hp z,hq z,mul_add]
  smul_mem' := by
    intro a p hp z
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,smul_eq_mul,hp z]
    ring

lemma graph_zero (p : Space c × Space c) (hp : p ∈ spectralGraph c) (he : p.1 = 0) :
    p.2 = 0 := by
  apply coord_ext
  intro z
  rw [hp z,he,map_zero,mul_zero]

variable {A : Partial c}

lemma graph_iff (hA : Realizes c A) (v h : Space c) :
    (v,h) ∈ A.graph ↔ Spectral c v h := (hA v h).trans (jet_exists_iff v h)

lemma is_graph (hA : Realizes c A) : A.graph = spectralGraph c := by
  apply SetLike.ext
  rintro ⟨v,h⟩
  exact graph_iff hA v h

lemma spectral_op (c : Params) : Realizes c (spectralGraph c).toLinearPMap := by
  intro v h
  rw [Submodule.toLinearPMap_graph_eq _ graph_zero,jet_exists_iff]
  rfl

lemma spectral_apply (hA : Realizes c A) (v : A.domain) : Spectral c v (A v) :=
  (graph_iff hA _ _).mp (A.mem_graph v)

lemma onto (hA : Realizes c A) (h : Space c) : ∃ v : A.domain, A v = h := by
  obtain ⟨v,y,hj⟩ := jet_surjective h
  have hv := (hA v h).mpr ⟨y,hj⟩
  exact ⟨⟨v,LinearPMap.mem_domain_of_mem_graph hv⟩,
    ((LinearPMap.image_iff (LinearPMap.mem_domain_of_mem_graph hv)).mpr hv).symm⟩

lemma vector_graph (hA : Realizes c A) (z : Index) :
    (vector c z,(weight c z:ℂ) • vector c z) ∈ A.graph := by
  rw [graph_iff hA]
  intro j
  rw [map_smul,smul_eq_mul,coord_vector]
  by_cases h : j = z <;> simp [h]

lemma dense_domain (hA : Realizes c A) : Dense (A.domain : Set (Space c)) := by
  intro v
  refine mem_closure_of_tendsto ((cellBasis c).hasSum_repr v) (Eventually.of_forall ?_)
  intro S
  apply Submodule.sum_mem
  intro z _
  apply Submodule.smul_mem
  rw [cellBasis,HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact LinearPMap.mem_domain_of_mem_graph (vector_graph hA z)

end Shifted
open Shifted

theorem dirichlet_operator (c : Params) :
    ∃! A : Dirichlet.Partial c, Dirichlet.Realizes c A := by
  refine ⟨(spectralGraph c).toLinearPMap,spectral_op c,fun A hA => ?_⟩
  exact LinearPMap.eq_of_eq_graph ((is_graph hA).trans (is_graph (spectral_op c)).symm)

end Transport.Proofs
end
