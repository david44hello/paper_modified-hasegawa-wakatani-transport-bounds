/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.DirichletDifferences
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

variable {F G : ℕ → Field}

lemma part_limit (hf : ∀ n, SmoothZero c (F n)) (hg : ∀ n, SmoothZero c (G n))
    {h : Space c}
    (ht : Tendsto (fun n => embed c (diff_shift.regular (hf n).1)
      (diff_shift.regular (hg n).1)) atTop (𝓝 h))
    {D : Field → Field} (hd : Differential D) (hb : BoundedPart D) :
    ∃ v, Approximates c F G D v := by
  let V := fun n => embed c (hd.regular (hf n).1) (hd.regular (hg n).1)
  have hv : CauchySeq V := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq ε hε
    exact ⟨N,fun i hi j hj => lt_of_le_of_lt
      (derivative_distance hd hb (hf i) (hg i) (hf j) (hg j)) (hN i hi j hj)⟩
  obtain ⟨v,hl⟩ := cauchySeq_tendsto_of_complete hv
  exact ⟨v,V,hl,fun n => embed_ae c (hd.regular (hf n).1) (hd.regular (hg n).1)⟩

/-- Approximation of the shifted output by smooth outputs provides a
common sequence for all derivatives, using completeness of the cell L² space. -/
lemma jet_of_limit (hf : ∀ n, SmoothZero c (F n)) (hg : ∀ n, SmoothZero c (G n))
    {h : Space c}
    (ht : Tendsto (fun n => embed c (diff_shift.regular (hf n).1)
      (diff_shift.regular (hg n).1)) atTop (𝓝 h)) :
    ∃ v y, Jet c v h y := by
  obtain ⟨bi,bx,by',bxx,bxy,byy⟩ := bounds
  obtain ⟨v,hv⟩ := part_limit hf hg ht identity bi
  obtain ⟨x,hx⟩ := part_limit hf hg ht identity.radial bx
  obtain ⟨y,hy⟩ := part_limit hf hg ht identity.around by'
  obtain ⟨xx,hxx⟩ := part_limit hf hg ht identity.radial.radial bxx
  obtain ⟨xy,hxy⟩ := part_limit hf hg ht identity.around.radial bxy
  obtain ⟨yy,hyy⟩ := part_limit hf hg ht identity.around.around byy
  refine ⟨v,y,F,G,fun n => ⟨hf n,hg n⟩,hv,hy,x,xx,xy,yy,hx,hxx,hxy,hyy,?_⟩
  have tv := approx_limit (fun n => (hf n).1) (fun n => (hg n).1) hv
  have tx := approx_limit (fun n => (hf n).1.dx.dx) (fun n => (hg n).1.dx.dx) hxx
  have ty := approx_limit (fun n => (hf n).1.dy.dy) (fun n => (hg n).1.dy.dy) hyy
  exact tendsto_nhds_unique ht (((tv.sub tx).sub ty).congr'
    (Eventually.of_forall fun n => (embed_shift c (hf n).1 (hg n).1).symm))

end Shifted
end Transport.Proofs
end
