/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.DirichletModes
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

def coord (c : Params) (z : Index) : Space c →L[ℂ] ℂ :=
  (scale c)⁻¹ • innerSL ℂ (vector c z)

lemma coord_apply (v : Space c) (z : Index) : coord c z v = coefficient c v z := by
  change (scale c)⁻¹ * inner ℂ (vector c z) v = _
  rw [vector_inner,inv_mul_cancel_left₀ (scale_ne c)]

lemma coord_ext {v w : Space c} (h : ∀ z, coord c z v = coord c z w) : v = w := by
  apply SpectralFlux.ext
  intro z
  rw [← coord_apply,← coord_apply,h]

def realView (c : Params) (hf : smooth f) : Space c :=
  (represent hf.cont c le_rfl).choose

lemma real_ae (c : Params) (hf : smooth f) :
    (realView c hf : ℝ × ℝ → ℂ) =ᵐ[measure c] sectionValue f 0 :=
  (represent hf.cont c le_rfl).choose_spec

def embed (c : Params) (hf : smooth f) (hg : smooth g) : Space c :=
  realView c hf + Complex.I • realView c hg

lemma embed_ae (c : Params) (hf : smooth f) (hg : smooth g) :
    (embed c hf hg : ℝ × ℝ → ℂ) =ᵐ[measure c] fun p =>
      sectionValue f 0 p + Complex.I * sectionValue g 0 p := by
  unfold embed
  filter_upwards [Lp.coeFn_add (realView c hf) (Complex.I • realView c hg),
    Lp.coeFn_smul Complex.I (realView c hg),real_ae c hf,real_ae c hg] with p hp hs h1 h2
  rw [hp,Pi.add_apply,hs,Pi.smul_apply,h1,h2,smul_eq_mul]

lemma coord_embed (c : Params) (hf : smooth f) (hg : smooth g) (z : Index) :
    coord c z (embed c hf hg) = coeff c f 0 z + Complex.I * coeff c g 0 z := by
  rw [embed,map_add,map_smul,coord_apply,coord_apply,coefficient_congr (real_ae c hf),
    coefficient_congr (real_ae c hg)]
  rfl

def SymbolGraph (c : Params) (v h y : Space c) : Prop :=
  ∀ z, coord c z h = (weight c z:ℂ)*coord c z v ∧
    coord c z y = Complex.I*↑(waveNumber c z.1)*coord c z v

lemma core_graph (hf : SmoothZero c f) (hg : SmoothZero c g) :
    SymbolGraph c (embed c hf.1 hg.1)
      (embed c hf.1 hg.1 - embed c hf.1.dx.dx hg.1.dx.dx - embed c hf.1.dy.dy hg.1.dy.dy)
      (embed c hf.1.dy hg.1.dy) := by
  intro z
  simp only [map_sub,coord_embed,coeff_y hf,coeff_y hg]
  constructor
  · rw [mul_add,mul_left_comm (weight c z:ℂ) Complex.I,← coeff_shift hf,← coeff_shift hg]
    ring
  · ring

lemma approx_limit {F G : ℕ → Field} {D : Field → Field} {v : Space c}
    (hf : ∀ n, smooth (D (F n))) (hg : ∀ n, smooth (D (G n)))
    (h : Approximates c F G D v) :
    Tendsto (fun n => embed c (hf n) (hg n)) atTop (𝓝 v) := by
  obtain ⟨V,hV,he⟩ := h
  exact hV.congr' (Eventually.of_forall fun n =>
    Lp.ext ((he n).trans (embed_ae c (hf n) (hg n)).symm))

lemma graph_limit {V H Y : ℕ → Space c} {v h y : Space c}
    (hv : Tendsto V atTop (𝓝 v)) (hh : Tendsto H atTop (𝓝 h)) (hy : Tendsto Y atTop (𝓝 y))
    (hg : ∀ n, SymbolGraph c (V n) (H n) (Y n)) : SymbolGraph c v h y := by
  intro z
  have hc := (coord c z).continuous
  have ht := (hc.tendsto _).comp hv
  exact ⟨tendsto_nhds_unique ((hc.tendsto _).comp hh)
    ((ht.const_mul _).congr' (Eventually.of_forall fun n => (hg n z).1.symm)),
    tendsto_nhds_unique ((hc.tendsto _).comp hy)
      ((ht.const_mul _).congr' (Eventually.of_forall fun n => (hg n z).2.symm))⟩

lemma jet_forward {v h y : Space c} (hj : Jet c v h y) : SymbolGraph c v h y := by
  obtain ⟨F,G,hs,hv,hy,x,xx,xy,yy,_,hxx,_,hyy,rfl⟩ := hj
  have tv := approx_limit (fun n => (hs n).1.1) (fun n => (hs n).2.1) hv
  have ty := approx_limit (fun n => (hs n).1.1.dy) (fun n => (hs n).2.1.dy) hy
  have tx2 := approx_limit (fun n => (hs n).1.1.dx.dx) (fun n => (hs n).2.1.dx.dx) hxx
  have ty2 := approx_limit (fun n => (hs n).1.1.dy.dy) (fun n => (hs n).2.1.dy.dy) hyy
  exact graph_limit tv ((tv.sub tx2).sub ty2) ty fun n => core_graph (hs n).1 (hs n).2

end Shifted
end Transport.Proofs
end
