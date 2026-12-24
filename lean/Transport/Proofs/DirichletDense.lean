/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.DirichletLimit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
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
open scoped ContDiff

def coreRange (c : Params) : Set (Space c) :=
  {h | ∃ f g : Field, ∃ hf : SmoothZero c f, ∃ hg : SmoothZero c g,
    embed c (diff_shift.regular hf.1) (diff_shift.regular hg.1) = h}

lemma range_sub {h k : Space c} (hh : h ∈ coreRange c) (hk : k ∈ coreRange c) :
    h-k ∈ coreRange c := by
  obtain ⟨f,g,hf,hg,rfl⟩ := hh
  obtain ⟨a,b,ha,hb,rfl⟩ := hk
  exact ⟨f-a,g-b,core_diff hf ha,core_diff hg hb,
    (embed_sub c diff_shift hf.1 hg.1 ha.1 hb.1).symm⟩

lemma vector_smooth (c : Params) (z : Index) (a : ℂ) :
    ∃ f g : Field, ∃ hf : SmoothZero c f, ∃ hg : SmoothZero c g,
      embed c hf.1 hg.1 = a • vector c z := by
  let U := fun p : ℝ × ℝ => a * atom c z p
  let f : Field := fun _ x y => (U (x,y)).re
  let g : Field := fun _ x y => (U (x,y)).im
  have hc : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => U q.2) := by
    simp only [U,atom,Weighted.wavelet,fourier_coe_apply]
    simp only [show Complex.ofReal = ⇑Complex.ofRealCLM from rfl]
    fun_prop
  have hp (x y : ℝ) : U (x,y+c.Ly) = U (x,y) := by
    unfold U atom
    dsimp only
    rw [sub_zero,AddCircle.coe_add_period]
  have h0 (x) (hx : x ∈ ({0,1} : Set ℝ)) (y : ℝ) : U (x,y) = 0 := by
    rcases hx with rfl|hx
    · simp [U,atom,Weighted.wavelet]
    · rw [Set.mem_singleton_iff] at hx
      have hw : Weighted.wavelet z.2 1 = 0 := by
        rw [Weighted.wavelet,mul_one,Real.sin_nat_mul_pi,mul_zero]
      simp [U,atom,hx,hw]
  have hf : SmoothZero c f :=
    ⟨(Complex.reCLM.contDiff.comp hc).contDiffOn, fun _ _ x _ y => congrArg Complex.re (hp x y),
      fun _ _ x hx y => by simp [f,h0 x hx y]⟩
  have hg : SmoothZero c g :=
    ⟨(Complex.imCLM.contDiff.comp hc).contDiffOn, fun _ _ x _ y => congrArg Complex.im (hp x y),
      fun _ _ x hx y => by simp [g,h0 x hx y]⟩
  refine ⟨f,g,hf,hg,?_⟩
  apply Lp.ext
  filter_upwards [embed_ae c hf.1 hg.1,Lp.coeFn_smul a (vector c z),vector_ae c z]
    with p he hs hv
  rw [he,hs,Pi.smul_apply,hv,smul_eq_mul,sectionValue,sectionValue]
  change (↑(U p).re:ℂ) + Complex.I * ↑(U p).im = U p
  rw [mul_comm,Complex.re_add_im]

lemma coord_vector (c : Params) (j z : Index) :
    coord c j (vector c z) = if j = z then (scale c)⁻¹ else 0 := by
  rw [coord_apply,coefficient_congr (vector_ae c z),atom_coefficient]

lemma core_vector (c : Params) (z : Index) (a : ℂ) : a • vector c z ∈ coreRange c := by
  obtain ⟨f,g,hf,hg,he⟩ := vector_smooth c z (a / (weight c z:ℂ))
  refine ⟨f,g,hf,hg,?_⟩
  rw [embed_shift c hf.1 hg.1]
  apply coord_ext
  intro j
  rw [(core_graph hf hg j).1,he,map_smul,map_smul,coord_vector,smul_eq_mul,smul_eq_mul]
  by_cases hj : j = z
  · subst j
    rw [← mul_assoc,mul_div_cancel₀ _ (weight_ne c z)]
  · simp [hj]

lemma core_zero (c : Params) : (0 : Space c) ∈ coreRange c := by
  simpa using core_vector c (0,0) 0

lemma core_dense (c : Params) : Dense (coreRange c) := by
  intro h
  refine mem_closure_of_tendsto ((cellBasis c).hasSum_repr h) (Eventually.of_forall ?_)
  intro S
  change ∑ z ∈ S, (cellBasis c).repr h z • (cellBasis c) z ∈ coreRange c
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact core_zero c
  | @insert z S hz ih =>
    rw [Finset.sum_insert hz]
    have hv : (cellBasis c).repr h z • (cellBasis c) z ∈ coreRange c := by
      rw [cellBasis,HilbertBasis.coe_mkOfOrthogonalEqBot]
      exact core_vector _ _ _
    simpa only [zero_sub,sub_neg_eq_add] using range_sub hv (range_sub (core_zero c) ih)

end Shifted
end Transport.Proofs
end
