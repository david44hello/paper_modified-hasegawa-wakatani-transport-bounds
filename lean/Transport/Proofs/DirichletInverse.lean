/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.DirichletAdjoint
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

variable {A : Partial c} {R K : Operator c}

lemma preimage_bound {v h : Space c} (hv : Spectral c v h) :
    ‖v‖ ≤ 1/(1+π^2)*‖h‖ := by
  have h := (lower_bound hv).trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
  rcases (norm_nonneg v).eq_or_lt with hz|hp
  · rw [← hz]
    positivity
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hp
  linarith only [h]

def preimage (c : Params) (h : Space c) : Space c := (jet_surjective h).choose

lemma preimage_spec (c : Params) (h : Space c) : Spectral c (preimage c h) h :=
  (jet_exists_iff _ _).mp (jet_surjective h).choose_spec

def solve (c : Params) : Space c →ₗ[ℂ] Space c where
  toFun := preimage c
  map_add' h k := by
    apply input_unique (preimage_spec c (h+k))
    intro z
    rw [map_add,map_add,preimage_spec c h z,preimage_spec c k z,mul_add]
  map_smul' a h := by
    apply input_unique (preimage_spec c (a • h))
    intro z
    rw [map_smul,map_smul,preimage_spec c h z,RingHom.id_apply,smul_eq_mul,smul_eq_mul,
      mul_left_comm]

def inverse (c : Params) : Operator c :=
  (solve c).mkContinuous (1/(1+π^2)) fun h => preimage_bound (preimage_spec c h)

lemma inverse_spec (hA : Realizes c A) : Inverts c A (inverse c) := by
  intro v h
  rw [graph_iff hA]
  exact ⟨fun he => he ▸ (show Spectral c (inverse c h) h from preimage_spec c h),
    fun hv => input_unique (preimage_spec c h) hv⟩

lemma inverse_graph (hA : Realizes c A) (hR : Inverts c A R) (h : Space c) :
    Spectral c (R h) h := (graph_iff hA _ _).mp ((hR _ _).mp rfl)

lemma derivative (hA : Realizes c A) (hR : Inverts c A R) (hK : IsMultiplier c K)
    (h : Space c) : Jet c (R h) h (K h) := by
  have hr := inverse_graph hA hR h
  refine (jet_iff _ _ _).mpr fun z => ⟨hr z,?_⟩
  rw [coord_apply,hK h z,← coord_apply,hr z,symbol]
  change Complex.I * ↑(waveNumber c z.1) / (weight c z:ℂ) *
    ((weight c z:ℂ) * coord c z (R h)) = _
  rw [← mul_assoc,div_mul_cancel₀ _ (weight_ne c z)]

end Shifted
open Shifted

theorem dirichlet_inverse (c : Params) (A : Dirichlet.Partial c)
    (hA : Dirichlet.Realizes c A) :
    ∃! R : SkewFlux.Operator c, Dirichlet.Inverts c A R := by
  refine ⟨inverse c,inverse_spec hA,fun R hR => ?_⟩
  apply ContinuousLinearMap.ext
  intro h
  exact input_unique (inverse_graph hA hR h) (preimage_spec c h)

theorem dirichlet_skew (c : Params) (A : Dirichlet.Partial c)
    (hA : Dirichlet.Realizes c A) (R K : SkewFlux.Operator c)
    (hR : Dirichlet.Inverts c A R) (hK : SkewFlux.IsMultiplier c K) :
    ‖R‖ ≤ 1/(1+π^2) ∧ ∀ h y : SkewFlux.Space c,
      Dirichlet.Jet c (R h) h y ↔ y = K h := by
  refine ⟨R.opNorm_le_bound (by positivity) (fun h => preimage_bound (inverse_graph hA hR h)),?_⟩
  intro h y
  have hj := derivative hA hR hK h
  constructor
  · intro hy
    exact coord_ext fun z => (jet_forward hy z).2.trans (jet_forward hj z).2.symm
  · rintro rfl
    exact hj

end Transport.Proofs
end
