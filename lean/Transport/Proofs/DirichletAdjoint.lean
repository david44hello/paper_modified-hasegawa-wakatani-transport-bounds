/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.DirichletGraph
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
variable {A : Partial c}

lemma repr_eq {v h : Space c} (hs : Spectral c v h) (z : Index) :
    (cellBasis c).repr h z = (weight c z:ℂ)*(cellBasis c).repr v z := by
  rw [transform,transform,← coord_apply,← coord_apply,hs z,mul_left_comm]

lemma inner_series (v w : Space c) :
    HasSum (fun z => inner ℂ ((cellBasis c).repr v z) ((cellBasis c).repr w z))
      (inner ℂ v w) := by
  rw [← (cellBasis c).repr.inner_map_map v w]
  exact lp.hasSum_inner _ _

lemma symmetric (hA : Realizes c A) : A.IsFormalAdjoint A := by
  intro v w
  rw [← (inner_series (A v) w).tsum_eq,← (inner_series v (A w)).tsum_eq]
  refine tsum_congr fun z => ?_
  rw [repr_eq (spectral_apply hA v),repr_eq (spectral_apply hA w),
    RCLike.inner_apply,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

/-- Surjectivity and symmetry force every adjoint vector back into the domain. -/
lemma self_adjoint (hA : Realizes c A) : IsSelfAdjoint A := by
  have hd := dense_domain hA
  have hs := symmetric hA
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm (LinearPMap.le_of_le_graph ?_) (hs.le_adjoint hd)
  intro p hp
  obtain ⟨w,rfl⟩ := (A.adjoint.mem_graph_iff').mp hp
  obtain ⟨v,hv⟩ := onto hA (A.adjoint w)
  have hw : (w : Space c) = (v : Space c) := by
    apply ext_inner_right ℂ
    intro k
    obtain ⟨x,rfl⟩ := onto hA k
    rw [← LinearPMap.adjoint_isFormalAdjoint hd w x,← hv,hs v x]
  rw [hw,← hv]
  exact A.mem_graph v

lemma real_self (v : Space c) : (inner ℂ v v).re = ‖v‖^2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) v

lemma lower_bound {v h : Space c} (hs : Spectral c v h) :
    (1+π^2)*‖v‖^2 ≤ (inner ℂ v h).re := by
  have hv := Complex.hasSum_re (inner_series v v)
  rw [real_self] at hv
  refine hasSum_le (fun z => ?_) (hv.mul_left (1+π^2))
    (Complex.hasSum_re (inner_series v h))
  rw [repr_eq hs z,RCLike.inner_apply,RCLike.inner_apply,mul_assoc,Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_right (weight_ge c z) (by
    rw [← RCLike.inner_apply]
    exact (sq_nonneg _).trans_eq (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm)

lemma domain_test (hA : Realizes c A) (v : Space c) :
    v ∈ A.domain ↔ Summable (fun z => weight c z^2 * ‖coefficient c v z‖^2) := by
  let a := fun z => (weight c z:ℂ) * coefficient c v z
  have he : (fun z => weight c z^2 * ‖coefficient c v z‖^2) = fun z => ‖a z‖^2 := by
    funext z
    unfold a
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [he,LinearPMap.mem_domain_iff]
  constructor
  · rintro ⟨h,hh⟩
    have hs := (graph_iff hA v h).mp hh
    have eq : coefficient c h = a := by
      funext z
      rw [← coord_apply,hs z,coord_apply]
    rw [← eq]
    exact (full_parseval h).summable
  · intro h
    obtain ⟨w,hw,_⟩ := skew_synthesis c a h
    refine ⟨w,(graph_iff hA v w).mpr ?_⟩
    intro z
    rw [coord_apply,coord_apply,hw]

end Shifted
open Shifted

theorem dirichlet_positive (c : Params) (A : Dirichlet.Partial c)
    (hA : Dirichlet.Realizes c A) :
    IsSelfAdjoint A ∧ Dense (A.domain : Set (SkewFlux.Space c)) ∧ A.IsClosed ∧
    (∀ v : SkewFlux.Space c, v ∈ A.domain ↔
      Summable (fun z => (1+SkewFlux.eigenvalue c z)^2 * ‖SkewFlux.coefficient c v z‖^2)) ∧
    ∀ v : A.domain, (1+π^2)*‖(v : SkewFlux.Space c)‖^2 ≤
      (inner ℂ (v : SkewFlux.Space c) (A v)).re := by
  have hs := self_adjoint hA
  exact ⟨hs,hs.dense_domain,hs.isClosed,domain_test hA,fun v => lower_bound (spectral_apply hA v)⟩

end Transport.Proofs
end
