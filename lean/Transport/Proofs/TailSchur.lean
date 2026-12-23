/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.TailAssembly
public import Transport.Proofs.BlockExtension
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Set Real
open scoped Topology
namespace Transport.Proofs

theorem tail_poloidal_margin (P : Profile) (c : Params) (hP : P.Valid)
    (p : ℝ) (hp : P.γ = 0 ∨ ∀ r ∈ Icc (0:ℝ) 1, p ≤ P.weight r)
    (K : ℕ) (htest : TailSteps.Test P c (spectrum 1 (↑(K+1))) (1/↑(K+1)) p)
    (k : ℕ) (hk : K < k) (N : ℕ) (n q : ℕ → ℂ) :
    let δ := TailSteps.margin P c (spectrum 1 (↑(K+1))) (1/↑(K+1)) p
    0 < δ ∧ δ * modeMass N n q ≤ P.block c k N n q := by
  intro δ
  let s := spectrum 1 (↑(K+1))
  let t : ℝ := 1/↑(K+1)
  have hz : TailSteps.Zone k s t 0 N := by
    refine ⟨by unfold s spectrum; positivity, by unfold t; positivity, ?_⟩
    intro i _ _
    have hm : (↑(K+1) : ℝ) ≤ k := by exact_mod_cast Nat.succ_le_of_lt hk
    have hp : 0 < (k:ℝ) := lt_of_lt_of_le (by positivity) hm
    constructor
    · unfold s spectrum
      gcongr
      omega
    · unfold t
      rw [abs_of_pos hp, div_le_div_iff₀ (by unfold spectrum; positivity) (by positivity), one_mul]
      refine (mul_le_mul_of_nonneg_left hm hp.le).trans ?_
      rw [← sq]
      exact le_add_of_nonneg_left (sq_nonneg _)
  have all (x : ℕ → ℂ) : high 0 x = x := by funext i; simp [high]
  simpa only [all] using tail_general_margin P c hP p hp k s t 0 N hz htest n q

theorem tail_radial_margin (P : Profile) (c : Params) (hP : P.Valid)
    (p : ℝ) (hp : P.γ = 0 ∨ ∀ r ∈ Icc (0:ℝ) 1, p ≤ P.weight r)
    (k : ℝ) (hk : 0 < k) (J : ℕ)
    (htest : TailSteps.Test P c (spectrum (J+1) k) (k/spectrum (J+1) k) p)
    (N : ℕ) (n q : ℕ → ℂ) :
    let δ := TailSteps.margin P c (spectrum (J+1) k) (k/spectrum (J+1) k) p
    0 < δ ∧ δ * modeMass N (high J n) (high J q) ≤ P.block c k N (high J n) (high J q) := by
  let s := spectrum (J+1) k
  have hs : 0 < s := by unfold s spectrum; positivity
  have hz : TailSteps.Zone k s (k/s) J N := by
    refine ⟨hs, by positivity, ?_⟩
    intro i hi _
    have hm : s ≤ spectrum (i+1) k := by unfold s spectrum; gcongr
    rw [abs_of_pos hk]
    exact ⟨hm, div_le_div_of_nonneg_left hk.le hs hm⟩
  exact tail_general_margin P c hP p hp k s (k/s) J N hz htest n q

theorem tail_coupling_band (P : Profile) (c : Params) (k : ℝ)
    (J d N : ℕ) (hb : P.Band d) (hN : J+d ≤ N) (n q : ℕ → ℂ) :
    P.block c k N n q - P.block c k N (high J n) (high J q) =
      P.block c k (J+d) n q - P.block c k (J+d) (high J n) (high J q) := by
  exact (Tail.block_delta P c k hb hN n q).symm

theorem tail_augmented_lower (P : Profile) (c : Params) (k : ℝ)
    (J d N : ℕ) (hb : P.Band d) (hN : J+d ≤ N) (δ : ℝ) (hδ : 0 < δ)
    (n q : ℕ → ℂ)
    (ht : δ * modeMass N (high J n) (high J q) ≤ P.block c k N (high J n) (high J q)) :
    let x := high J n
    let y := high J q
    P.augmented c k J d δ n q ≤
      P.augmented c k J d δ n q + δ*(modeMass N x y - modeMass (J+d) x y) ∧
    P.augmented c k J d δ n q + δ*(modeMass N x y - modeMass (J+d) x y) ≤
      P.block c k N n q := by
  intro x y
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hδ.le (sub_nonneg.mpr (mass_mono hN x y)))
  · unfold Profile.augmented
    rw [Tail.block_delta P c k hb hN]
    linarith only [ht]

theorem tail_schur_variational {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (L δ : ℝ) (hδ : 0 < δ) (w : Y) (T : Y → ℝ) (hT : ∀ y, δ * ‖y‖^2 ≤ T y) :
    (⨅ y : Y, L + 2 * inner ℝ w y + δ * ‖y‖^2) = L - δ⁻¹ * ‖w‖^2 ∧
    L - δ⁻¹ * ‖w‖^2 ≤ ⨅ y : Y, L + 2 * inner ℝ w y + T y := by
  let F := fun y : Y => L + 2 * inner ℝ w y + δ * ‖y‖^2
  let b := L - δ⁻¹ * ‖w‖^2
  have square (y : Y) : F y = b + δ * ‖δ⁻¹ • w + y‖^2 := by
    unfold F b
    rw [norm_add_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hδ)]
    field_simp
    ring
  have lower (y : Y) : b ≤ F y := by
    rw [square]
    exact le_add_of_nonneg_right (mul_nonneg hδ.le (sq_nonneg _))
  have hbound : BddBelow (Set.range F) := by
    refine ⟨b, ?_⟩
    rintro _ ⟨y,rfl⟩
    exact lower y
  refine ⟨le_antisymm ?_ (le_ciInf lower), le_ciInf fun y => ?_⟩
  · refine (ciInf_le hbound (-(δ⁻¹ • w))).trans_eq ?_
    rw [square]
    simp [b]
  · exact (lower y).trans (add_le_add le_rfl (hT y))

namespace TailEstimate

private lemma dot_self_nonneg {n : ℕ} (y : Fin n → ℝ) :
    0 ≤ dotProduct y y := Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private lemma inverse_bound {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (hu : IsUnit T)
    (δ : ℝ) (hδ : 0 < δ)
    (hT : ∀ y : Fin n → ℝ, δ * dotProduct y y ≤ dotProduct y (T.mulVec y))
    (w : Fin n → ℝ) :
    dotProduct w ((T⁻¹).mulVec w) ≤ δ⁻¹ * dotProduct w w := by
  let y := (T⁻¹).mulVec w
  have he : T.mulVec y = w := by
    rw [show y = (T⁻¹).mulVec w from rfl, Matrix.mulVec_mulVec,
      T.mul_nonsing_inv (T.isUnit_iff_isUnit_det.mp hu), Matrix.one_mulVec]
  have ht := hT y
  rw [he, dotProduct_comm y w] at ht
  have hs := dot_self_nonneg (w - δ • y)
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm y w] at hs
  rw [← div_eq_inv_mul, le_div_iff₀ hδ]
  change dotProduct w y * δ ≤ dotProduct w w
  linarith only [hs, mul_le_mul_of_nonneg_left ht hδ.le]

end TailEstimate
open TailEstimate

theorem tail_schur_matrix (m n : ℕ) (L : Matrix (Fin m) (Fin m) ℝ)
    (E : Matrix (Fin m) (Fin n) ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
    (δ : ℝ) (hδ : 0 < δ)
    (hT : ∀ y : Fin n → ℝ, δ * dotProduct y y ≤ dotProduct y (T.mulVec y)) :
    IsUnit T ∧ ∀ x : Fin m → ℝ,
      dotProduct x ((L - δ⁻¹ • (E * E.transpose)).mulVec x) ≤
      dotProduct x ((L - E * T⁻¹ * E.transpose).mulVec x) := by
  have hu : IsUnit T := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro a b hab
    have ht := hT (a-b)
    rw [Matrix.mulVec_sub, hab, sub_self, dotProduct_zero] at ht
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp
      (le_antisymm (nonpos_of_mul_nonpos_right ht hδ) (dot_self_nonneg _)))
  refine ⟨hu, fun x => ?_⟩
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, ← Matrix.mulVec_mulVec]
  apply sub_le_sub_left
  rw [Matrix.dotProduct_mulVec x E, Matrix.dotProduct_mulVec x E, ← Matrix.mulVec_transpose]
  exact inverse_bound T hu δ hδ hT (E.transpose.mulVec x)

end Transport.Proofs
end
