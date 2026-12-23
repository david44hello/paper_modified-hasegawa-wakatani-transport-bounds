/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SkewPlancherel
public import Transport.Proofs.SineProducts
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

open Weighted

lemma cell_mem {F : ℝ × ℝ → ℂ} (h : ContinuousOn F (cell c)) :
    MemLp F 2 (measure c) := by
  have hs : Ioc (0:ℝ) 1 ×ˢ Ioc 0 c.Ly ⊆ cell c :=
    fun _ hx => ⟨Ioc_subset_Icc_self hx.1,Ioc_subset_Icc_self hx.2⟩
  exact (memLp_two_iff_integrable_sq_norm
    ((h.integrableOn_compact (μ := volume) (cell_compact c)).mono_set hs).aestronglyMeasurable).mpr
      (((h.norm.pow 2).integrableOn_compact (cell_compact c)).mono_set hs)

def scale (c : Params) : ℂ := ↑(√c.Ly)

lemma scale_sq (c : Params) : scale c ^ 2 = (c.Ly : ℂ) := by
  unfold scale
  exact_mod_cast Real.sq_sqrt c.period_pos.le

lemma scale_ne (c : Params) : scale c ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr c.period_pos).ne'

def atom (c : Params) (z : Index) (p : ℝ × ℝ) : ℂ :=
  ((scale c)⁻¹ * ↑(wavelet z.2 p.1)) * fourier z.1 (p.2 : AddCircle (c.Ly - 0))

lemma atom_mem (c : Params) (z : Index) : MemLp (atom c z) 2 (measure c) := by
  apply cell_mem
  exact ((continuous_const.mul (Complex.continuous_ofReal.comp
    ((wavelet_cont _).comp continuous_fst))).mul
      (((map_continuous (fourier z.1)).comp (AddCircle.continuous_mk' _)).comp
        continuous_snd)).continuousOn

def vector (c : Params) (z : Index) : Space c := (atom_mem c z).toLp _

lemma vector_ae (c : Params) (z : Index) :
    (vector c z : ℝ × ℝ → ℂ) =ᵐ[measure c] atom c z := (atom_mem c z).coeFn_toLp

lemma character_coefficient (c : Params) (j m : ℤ) :
    fourierCoeffOn c.period_pos (fun y => fourier j (y : AddCircle (c.Ly - 0))) m =
    if m = j then 1 else 0 := by
  rw [sub_zero]
  let _ : Fact (0 < c.Ly) := ⟨c.period_pos⟩
  have h : AddCircle.liftIoc c.Ly 0 (fun y => fourier j (y : AddCircle c.Ly)) =
      (fourier j : AddCircle c.Ly → ℂ) := by
    funext x
    obtain ⟨y,hy,rfl⟩ := AddCircle.eq_coe_Ioc x
    rw [AddCircle.liftIoc_zero_coe_apply hy]
  have he := fourierCoeff_liftIoc_eq (T := c.Ly) (a := 0)
    (fun y => fourier j (y : AddCircle c.Ly)) m
  rw [h,fourierCoeff_fourier,Pi.single_apply] at he
  simpa only [zero_add] using he.symm

lemma atom_coefficient (c : Params) (z w : Index) :
    coefficient c (atom c w) z = if z = w then (scale c)⁻¹ else 0 := by
  obtain ⟨m,i⟩ := z
  obtain ⟨l,j⟩ := w
  simp only [coefficient,Onset.sineCoeff,atom,fourierCoeffOn.const_mul,
    character_coefficient,Prod.mk.injEq]
  by_cases hm : m = l
  · simp only [hm,ite_true,mul_one,true_and]
    change (∫ x in (0:ℝ)..1, (scale c)⁻¹ * ↑(wavelet j x) * (↑(wavelet i x):ℂ)) = _
    simp_rw [mul_assoc,← Complex.ofReal_mul]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,wavelet_integral]
    by_cases hi : i = j
    · simp [hi]
    · simp [hi,Ne.symm hi]
  · simp [hm]

lemma cell_integral {F : ℝ × ℝ → ℂ} (h : Integrable F (measure c)) :
    (∫ p, F p ∂measure c) = ∫ x, ∫ y, F (x,y) ∂circleMeasure c ∂radialMeasure := by
  rw [cell_measure c] at h ⊢
  exact integral_prod _ h

lemma vector_inner (v : Space c) (z : Index) :
    inner ℂ (vector c z) v = scale c * coefficient c v z := by
  have he : (fun p => inner ℂ (vector c z p) (v p)) =ᵐ[measure c]
      fun p => inner ℂ (atom c z p) (v p) := by
    filter_upwards [vector_ae c z] with p hp
    rw [hp]
  have hi := (L2.integrable_inner (𝕜 := ℂ) (vector c z) v).congr he
  rw [L2.inner_def,integral_congr_ae he,cell_integral hi,coefficient,Onset.sineCoeff,
    intervalIntegral.integral_of_le zero_le_one,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [fourierCoeffOn_eq_integral,sub_zero,intervalIntegral.integral_of_le c.period_pos.le,
    smul_eq_mul,Complex.real_smul,RCLike.inner_apply',atom,map_mul,map_inv₀,
    show conj (scale c) = scale c from Complex.conj_ofReal _, Complex.conj_ofReal,← fourier_neg]
  rw [← integral_const_mul,← integral_mul_const,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only [wavelet]
  rw [Complex.ofReal_div,Complex.ofReal_one,← scale_sq c]
  have hn := scale_ne c
  field_simp

lemma vector_orthonormal (c : Params) : Orthonormal ℂ (vector c) := by
  rw [orthonormal_iff_ite]
  intro z w
  rw [vector_inner,coefficient_congr (vector_ae c w),atom_coefficient]
  split <;> simp [scale_ne]

lemma vector_complete (c : Params) :
    (Submodule.span ℂ (Set.range (vector c)))ᗮ = ⊥ := by
  refine eq_bot_iff.mpr ?_
  intro v hv
  have hz (z : Index) : coefficient c v z = 0 := by
    have h : inner ℂ (vector c z) v = 0 :=
      hv _ (Submodule.subset_span (Set.mem_range_self z))
    rw [vector_inner] at h
    exact (mul_eq_zero.mp h).resolve_left (scale_ne c)
  have h := full_parseval v
  simp only [hz,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at h
  have he : ‖v‖^2/c.Ly = 0 := h.unique hasSum_zero
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp he).resolve_right c.period_pos.ne'))

/-- The radial index starts at one, while the periodic index runs through all integers. -/
def cellBasis (c : Params) : HilbertBasis Index ℂ (Space c) :=
  HilbertBasis.mkOfOrthogonalEqBot (vector_orthonormal c) (vector_complete c)

lemma transform (v : Space c) (z : Index) :
    (cellBasis c).repr v z = scale c * coefficient c v z := by
  rw [HilbertBasis.repr_apply_apply,cellBasis,HilbertBasis.coe_mkOfOrthogonalEqBot,vector_inner]

end SpectralFlux
end Transport.Proofs
end
