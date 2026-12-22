/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.DriveReserve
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
namespace DriveEstimates
open Channel Master

variable {c : Params} {u : Fields} {s k t ρ : ℝ} {j m : ℕ}

open Drive

private lemma mixed_fraction (hc : B2.At c c.G) (hs : 0 < s) (hk : k ≠ 0)
    (h : 816/100 ≤ modeNL c ratio s |k| ^ 2) (q w : ℂ) :
    |(57/20)*k/(1+s)*(star w*q).im| ≤ 57/2/√816*Dome.diagonal c ratio s q w := by
  have hr : ratio ∈ Ioo (0:ℝ) 1 := Interpolation.ratio_range
  have hr₀ := hr.1
  have hr₁ := sub_pos.mpr hr.2
  have hd := c.diff_pos
  obtain ⟨_,he,ha,_⟩ := Interpolation.parameters hc
  have hα : 0 < c.α := by linarith
  unfold Dome.diagonal
  apply Comparison.cross_bound (by positivity) (by positivity) (by positivity)
  rw [Comparison.mode_product he hα hr hs (abs_pos.mpr hk),sq_abs,div_pow,mul_pow,div_pow,div_pow,
    Real.sq_sqrt (by norm_num)]
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg k)]

lemma injection_bound (hc : B2.At c c.G) (hu : Test c u) (ht : 0 ≤ t) (z : SkewFlux.Index) :
    57/20 * injection c u t z ≤ 57/2/√816 * Dome.loss c u ratio t z := by
  rw [Dome.loss,Comparison.spectral_eq,SpectralFlux.q_mode hu ht,SpectralFlux.w_mode hu ht,
    injection,mode_dy hu.p hu.pp ht]
  by_cases hm : z.1 = 0
  · simp [hm,signedWave,dot,Dome.diagonal]
  simp only [hm,↓reduceIte]
  let s := eigen c z
  let k := signedWave c z.1
  let n := mode c u.n t z
  let φ := mode c u.φ t z
  have hs : 0 < s := eigen_pos c z
  have hk : k ≠ 0 := wave_ne c hm
  have hspec : 816/100 ≤ modeNL c ratio s |k| ^ 2 := by
    unfold s k eigen
    rw [Channel.lattice]
    exact dissipation_ratio hc (Nat.succ_pos _) (Int.natAbs_pos.mpr hm)
  have hz : mode c u.ζ t z = -(s:ℂ)*φ :=
    spatial_lap (u := u) hu.p hu.pp hu.wp hu.wz ht hm z.2
  rw [hz]
  have h := mixed_fraction hc hs hk hspec (-(s:ℂ)*φ-n) (n-φ)
  refine le_trans ?_ ((neg_le_abs _).trans h)
  change 57/20 * -dot n (((k:ℂ)*Complex.I)*φ) ≤ _
  apply le_of_eq
  simp [dot,Complex.mul_re,Complex.mul_im]
  field_simp
  ring

lemma flux_bound (hc : B2.At c c.G) (hu : Test c u) (ht : 0 ≤ t) :
    total*(57/20)*flux c u t ≤ 57/2/√816*dissipation c u t := by
  have hi : HasSum (injection c u t) (flux c u t) := by
    rw [flux,mean_neg]
    exact (mode_pair hu.n hu.p.dy (wall_base hu.wn ht) (wall_base hu.wp.dy ht) c ht).neg
  have hp : 0 < total := Interpolation.total_pos
  apply hasSum_le _ (hi.mul_left _) ((dissipated hu ht).mul_left _)
  intro z
  linarith only [mul_le_mul_of_nonneg_left (injection_bound hc hu ht z) hp.le]

end DriveEstimates
open DriveEstimates Channel Master

theorem drive_variance_reserve (c : Params) (hc : B2.At c c.G)
    (u : Fields) (hu : SpatialTest c u) (t : ℝ) (ht : 0 ≤ t) :
    let Q := (Drive.blend 0).form (Drive.lower c) u t
    let D := Drive.dissipation c u t
    let Z := normSq c (SkewFlux.q c u) t
    let W := (B2.profile 1).variance c u t
    (1-(57/2)/√816)*D ≤ Q ∧ D/500 ≤ (1-(57/2)/√816)*D ∧
    9/10*(B2.aE:ℝ)*c.D*Z ≤ D ∧ 54/10000*Z ≤ 9/10*(B2.aE:ℝ)*c.D*Z ∧
    1/100000*Z ≤ Q ∧ (B2.γ:ℝ)*W ≤ 1/100000*Z := by
  intro Q D Z W
  have hx := test_of_spatial hu
  have h₁ : 9/10*(B2.aE:ℝ)*c.D*Z ≤ D := pv_floor hx ht
  have hZ : 0 ≤ Z := normSq_nonneg _ _ _
  have h₂ : 54/10000*Z ≤ 9/10*(B2.aE:ℝ)*c.D*Z := by
    apply mul_le_mul_of_nonneg_right _ hZ
    rw [(Interpolation.parameters hc).1]
    norm_num [B2]
  have hd : 0 ≤ D := le_trans (by positivity) (h₂.trans h₁)
  have he : Q = D - Drive.total*(57/20)*flux c u t :=
    (drive_lower_identity c hc u hu t ht).2.2.2.2
  have h₃ : (1-(57/2)/√816)*D ≤ Q := by
    rw [he]
    unfold D
    linarith only [flux_bound hc hx ht]
  have h₄ : D/500 ≤ (1-(57/2)/√816)*D := by
    linarith only [mul_le_mul_of_nonneg_right drive_lattice.2.2.2.2.2.2 hd]
  exact ⟨h₃,h₄,h₁,h₂,by linarith only [hZ,h₁,h₂,h₃,h₄],Interpolation.variance_floor hx ht⟩

end Transport.Proofs
end
