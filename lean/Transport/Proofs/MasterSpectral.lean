/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.MasterFibers
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped ContDiff Topology ComplexConjugate
namespace Transport.Proofs.Master
open Channel

variable {f g h : Field} {c : Params} {t : ℝ} {u : Fields} {m : ℤ} {P : Profile}

lemma mode_zeta (hu : Test c u) (ht : 0 ≤ t) (p : Index) :
    mode c u.n t p + mode c (u.ζ-u.n) t p = mode c u.ζ t p := by
  rw [mode_sub hu.z hu.n hu.wz hu.wn c ht]
  abel

lemma mode_potential (hu : Test c u) (ht : 0 ≤ t) (hm : m ≠ 0) (i : ℕ) :
    -mode c u.ζ t (m,i) / (spectrum (i+1) (signedWave c m):ℂ) = mode c u.φ t (m,i) := by
  have he : spectrum (i+1) (signedWave c m) = eigen c (m,i) := by simp [eigen,spectrum]
  have h0 : (eigen c (m,i):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (eigen_pos c _).ne'
  rw [he,div_eq_iff h0]
  change -sine (yCoef c u.ζ t m) i = sine (yCoef c u.φ t m) i *
    (spectrum (i+1) |signedWave c m|:ℂ)
  rw [spatial_lap (u := u) hu.p hu.pp hu.wp hu.wz ht hm i]
  ring

lemma mode_velocity (hu : Test c u) (ht : 0 ≤ t) (p : Index) :
    -mode c (dy u.φ) t p = -Complex.I * (signedWave c p.1:ℂ) * mode c u.φ t p := by
  rw [mode_dy hu.p hu.pp ht]
  ring

lemma pair_symm (v w : ℂ) : realPair v w = realPair w v := by unfold realPair; ring

theorem block_expansion (hu : Test c u) (ht : 0 ≤ t) (hm : m ≠ 0) (P : Profile) (N : ℕ) :
    P.block c (signedWave c m) N (radialSeq c u.n t m) (radialSeq c (u.ζ-u.n) t m) =
      (∑ i ∈ Finset.range N, diagonal c P u t (m,i)) +
        P.γ * (∑ i ∈ Finset.range N, weightTerm P (radialSeq c (u.ζ-u.n) t m) N i) +
        2 * (∑ i ∈ Finset.range N,
          mixedTerm c P (radialSeq c u.n t m) (radialSeq c (u.ζ-u.n) t m)
            (radialSeq c (dy u.φ) t m) N i) := by
  rw [Profile.block,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [weightTerm,mixedTerm,weightedCutoff,diagonal,radialSeq]
  rw [mode_zeta hu ht,mode_potential hu ht hm,mode_velocity hu ht,
    fluct_mode hu.n hu.pn ht,fluct_mode hu.p hu.pp ht,fluct_mode hu.z hu.pp.lap ht]
  simp only [loss,eigen,hm,↓reduceIte,Complex.ofReal_one,one_mul,spectrum,sq_abs]
  rw [pair_symm (mode c (u.ζ-u.n) t (m,i)) (_ + _)]
  ring

def fiber (c : Params) (P : Profile) (u : Fields) (t : ℝ) (m : ℤ) :=
  (∑' i, diagonal c P u t (m,i)) + P.γ*(∑' i, varianceMode c P u t (m,i)) +
    2*(∑' i, mixedMode c P u t (m,i))

lemma fiber_zero (hu : Test c u) (ht : 0 ≤ t) (P : Profile) : fiber c P u t 0 = 0 := by
  have hd (i : ℕ) : diagonal c P u t (0,i) = 0 := by
    simp [diagonal,loss,fluct_mode hu.n hu.pn ht,fluct_mode hu.p hu.pp ht,
      fluct_mode hu.z hu.pp.lap ht,realPair]
  have hv (i : ℕ) : varianceMode c P u t (0,i) = 0 := by
    simp [varianceMode,fluct_mode hu.q hu.pq ht,realPair]
  have hw (i : ℕ) : mixedMode c P u t (0,i) = 0 := by
    simp [mixedMode,mode_dy hu.p hu.pp ht,signedWave,realPair]
  simp [fiber,hd,hv,hw]

theorem fiber_positive (hu : Test c u) (h : P.Valid) (hp : P.BlocksPositive c)
    (ht : 0 ≤ t) (hs : Summable (diagonal c P u t)) (m : ℤ) : 0 ≤ fiber c P u t m := by
  by_cases hm : m = 0
  · rw [hm,fiber_zero hu ht P]
  have hd := (hs.prod_factor m).hasSum.tendsto_sum_nat
  have hlim := (hd.add ((weight_limit hu h ht hm).const_mul P.γ)).add
    ((mix_limit hu h ht hm).const_mul 2)
  refine ge_of_tendsto hlim (Eventually.of_forall fun N => ?_)
  exact (signed_block hp hm N (radialSeq c u.n t m) (radialSeq c (u.ζ-u.n) t m)).trans_eq
    (block_expansion hu ht hm P N)

end Transport.Proofs.Master
