/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.MasterDiagonal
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

def densityWeight (c : Params) (P : Profile) (x : ℝ) := P.aE * P.densitySlope c x + P.lam/2
def pvWeight (c : Params) (P : Profile) (x : ℝ) := P.aQ * P.pvSlope c x

def varianceMode (c : Params) (P : Profile) (u : Fields) (t : ℝ) (p : Index) :=
  let q := fluct c (u.ζ-u.n)
  realPair (mode c (radialWeight P.weight q) t p) (mode c q t p)

def mixedMode (c : Params) (P : Profile) (u : Fields) (t : ℝ) (p : Index) :=
  let n := fluct c u.n
  let q := fluct c (u.ζ-u.n)
  let U := mode c (radialWeight (densityWeight c P) n) t p
  let V := mode c (radialWeight (pvWeight c P) q) t p
  realPair (U+V) (-mode c (dy u.φ) t p)

lemma radial_base {w : ℝ → ℝ} (hf : baseZero f t) : baseZero (radialWeight w f) t :=
  fun y => by simp [radialWeight,hf y]

lemma variance_sum (hu : Test c u) (ht : 0 ≤ t) (P : Profile) :
    HasSum (varianceMode c P u t) (P.variance c u t) := by
  let q := fluct c (u.ζ-u.n)
  have hq := fluct_regular hu.q.cont c
  have hw := fluct_base c hu.wq ht
  have he : radialWeight P.weight (q*q) = radialWeight P.weight q * q := by
    funext t x y
    simp [radialWeight,mul_assoc]
  change HasSum _ (mean c (radialWeight P.weight (q*q)) t)
  rw [he]
  exact regular_pair (radial_regular (prof_cont P) hq) hq (radial_base hw) hw c ht

lemma mixed_sum (hu : Test c u) (ht : 0 ≤ t) (P : Profile) :
    HasSum (mixedMode c P u t) (mean c ((radialWeight (densityWeight c P) (fluct c u.n) +
      radialWeight (pvWeight c P) (fluct c (u.ζ-u.n))) * (-dy u.φ)) t) := by
  let A := radialWeight (densityWeight c P) (fluct c u.n)
  let B := radialWeight (pvWeight c P) (fluct c (u.ζ-u.n))
  have hU : Continuous (densityWeight c P) :=
    (continuous_const.mul (continuous_const.add (series_cont P.a))).add continuous_const
  have hV : Continuous (pvWeight c P) :=
    continuous_const.mul (continuous_const.add (series_cont P.b))
  have ha : Regular A := radial_regular hU (fluct_regular hu.n.cont c)
  have hb : Regular B := radial_regular hV (fluct_regular hu.q.cont c)
  have ba : baseZero A t := radial_base (fluct_base c hu.wn ht)
  have bb : baseZero B t := radial_base (fluct_base c hu.wq ht)
  have h0 : baseZero (A+B) t := fun y => by simp [ba y,bb y]
  rw [mul_neg,mean_neg]
  have hs := (regular_pair (f := A+B) (ha.add hb) hu.p.dy.cont h0
    (wall_base hu.wp.dy ht) c ht).neg
  refine hs.congr_fun fun p => ?_
  have he : mode c (A+B) t p = mode c A t p + mode c B t p := by
    rw [regular_linear (h := A+B) ha hb ba bb ht c 1 (by intros; simp) p]
    simp
  rw [he]
  simp [mixedMode,A,B,realPair]
  exact add_comm _ _

end Transport.Proofs.Master
