/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ModalTimePairs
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
namespace ModalTime
open Channel Master FourierForm
open scoped ComplexConjugate

variable {c : Params} {u : Fields} {p : ℝ → ℝ} {t x T β γ : ℝ} {f g : Field} {m : ℤ}

variable {P : Profile}

lemma resistive_series (hu : Test c u) (a : ℝ) :
    let n := fluct c u.n
    let φ := fluct c u.φ
    Resolves (fun t z => realPair (mode c n t z - (a:ℂ)*mode c φ t z)
      (mode c n t z - mode c φ t z)) (mean c ((n-a • φ)*(n-φ))) := by
  let n := fluct c u.n
  let φ := fluct c u.φ
  have hn := fluct_regular hu.n.cont c
  have hp := fluct_regular hu.p.cont c
  have bn := fun t ht => fluct_base c hu.wn (t := t) ht
  have bp := fun t ht => fluct_base c hu.wp (t := t) ht
  have h1 : ∀ t ≥ 0, baseZero (n-a • φ) t := fun t ht y => by simp [n,φ,bn t ht y,bp t ht y]
  have h2 : ∀ t ≥ 0, baseZero (n-φ) t := fun t ht y => by simp [n,φ,bn t ht y,bp t ht y]
  refine (pair_series_time (hn.diff (hp.scale a)) (hn.diff hp) h1 h2 c).congr ?_ (by intros; rfl)
  intro t ht z
  rw [regular_linear (h := n-a • φ) hn hp (bn t ht) (bp t ht) ht c (-a)
    (by intros; simp [n,φ,sub_eq_add_neg]) z,
    regular_linear (h := n-φ) hn hp (bn t ht) (bp t ht) ht c (-1)
    (by intros; simp [n,φ,sub_eq_add_neg]) z]
  simp [sub_eq_add_neg]

lemma diagonal_series (hu : Test c u) (P : Profile) :
    Resolves (diagonal c P u) (diagonalForm c P u) := by
  have sN := grad_series hu.n hu.wn hu.pn
  have sQ := grad_series hu.q hu.wq hu.pq
  have sZ := grad_series hu.z hu.wz hu.pp.lap
  have sV := grad_series hu.p hu.wp hu.pp
  have hn := fluct_regular hu.n.cont c
  have hz := fluct_regular hu.z.cont c
  have snz := pair_series_time hn hz (fun _ ht => fluct_base c hu.wn ht)
    (fun _ ht => fluct_base c hu.wz ht) c
  have sz := square_series hz (fun _ ht => fluct_base c hu.wz ht) c
  have sE := (((sN.scale c.D).add (sz.scale (P.cφ*c.D))).add
    ((resistive_series hu P.cφ).scale c.α)).scale P.aE
  have sW := (((sZ.scale c.D).add (sV.scale c.α)).add (snz.scale c.α)).scale P.cζ
  exact (sE.add (sQ.scale (P.aQ*c.D))).add sW

lemma variance_series (hu : Test c u) (P : Profile) :
    Resolves (varianceMode c P u) (P.variance c u) := by
  let q := fluct c (u.ζ-u.n)
  have hq := fluct_regular hu.q.cont c
  have hw := fun t ht => fluct_base c hu.wq (t := t) ht
  have he : radialWeight P.weight (q*q) = radialWeight P.weight q * q := by
    funext t x y
    simp [radialWeight,mul_assoc]
  change Resolves _ (mean c (radialWeight P.weight (q*q)))
  rw [he]
  exact pair_series_time (radial_regular (prof_cont P) hq) hq
    (fun t ht => radial_base (hw t ht)) hw c

lemma mixed_series (hu : Test c u) (P : Profile) :
    Resolves (mixedMode c P u) (mean c ((radialWeight (densityWeight c P) (fluct c u.n) +
      radialWeight (pvWeight c P) (fluct c (u.ζ-u.n))) * (-dy u.φ))) := by
  let A := radialWeight (densityWeight c P) (fluct c u.n)
  let B := radialWeight (pvWeight c P) (fluct c (u.ζ-u.n))
  have hU : Continuous (densityWeight c P) :=
    (continuous_const.mul (continuous_const.add (series_cont P.a))).add continuous_const
  have hV : Continuous (pvWeight c P) :=
    continuous_const.mul (continuous_const.add (series_cont P.b))
  have ha : Regular A := radial_regular hU (fluct_regular hu.n.cont c)
  have hb : Regular B := radial_regular hV (fluct_regular hu.q.cont c)
  have ba : ∀ t ≥ 0, baseZero A t := fun _ ht => radial_base (fluct_base c hu.wn ht)
  have bb : ∀ t ≥ 0, baseZero B t := fun _ ht => radial_base (fluct_base c hu.wq ht)
  have h0 : ∀ t ≥ 0, baseZero (A+B) t := fun t ht y => by simp [ba t ht y,bb t ht y]
  have hs := (pair_series_time (f := A+B) (ha.add hb) hu.p.dy.cont h0
    (fun _ ht => wall_base hu.wp.dy ht) c).scale (-1)
  refine hs.congr ?_ (fun _ _ => by rw [mul_neg,mean_neg,neg_one_mul])
  intro t ht z
  have he : mode c (A+B) t z = mode c A t z + mode c B t z := by
    rw [regular_linear (h := A+B) ha hb (ba t ht) (bb t ht) ht c 1 (by intros; simp) z]
    simp
  rw [he]
  simp [mixedMode,A,B,realPair]
  exact add_comm _ _

def combined (c : Params) (P : Profile) (u : Fields) (t : ℝ) (z : Index) :=
  diagonal c P u t z + P.γ*varianceMode c P u t z + 2*mixedMode c P u t z

lemma form_series (hu : Test c u) (P : Profile) :
    Resolves (combined c P u) (P.form c u) :=
  ((diagonal_series hu P).add ((variance_series hu P).scale P.γ)).add ((mixed_series hu P).scale 2)

end ModalTime
end Transport.Proofs
end
