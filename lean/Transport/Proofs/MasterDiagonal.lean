/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.MasterSigns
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

/-- Only spatial hypotheses are needed for this reduction. -/
structure Test (c : Params) (u : Fields) : Prop where
  p : smooth u.φ
  n : smooth u.n
  pp : PeriodicY c u.φ
  pn : PeriodicY c u.n
  wp : WallZero u.φ
  wn : WallZero u.n
  wz : WallZero u.ζ

lemma test_of_spatial (hu : SpatialTest c u) : Test c u :=
  ⟨hu.1, hu.2.1, fun t ht x hx => (hu.2.2.1 t ht x hx).1,
    fun t ht x hx => (hu.2.2.1 t ht x hx).2,
    fun t ht x hx y => (hu.2.2.2 t ht x hx y).1,
    fun t ht x hx y => (hu.2.2.2 t ht x hx y).2.1,
    fun t ht x hx y => (hu.2.2.2 t ht x hx y).2.2⟩

lemma Test.z (hu : Test c u) : smooth u.ζ := hu.p.lap
lemma Test.q (hu : Test c u) : smooth (u.ζ-u.n) := hu.z.sub hu.n
lemma Test.wq (hu : Test c u) : WallZero (u.ζ-u.n) := wall_sub hu.wz hu.wn
lemma Test.pq (hu : Test c u) : PeriodicY c (u.ζ-u.n) := hu.pp.lap.sub hu.pn

def diagonal (c : Params) (P : Profile) (u : Fields) (t : ℝ) (p : Index) :=
  let n := mode c (fluct c u.n) t p
  let φ := mode c (fluct c u.φ) t p
  let z := mode c (fluct c u.ζ) t p
  P.aE * (c.D*loss c u.n t p + P.cφ*c.D*‖z‖^2 +
    c.α*realPair (n-(P.cφ:ℂ)*φ) (n-φ)) +
  P.aQ*c.D*loss c (u.ζ-u.n) t p +
  P.cζ * (c.D*loss c u.ζ t p + c.α*loss c u.φ t p + c.α*realPair n z)

def diagonalForm (c : Params) (P : Profile) (u : Fields) (t : ℝ) :=
  let n := fluct c u.n
  let φ := fluct c u.φ
  let z := fluct c u.ζ
  P.aE * (c.D*projectedGrad c u.n t + P.cφ*c.D*normSq c z t +
    c.α*mean c ((n-P.cφ • φ)*(n-φ)) t) +
  P.aQ*c.D*projectedGrad c (u.ζ-u.n) t +
  P.cζ * (c.D*projectedGrad c u.ζ t + c.α*projectedGrad c u.φ t +
    c.α*mean c (n*z) t)

private lemma resistive_pair (hu : Test c u) (ht : 0 ≤ t) (a : ℝ) :
    let n := fluct c u.n
    let φ := fluct c u.φ
    HasSum (fun p => realPair (mode c n t p - (a:ℂ)*mode c φ t p)
      (mode c n t p - mode c φ t p)) (mean c ((n-a • φ)*(n-φ)) t) := by
  let n := fluct c u.n
  let φ := fluct c u.φ
  have hn := fluct_regular hu.n.cont c
  have hp := fluct_regular hu.p.cont c
  have bn := fluct_base c hu.wn ht
  have bp := fluct_base c hu.wp ht
  have h1 : baseZero (n-a • φ) t := fun y => by simp [n,φ,bn y,bp y]
  have h2 : baseZero (n-φ) t := fun y => by simp [n,φ,bn y,bp y]
  refine (regular_pair (hn.diff (hp.scale a)) (hn.diff hp) h1 h2 c ht).congr_fun fun p => ?_
  rw [regular_linear (h := n-a • φ) hn hp bn bp ht c (-a)
    (by intros; simp [n,φ,sub_eq_add_neg]) p,
    regular_linear (h := n-φ) hn hp bn bp ht c (-1)
    (by intros; simp [n,φ,sub_eq_add_neg]) p]
  simp [sub_eq_add_neg]

theorem diagonal_sum (hu : Test c u) (ht : 0 ≤ t) (h : P.Valid) :
    ∃ B ≤ diagonalForm c P u t, HasSum (diagonal c P u t) B := by
  obtain ⟨N,hN,sN⟩ := gradient_projected_sum hu.n hu.wn hu.pn ht
  obtain ⟨Q,hQ,sQ⟩ := gradient_projected_sum hu.q hu.wq hu.pq ht
  obtain ⟨Z,hZ,sZ⟩ := gradient_projected_sum hu.z hu.wz hu.pp.lap ht
  obtain ⟨V,hV,sV⟩ := gradient_projected_sum hu.p hu.wp hu.pp ht
  have hn := fluct_regular hu.n.cont c
  have hz := fluct_regular hu.z.cont c
  have snz := regular_pair hn hz (fluct_base c hu.wn ht) (fluct_base c hu.wz ht) c ht
  have sz := regular_norm_sum hz (fluct_base c hu.wz ht) c ht
  have sE := (((sN.mul_left c.D).add (sz.mul_left (P.cφ*c.D))).add
    ((resistive_pair hu ht P.cφ).mul_left c.α)).mul_left P.aE
  have sW := (((sZ.mul_left c.D).add (sV.mul_left c.α)).add (snz.mul_left c.α)).mul_left P.cζ
  refine ⟨_,?_,(sE.add (sQ.mul_left (P.aQ*c.D))).add sW⟩
  obtain ⟨hE,hQ',_,hW,_⟩ := h
  have hD := c.diff_pos
  have ha := c.coupling_nonneg
  unfold diagonalForm
  dsimp only
  gcongr

end Transport.Proofs.Master
