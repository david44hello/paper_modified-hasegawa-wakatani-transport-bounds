/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ModalGradient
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
namespace FourierForm
open Master Channel
open scoped ComplexConjugate

variable {c : Params} {u : Fields} {P : Profile} {t x T β γ : ℝ} {f g : Field} {m : ℤ}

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

theorem diagonal_exact (hu : Test c u) (ht : 0 ≤ t) (P : Profile) :
    HasSum (Master.diagonal c P u t) (diagonalForm c P u t) := by
  have sN := gradient_exact hu.n hu.wn hu.pn ht
  have sQ := gradient_exact hu.q hu.wq hu.pq ht
  have sZ := gradient_exact hu.z hu.wz hu.pp.lap ht
  have sV := gradient_exact hu.p hu.wp hu.pp ht
  have hn := fluct_regular hu.n.cont c
  have hz := fluct_regular hu.z.cont c
  have snz := regular_pair hn hz (fluct_base c hu.wn ht) (fluct_base c hu.wz ht) c ht
  have sz := regular_norm_sum hz (fluct_base c hu.wz ht) c ht
  have sE := (((sN.mul_left c.D).add (sz.mul_left (P.cφ*c.D))).add
    ((resistive_pair hu ht P.cφ).mul_left c.α)).mul_left P.aE
  have sW := (((sZ.mul_left c.D).add (sV.mul_left c.α)).add (snz.mul_left c.α)).mul_left P.cζ
  exact (sE.add (sQ.mul_left (P.aQ*c.D))).add sW

theorem signed_sum (hu : Test c u) (ht : 0 ≤ t) (P : Profile) :
    HasSum (fiber c P u t) (P.form c u t) := by
  have group {F : ℤ × ℕ → ℝ} {z : ℝ} (h : HasSum F z) :
      HasSum (fun m => ∑' i, F (m,i)) z :=
    h.prod_fiberwise fun m => (h.summable.prod_factor m).hasSum
  have hd := group (diagonal_exact hu ht P)
  have hv := group (variance_sum hu ht P)
  have hw := group (mixed_sum hu ht P)
  exact (hd.add (hv.mul_left P.γ)).add (hw.mul_left 2)

theorem block_limit (hu : Test c u) (h : P.Valid) (ht : 0 ≤ t) (hm : m ≠ 0) :
    Tendsto (fun N => P.block c (signedWave c m) N
      (radialSeq c u.n t m) (radialSeq c (u.ζ-u.n) t m))
      atTop (𝓝 (fiber c P u t m)) := by
  have hd := ((diagonal_exact hu ht P).summable.prod_factor m).hasSum.tendsto_sum_nat
  have hlim := (hd.add ((weight_limit hu h ht hm).const_mul P.γ)).add
    ((mix_limit hu h ht hm).const_mul 2)
  exact hlim.congr' (Eventually.of_forall fun N => (block_expansion hu ht hm P N).symm)

end FourierForm
end Transport.Proofs
