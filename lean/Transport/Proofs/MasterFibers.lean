/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.MasterWeighted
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

def radialSeq (c : Params) (f : Field) (t : ℝ) (m : ℤ) (i : ℕ) := mode c f t (m,i)

lemma seq_fluct (hf : smooth f) (pf : PeriodicY c f) (ht : 0 ≤ t) (hm : m ≠ 0) :
    radialSeq c (fluct c f) t m = radialSeq c f t m := by
  funext i
  simp [radialSeq,fluct_mode hf pf ht,hm]

lemma projected_cutoff (hf : smooth f) (pf : PeriodicY c f) (wf : WallZero f)
    (ht : 0 ≤ t) (hm : m ≠ 0) {a : Harmonics} (ha : harmonicsValid a)
    {w : ℝ → ℝ} (b d : ℝ) (he : ∀ x, w x = b + d*cosSeries a x) :
    Approximates (weightedCutoff a b d (radialSeq c f t m))
      (radialSeq c (radialWeight w (fluct c f)) t m) := by
  refine ⟨cutoff_bound a b d (radial_summable hf wf c ht m),fun i => ?_⟩
  rw [← seq_fluct hf pf ht hm]
  exact radial_limit (fluct_regular hf.cont c) (fluct_base c wf ht) ht c ha b d he m i

def weightTerm (P : Profile) (v : ℕ → ℂ) (N i : ℕ) :=
  realPair (weightedCutoff P.p 1 1 v N i) (v i)

def mixedTerm (c : Params) (P : Profile) (v w y : ℕ → ℂ) (N i : ℕ) :=
  realPair (weightedCutoff P.a (-P.aE*c.G+P.lam/2) P.aE v N i +
    weightedCutoff P.b (P.aQ*c.G) P.aQ w N i) (-y i)

lemma weight_limit (hu : Test c u) (h : P.Valid) (ht : 0 ≤ t) (hm : m ≠ 0) :
    Tendsto (fun N => ∑ i ∈ Finset.range N, weightTerm P (radialSeq c (u.ζ-u.n) t m) N i)
      atTop (𝓝 (∑' i, varianceMode c P u t (m,i))) := by
  obtain ⟨_,_,_,_,_,_,_,hp,_⟩ := h
  have ha := projected_cutoff hu.q hu.pq hu.wq ht hm hp (w := P.weight)
    1 1 (fun _ => by simp [Profile.weight])
  have he (i : ℕ) : varianceMode c P u t (m,i) =
      realPair (mode c (radialWeight P.weight (fluct c (u.ζ-u.n))) t (m,i))
        (mode c (u.ζ-u.n) t (m,i)) := by
    simp [varianceMode,fluct_mode hu.q hu.pq ht,hm]
  simp_rw [he]
  exact ha.pair (radial_summable hu.q hu.wq c ht m)

lemma mix_limit (hu : Test c u) (h : P.Valid) (ht : 0 ≤ t) (hm : m ≠ 0) :
    Tendsto (fun N => ∑ i ∈ Finset.range N,
      mixedTerm c P (radialSeq c u.n t m) (radialSeq c (u.ζ-u.n) t m)
        (radialSeq c (dy u.φ) t m) N i) atTop (𝓝 (∑' i, mixedMode c P u t (m,i))) := by
  obtain ⟨_,_,_,_,_,ha,hb,_,_⟩ := h
  have hU := projected_cutoff hu.n hu.pn hu.wn ht hm ha (w := densityWeight c P)
    (-P.aE*c.G+P.lam/2) P.aE (fun _ => by unfold densityWeight Profile.densitySlope; ring)
  have hV := projected_cutoff hu.q hu.pq hu.wq ht hm hb (w := pvWeight c P)
    (P.aQ*c.G) P.aQ (fun _ => by unfold pvWeight Profile.pvSlope; ring)
  have hy : Summable (fun i => ‖-mode c (dy u.φ) t (m,i)‖) := by
    simpa only [norm_neg] using! radial_summable hu.p.dy hu.wp.dy c ht m
  exact (hU.add hV).pair (w := fun i => -mode c (dy u.φ) t (m,i)) hy

end Transport.Proofs.Master
