/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.MomentTime
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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

abbrev ArrayTerm := ℝ → Index → ℝ

/-- A choice of continuous sums over the radial index, with the same
poloidal grouping valid after integrating in time. -/
def Resolves (a : ArrayTerm) (F : ℝ → ℝ) : Prop :=
  ContinuousOn F (Ici 0) ∧ ∃ M : ℤ → ℝ → ℝ,
    (∀ m, ContinuousOn (M m) (Ici 0)) ∧
    (∀ t ≥ 0, ∀ m, HasSum (fun i => a t (m,i)) (M m t)) ∧
    ∀ T > 0, HasSum (fun m => avg (M m) T) (avg F T)

variable {a b : ArrayTerm} {F G : ℝ → ℝ}

lemma Resolves.add (ha : Resolves a F) (hb : Resolves b G) :
    Resolves (fun t z => a t z + b t z) (fun t => F t + G t) := by
  obtain ⟨hf,M,hM,hm,hs⟩ := ha
  obtain ⟨hg,N,hN,hn,hr⟩ := hb
  refine ⟨hf.add hg,fun m t => M m t + N m t,fun m => (hM m).add (hN m),
    fun t ht m => (hm t ht m).add (hn t ht m),fun T hT => ?_⟩
  rw [avg_add hf hg hT]
  exact ((hs T hT).add (hr T hT)).congr_fun fun m => avg_add (hM m) (hN m) hT

lemma Resolves.sub (ha : Resolves a F) (hb : Resolves b G) :
    Resolves (fun t z => a t z - b t z) (fun t => F t - G t) := by
  obtain ⟨hf,M,hM,hm,hs⟩ := ha
  obtain ⟨hg,N,hN,hn,hr⟩ := hb
  refine ⟨hf.sub hg,fun m t => M m t - N m t,fun m => (hM m).sub (hN m),
    fun t ht m => (hm t ht m).sub (hn t ht m),fun T hT => ?_⟩
  rw [avg_sub hf hg hT]
  exact ((hs T hT).sub (hr T hT)).congr_fun fun m => avg_sub (hM m) (hN m) hT

lemma Resolves.scale (ha : Resolves a F) (r : ℝ) :
    Resolves (fun t z => r*a t z) (fun t => r*F t) := by
  obtain ⟨hf,M,hM,hm,hs⟩ := ha
  refine ⟨hf.const_mul _,fun m t => r*M m t,fun m => (hM m).const_mul _,
    fun t ht m => (hm t ht m).mul_left r,fun T hT => ?_⟩
  rw [avg_mul]
  exact ((hs T hT).mul_left r).congr_fun fun m => avg_mul _ _ _

lemma avg_eq (h : ∀ t ≥ 0, F t = G t) (hT : 0 < T) : avg F T = avg G T := by
  unfold avg
  congr 1
  exact intervalIntegral.integral_congr_Ioo_of_le hT.le fun _ ht => h _ ht.1.le

lemma Resolves.congr (ha : Resolves a F) (he : ∀ t ≥ 0, ∀ z, b t z = a t z)
    (hg : ∀ t ≥ 0, G t = F t) : Resolves b G := by
  obtain ⟨hf,M,hM,hm,hs⟩ := ha
  refine ⟨hf.congr hg,M,hM,fun t ht m => (hm t ht m).congr_fun (fun i => he t ht (m,i)),
    fun T hT => ?_⟩
  rw [avg_eq hg hT]
  exact hs T hT

lemma nonnegative_series (hf : ContinuousOn F (Ici 0)) (M : ℤ → ℝ → ℝ)
    (hc : ∀ m, ContinuousOn (M m) (Ici 0))
    (hn : ∀ m t, 0 ≤ M m t)
    (hr : ∀ t ≥ 0, ∀ m, HasSum (fun i => a t (m,i)) (M m t))
    (hs : ∀ t ≥ 0, HasSum (a t) (F t)) : Resolves a F := by
  refine ⟨hf,M,hc,hr,fun T hT => ?_⟩
  let μ := volume.restrict (Ioc 0 T)
  have ho : ∀ᵐ t ∂μ, HasSum (fun m => M m t) (F t) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
      (hs t ht.1.le).prod_fiberwise (hr t ht.1.le)
  have hi : Integrable (fun t => ∑' m, M m t) μ :=
    (time_int hf hT).1.congr (ho.mono fun _ h => h.tsum_eq.symm)
  have h := hasSum_integral_of_dominated_convergence (μ := μ) (F := M) M
    (fun m => (time_int (hc m) hT).1.aestronglyMeasurable)
    (fun m => Eventually.of_forall fun t => (Real.norm_of_nonneg (hn m t)).le)
    (ho.mono fun _ h => h.summable) hi ho
  simp only [avg,intervalIntegral.integral_of_le hT.le]
  exact h.div_const T

end ModalTime
end Transport.Proofs
end
