/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Poloidal
import Mathlib.Topology.Piecewise
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped ContDiff Topology
namespace Transport.Proofs.Channel

variable {f g : ℝ → ℂ} {σ : ℂ}

def reflect (σ : ℂ) (f : ℝ → ℂ) (x : ℝ) := if x < 0 then σ * f (-x) else f x

lemma reflect_cont (hf : ContinuousOn f (Icc 0 1)) (h0 : σ*f 0 = f 0) :
    ContinuousOn (reflect σ f) (Icc (-1) 1) := by
  apply ContinuousOn.if
  · change ∀ a ∈ Icc (-1:ℝ) 1 ∩ frontier (Iio 0), σ*f (-a) = f a
    simp [h0]
  · change ContinuousOn _ (Icc (-1:ℝ) 1 ∩ closure (Iio 0))
    rw [closure_Iio]
    apply continuousOn_const.mul
    refine hf.comp (continuous_neg.continuousOn) ?_
    intro x hx
    exact ⟨neg_nonneg.mpr hx.2, neg_le.mpr hx.1.1⟩
  · rw [show {a : ℝ | ¬a < 0} = Ici (0:ℝ) by ext; simp, isClosed_Ici.closure_eq]
    exact hf.mono (fun x hx => ⟨hx.2,hx.1.2⟩)

private lemma right_zero (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f (g x) x) :
    HasDerivWithinAt f (g 0) (Ioi 0) 0 := by
  have h : Ioo (0:ℝ) 1 ∈ 𝓝[>] (0:ℝ) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)]
      with x h1 h2 using ⟨h1,h2⟩
  have hd' : DifferentiableOn ℝ f (Ioo 0 1) := fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  have ht : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
    (hg 0 ⟨le_rfl,zero_le_one⟩).mono_of_mem_nhdsWithin
      (mem_of_superset h Ioo_subset_Icc_self)
  exact (hasDerivWithinAt_Ici_of_tendsto_deriv hd'
    ((hf 0 ⟨le_rfl,zero_le_one⟩).mono Ioo_subset_Icc_self) h
    (ht.congr' ((eventually_mem_set.mpr h).mono fun x hx => (hd x hx).deriv.symm))).mono
      Ioi_subset_Ici_self

lemma reflect_deriv (σ : ℂ) (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f (g x) x) :
    ∀ x ∈ Ioo (-1:ℝ) 1,
      HasDerivWithinAt (reflect σ f) (reflect (-σ) g x) (Ioi x) x := by
  intro x hx
  rcases lt_trichotomy x 0 with h | h | h
  · have hnx : -x ∈ Ioo (0:ℝ) 1 := ⟨neg_pos.mpr h,neg_lt.mpr hx.1⟩
    have h' := ((hd (-x) hnx).scomp x (hasDerivAt_id' x).neg).const_mul σ
    have hh : HasDerivAt (fun a => σ*f (-a)) (-σ * g (-x)) x := by
      simpa [Function.comp_def] using! h'
    rw [show reflect (-σ) g x = -σ * g (-x) by simp [reflect,h]]
    exact (hh.congr_of_eventuallyEq (by
      filter_upwards [Iio_mem_nhds h] with z hz using by simp [reflect,show z < 0 from hz])).hasDerivWithinAt
  · subst x
    rw [show reflect (-σ) g 0 = g 0 by simp [reflect]]
    exact (right_zero hf hg hd).congr (fun z hz => by simp [reflect,show ¬z < 0 from not_lt_of_ge (le_of_lt hz)])
      (by simp [reflect])
  · rw [show reflect (-σ) g x = g x by simp [reflect,h.not_gt]]
    exact ((hd x ⟨h,hx.2⟩).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds h] with z hz using by simp [reflect,show ¬z < 0 from not_lt_of_ge (le_of_lt hz)])).hasDerivWithinAt

def reflectCoef (σ : ℂ) (f : ℝ → ℂ) (m : ℤ) :=
  fourierCoeffOn (show (-1:ℝ) < 1 from (neg_lt_self zero_lt_one)) (reflect σ f) m

theorem reflectCoef_deriv (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (h0 : σ*f 0 = f 0) (h1 : σ*f 1 = f 1) (h0' : -σ*g 0 = g 0)
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f (g x) x) {n : ℤ} (hn : n ≠ 0) :
    reflectCoef (-σ) g n = ((π:ℂ)*n*Complex.I)*reflectCoef σ f n := by
  have he := coeff_deriv (neg_lt_self zero_lt_one) (reflect_cont hf h0) (reflect_cont hg h0')
    (by simp [reflect,h1]) (reflect_deriv σ hf hg hd) hn
  unfold reflectCoef
  rw [he]
  push_cast
  ring

end Transport.Proofs.Channel
