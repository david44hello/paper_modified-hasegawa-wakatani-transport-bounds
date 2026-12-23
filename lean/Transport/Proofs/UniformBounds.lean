/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.BoundedEnergy
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Transport.Proofs.Enstrophy
import Mathlib.Analysis.Real.Pi.Bounds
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
namespace Transport.Proofs

variable {f g h : Field} {c : Params} {t : ℝ} {u : Fields}

private lemma mismatch_energy (hu : Solution c u .stressFree) (ht : 0 ≤ t) :
    normSq c (u.φ-u.n) t ≤ 4*energy c u t := by
  have hp := hu.potential_smooth
  have hn := hu.density_smooth
  have hb : normSq c u.φ t ≤ gradSq c u.φ t :=
    (le_mul_of_one_le_left (normSq_nonneg _ _ _)
      (by nlinarith [Real.pi_gt_three] : 1 ≤ π^2)).trans (poincare hp hu.zeroφ c ht)
  have h := normSq_nonneg c (u.φ+u.n) t
  rw [normSq,add_mul,mul_add,mul_add, mean_add ((hp.mul hp).add (hp.mul hn))
    ((hn.mul hp).add (hn.mul hn)) c ht,mean_add (hp.mul hp) (hp.mul hn) c ht,
    mean_add (hn.mul hp) (hn.mul hn) c ht] at h
  rw [normSq,sub_mul,mul_sub,mul_sub, mean_sub ((hp.mul hp).sub (hp.mul hn))
    ((hn.mul hp).sub (hn.mul hn)) c ht,mean_sub (hp.mul hp) (hp.mul hn) c ht,
    mean_sub (hn.mul hp) (hn.mul hn) c ht,energy]
  unfold normSq at hb ⊢
  linarith only [hb,h]

lemma force_energy (hu : Solution c u .stressFree) (ht : 0 < t) :
    normSq c (force c u) t ≤ c.α^2*(4*energy c u t) := by
  have hp := hu.potential_smooth
  have hn := hu.density_smooth
  have hr := force_smooth hu
  have he : normSq c (force c u) t = c.α*mean c ((u.φ-u.n)*force c u) t := by
    rw [sub_mul,mean_sub (hp.mul hr) (hn.mul hr) c ht.le,projection hu ht]
  refine le_trans (b := c.α^2*normSq c (u.φ-u.n) t) ?_
    (mul_le_mul_of_nonneg_left (mismatch_energy hu ht.le) (sq_nonneg _))
  rcases (normSq_nonneg c (force c u) t).eq_or_lt with h0|h0
  · rw [← h0]
    exact mul_nonneg (sq_nonneg _) (normSq_nonneg _ _ _)
  apply le_of_mul_le_mul_right _ h0
  calc
    _ = (c.α*mean c ((u.φ-u.n)*force c u) t)^2 := by rw [← he,sq]
    _ ≤ _ := by
      rw [mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mean_cs (hp.sub hn) hr c ht.le) (sq_nonneg _)

lemma enstrophy_estimate (hu : Solution c u .stressFree) (ht : 0 < t) :
    2*(mean c (u.ζ*force c u) t - c.μ*gradSq c u.ζ t) + c.μ*normSq c u.ζ t ≤
      (c.α^2*(4*energy c u t))/c.μ := by
  have hμ := c.visc_pos
  have hz : smooth u.ζ := hu.potential_smooth.lap
  have hr := force_smooth hu
  have hg : normSq c u.ζ t ≤ gradSq c u.ζ t :=
    (le_mul_of_one_le_left (normSq_nonneg _ _ _)
      (by nlinarith [Real.pi_gt_three] : 1 ≤ π^2)).trans (poincare hz (zeta_zero hu) c ht.le)
  have h := normSq_nonneg c (c.μ • u.ζ - force c u) t
  have hm := hz.smul c.μ
  rw [normSq,sub_mul,mul_sub,mul_sub,mean_sub ((hm.mul hm).sub (hm.mul hr))
    ((hr.mul hm).sub (hr.mul hr)) c ht.le,
    mean_sub (hm.mul hm) (hm.mul hr) c ht.le,mean_sub (hr.mul hm) (hr.mul hr) c ht.le,
    mul_comm (force c u) (c.μ • u.ζ)] at h
  have h₁ : (c.μ • u.ζ)*(c.μ • u.ζ) = (c.μ^2) • (u.ζ*u.ζ) := by
    funext t x y
    simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply]; ring
  have h₂ : (c.μ • u.ζ)*force c u = c.μ • (u.ζ*force c u) := by
    funext t x y
    simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply]; ring
  rw [h₁,h₂,mean_smul,mean_smul] at h
  rw [le_div_iff₀ hμ]
  have hf := force_energy hu ht
  have hh := mul_le_mul_of_nonneg_left hg (sq_nonneg c.μ)
  unfold normSq at hh hf ⊢
  linarith only [h,hf,hh]

theorem uniform_enstrophy (hu : Solution c u .stressFree) {E : ℝ}
    (hE : ∀ t ≥ 0, energy c u t ≤ E) :
    ∃ B : ℝ, ∀ t ≥ 0, normSq c u.ζ t ≤ B := by
  have hμ := c.visc_pos
  apply bounded_of_rate (b := c.α^2*(4*E)/c.μ) hμ
    (norm_cont hu.potential_smooth.lap c) (fun _ ht => enstrophy_rate hu ht)
  intro t ht
  apply (enstrophy_estimate hu ht).trans
  gcongr
  exact hE t ht.le

theorem uniform_bounds (c : Params) (u : Fields) (hu : Solution c u .stressFree) :
    ∃ M : ℝ, ∀ t ≥ 0, energy c u t ≤ M ∧ normSq c u.ζ t ≤ M := by
  obtain ⟨E,hE⟩ := uniform_energy hu
  obtain ⟨B,hB⟩ := uniform_enstrophy hu hE
  exact ⟨max E B,fun t ht => ⟨(hE t ht).trans (le_max_left _ _),
    (hB t ht).trans (le_max_right _ _)⟩⟩

end Transport.Proofs
