/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.InterpolationGap
import Transport.Proofs.ChannelLift
import Mathlib.Topology.Order.LiminfLimsup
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
open scoped ContDiff Topology ComplexConjugate
namespace Transport.Proofs.Interpolation
open Channel

variable {f g h : Field} {c : Params} {t : ℝ} {u : Fields} {m : ℤ} {P : Profile}

lemma low_determinant (hc : B2.At c c.G) (hg : c.G ≤ 57/20) (p : Index) (hm : p.1 ≠ 0) :
    c.G^2*signedWave c p.1^2 ≤
      (499/500:ℝ)^2*(4*dissDet c.D c.α ratio (eigen c p)) := by
  have he : |signedWave c p.1| = (p.1.natAbs:ℝ) := by
    rw [Channel.lattice,wave,hc.2.2.2.1]
    field_simp
  rw [← sq_abs (signedWave c p.1),eigen,he]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ c.drop_pos.le hg 2)
    (sq_nonneg _)).trans (determinant_margin hc p.2 _ (Int.natAbs_pos.mpr hm))

theorem low_decay (hc : B2.At c c.G) (hg : c.G ≤ 57/20) (hu : Solution c u .stressFree) :
    Decay c u ∧ Upper (c.nu (avg (flux c u))) 1 := by
  obtain ⟨_,he,hα,_⟩ := parameters hc
  have ha : 0 < c.α := by rw [hα]; norm_num
  have hr := ratio_range
  have hD := c.diff_pos
  have hρ : (499/500:ℝ) ∈ Ico (0:ℝ) 1 := by constructor <;> norm_num
  have hs : Decay c u := by
    refine decay_of_lyapunov hu (E := coupledEnergy c u ratio) (H := coupledRate c u ratio)
      (sub_pos.mpr hr.2) (γ := 2*c.D*π^2/500) (by positivity) ?_ ?_
      (fun _ ht => coupled_deriv hu he ht ratio) ?_
    · exact ((energy_cont hu).const_mul (1-ratio)).add
        ((norm_cont (smooth_disturbance hu) c).const_mul (ratio/2))
    · intro t _
      exact le_add_of_nonneg_right
        (mul_nonneg (div_nonneg hr.1.le (by norm_num)) (normSq_nonneg _ _ _))
    · intro t ht
      linarith only [nl_rate hu he ha ht hr hρ (low_determinant hc hg),
        coupled_coercive hu he ht.le hr]
  obtain ⟨h1,h2,_⟩ := global_cap c u .stressFree hu
  exact ⟨hs,h1,h2,hs.2.limsup_eq.le⟩

end Transport.Proofs.Interpolation
