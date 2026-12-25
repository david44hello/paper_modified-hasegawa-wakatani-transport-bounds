/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ExcursionStorage
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace Transport.Proofs
open MeasureTheory


namespace Truncation
variable {c : Params} {u : Fields} {t : ℝ} {f g : Field} {F G : ℕ → Field}

open Master Overshoot Excursions

lemma pair_equation (hu : Solution c u .stressFree) (hf : Regular f) (ht : 0 < t)
    (ha : mean c (jac u.φ (u.pv c)*f) t = 0) :
    mean c (f*dt (u.pv c)) t = c.μ*mean c (f*lap (u.pv c)) t +
      (c.μ-c.D)*mean c (f*lap u.n) t := by
  have hq := pv_smooth hu
  have hj : Regular (jac u.φ (u.pv c)) := (hu.potential_smooth.jac hq).cont
  have he : mean c (f*dt (u.pv c) + jac u.φ (u.pv c)*f) t =
      mean c (c.μ • (f*lap (u.pv c)) + (c.μ-c.D) • (f*lap u.n)) t := by
    apply mean_congr
    intro x hx y
    have h := congrArg (f t x y * ·) (pv_equation c u hu t ht x hx y)
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
    linarith only [h]
  rwa [regular_add (hf.prod hq.dt.cont) (hj.prod hf) c ht.le,ha,add_zero,
    regular_add ((hf.prod hq.lap.cont).scale _) ((hf.prod hu.density_smooth.lap.cont).scale _)
      c ht.le,mean_smul,mean_smul] at he

lemma rate_upper (hu : Solution c u .stressFree) (ht : 0 < t) :
    HasDerivAt (fun s => normSq c (Lifted.above c u) s/2)
      (-c.μ*loss c u upperPart t + (c.μ-c.D)*mean c (Lifted.above c u * lap u.n) t) t := by
  have hd := rate_pos (pv_smooth hu) c ht
  change HasDerivAt _ (mean c (Lifted.above c u * dt (u.pv c)) t) _ at hd
  rw [pair_equation hu (above_reg hu) ht (excursion_tests c u hu t ht.le).1,
    upper_loss hu ht.le,mul_neg,← neg_mul] at hd
  exact hd

lemma rate_lower (hu : Solution c u .stressFree) (ht : 0 < t) :
    HasDerivAt (fun s => normSq c (Lifted.below c u) s/2)
      (-c.μ*loss c u lowerPart t - (c.μ-c.D)*mean c (Lifted.below c u * lap u.n) t) t := by
  have hd := rate_pos (mirror_reg hu) c ht
  have hs : smooth (flat (-c.G)) := contDiffOn_const
  have hz : dt (flat (-c.G)) = 0 := by funext s r a; simp [flat,dt]
  have he : mean c (pos (mirror c u) * dt (mirror c u)) t =
      -mean c (Lifted.below c u * dt (u.pv c)) t := by
    rw [← mean_neg]
    apply mean_congr
    intro x hx y
    change Lifted.below c u t x y * dt (flat (-c.G)-u.pv c) t x y =
      -(Lifted.below c u t x y * dt (u.pv c) t x y)
    rw [dt_sub hs (pv_smooth hu) ht.le (Ioo_subset_Icc_self hx),hz]
    simp
  rw [he,pair_equation hu (below_reg hu) ht (excursion_tests c u hu t ht.le).2.1,
    lower_loss hu ht.le] at hd
  convert! hd using 1
  ring

end Truncation

open Truncation

theorem excursion_rates (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => normSq c (Lifted.above c u) s/2)
      (-c.D*Excursions.loss c u Excursions.upperPart t) t ∧
    HasDerivAt (fun s => normSq c (Lifted.below c u) s/2)
      (-c.D*Excursions.loss c u Excursions.lowerPart t) t := by
  have ha := rate_upper hu ht
  have hb := rate_lower hu ht
  rw [he,sub_self,zero_mul,add_zero] at ha
  rw [he,sub_self,zero_mul,sub_zero] at hb
  exact ⟨ha,hb⟩

end Transport.Proofs
end
