/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.RadialLimit
public import Transport.Proofs.ModeCoercive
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
namespace Radial
open Master Clip Channel

variable {c : Params} {u : Fields} {p : ℝ → ℝ} {t x T β γ : ℝ} {f g : Field} {m : ℤ}

variable {A r : ℝ} {D : ℕ → ℕ → ℝ}

/-- Summing this expression bounds a multiple of the flux plus the time
derivative of a nonnegative storage. -/
def bill (c : Params) (u : Fields) (A β r t : ℝ) (z : Index) :=
  (A+β*(r^2*c.G))*injection c u t z + β*transfer c u t (r^2) z -
    β*(c.D*r^2*loss c u.n t z+c.μ*‖mode c u.ζ t z‖^2)

lemma bill_sum (hu : Solution c u .stressFree) (ht : 0 < t) (hb : 0 ≤ β) (A r : ℝ) :
    ∃ S : ℝ, A*flux c u t + β*rate c u r t ≤ S ∧ HasSum (bill c u A β r t) S := by
  obtain ⟨N,hN,hn⟩ := mode_gradient hu.density_smooth hu.zeroN hu.periodicN ht.le
  have hz : HasSum (fun z => ‖mode c u.ζ t z‖^2) (normSq c u.ζ t) :=
    mode_norm hu.potential_smooth.lap (wall_base (zeta_wall hu) ht.le) c ht.le
  have hs := (((sum_injection hu ht.le).mul_left (A+β*(r^2*c.G))).add
    ((sum_transfer hu ht r).mul_left β)).sub
    ((((hn.mul_left (c.D*r^2)).add (hz.mul_left c.μ))).mul_left β)
  refine ⟨_,?_,hs⟩
  unfold rate
  linarith only [mul_le_mul_of_nonneg_left hN (by have := c.diff_pos; positivity : 0 ≤ β*c.D*r^2)]

def ModalBound (c : Params) (u : Fields) (A β r : ℝ) (D : ℕ → ℕ → ℝ) :=
  ∀ t > 0, ∀ m : ℤ, m ≠ 0 → ∀ i : ℕ, bill c u A β r t (m,i) ≤
    D m.natAbs (i+1)*‖mode c (u.ζ-u.n) t (m,i)‖^2

lemma bill_bound (hu : Solution c u .stressFree) (ht : 0 < t) (hb : 0 ≤ β)
    (hp : Weight.Admissible p) (hg : 0 ≤ γ)
    (hd : ∀ l : ℕ, 1 ≤ l → Weight.Dominates p γ (D l)) (hc : ModalBound c u A β r D) :
    A*flux c u t + β*rate c u r t ≤ γ*variance c u p t := by
  obtain ⟨S,hS,hs⟩ := bill_sum hu ht hb A r
  have hq := smooth_disturbance hu
  have hw := wall_disturbance hu
  have pq := periodic_disturbance hu
  have hsum := sum_moment hp hq.cont ht.le c
  have hx : HasSum (fun m => ∑' i, bill c u A β r t (m,i)) S :=
    hs.prod_fiberwise fun m => (hs.summable.prod_factor m).hasSum
  refine hS.trans (hasSum_le (fun m => ?_) hx (hsum.mul_left γ))
  by_cases hm : m = 0
  · apply le_trans (b := 0)
    · refine tsum_nonpos fun i => ?_
      obtain ⟨hi,hw'⟩ := anti_zonal hu ht (p := (m,i)) hm (r^2)
      have hμ := c.visc_pos
      rw [bill,hi,hw']
      simp only [loss,hm,↓reduceIte,mul_zero,zero_add,zero_sub]
      exact neg_nonpos.mpr (by positivity)
    · exact mul_nonneg hg (integral_nonneg_of_ae ((positive_ae hp).mono
        (fun x h => mul_nonneg h (sq_nonneg _))))
  have hh := (sine_limit hp hq hw pq ht.le hm).const_mul γ
  refine le_of_tendsto_of_tendsto (hs.summable.prod_factor m).hasSum.tendsto_sum_nat hh
    (Eventually.of_forall fun N => ?_)
  exact (Finset.sum_le_sum fun i _ => hc t ht m hm i).trans
    (hd m.natAbs (Int.natAbs_pos.mpr hm) N (fun i => mode c (u.ζ-u.n) t (m,i)))

end Radial
end Transport.Proofs
