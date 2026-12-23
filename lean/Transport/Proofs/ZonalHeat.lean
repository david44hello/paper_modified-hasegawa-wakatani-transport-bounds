/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.InitialMode
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FunProp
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


namespace ZonalExample

def heat (d a : ℝ) : Field :=
  fun t x _ => a*Real.exp (-d*π^2*t)*Real.sin (π*x)

def pair (c : Params) (a : ℝ) : Fields :=
  ⟨heat c.μ (-a/π^2),heat c.D a⟩

lemma heat_smooth (d a : ℝ) : smooth (heat d a) := by
  unfold smooth heat
  fun_prop

lemma heat_y (d a : ℝ) : dy (heat d a) = 0 := by
  funext t x y
  unfold dy heat
  exact deriv_const _ _

lemma lap_congr {f g : Field} {t x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (he : ∀ u ∈ Icc (0:ℝ) 1, f t u = g t u) (y : ℝ) :
    lap f t x y = lap g t x y := by
  have e (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : dx f t u y = dx g t u y :=
    derivWithin_congr (fun z hz => congrFun (he z hz) y) (congrFun (he u hu) y)
  have hd : dx (dx f) t x y = dx (dx g) t x y :=
    derivWithin_congr e (e x hx)
  rw [lap,lap,hd]
  unfold dy
  rw [he x hx]

lemma heat_lap (d a t : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    lap (heat d a) t x y = -π^2 * heat d a t x y := by
  let b := a*Real.exp (-d*π^2*t)
  have h (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      dx (heat d a) t r y = b*(Real.cos (π*r)*π) :=
    (((hasDerivAt_id' r).const_mul π).sin.const_mul b).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc_zero_one r hr) |>.trans (by ring)
  have h2 := ((((hasDerivAt_id' x).const_mul π).cos.mul_const π).const_mul b
    ).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one x hx)
  have hh : dx (dx (heat d a)) t x y = _ := (derivWithin_congr h (h x hx)).trans h2
  rw [lap,hh,heat_y]
  simp [dy,heat,b]
  ring

lemma heat_eq (d a : ℝ) {t x : ℝ} (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    dt (heat d a) t x y = d*lap (heat d a) t x y := by
  rw [heat_lap d a t hx]
  have hd := ((((hasDerivAt_id' t).const_mul (-d*π^2)).exp.const_mul a).mul_const
    (Real.sin (π*x))).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
  exact hd.trans (by unfold heat; ring)

lemma vorticity (c : Params) (a t : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (pair c a).ζ t x = heat c.μ a t x := by
  funext y
  rw [Fields.ζ,pair,heat_lap _ _ t hx]
  unfold heat
  field_simp

end ZonalExample

end Transport.Proofs
end
