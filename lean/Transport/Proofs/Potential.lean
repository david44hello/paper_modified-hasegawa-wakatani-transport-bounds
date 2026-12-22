/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.FieldCalculus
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
namespace Transport

namespace Proofs
variable {f g : Field} {t x : ℝ}

theorem dx_add (hf : smooth f) (hg : smooth g) (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    dx (f+g) t x y = dx f t x y + dx g t x y :=
  ((hf.hasDx ht hx y).add (hg.hasDx ht hx y)).derivWithin (uniqueDiffOn_Icc_zero_one x hx)

theorem dx_sub (hf : smooth f) (hg : smooth g) (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    dx (f-g) t x y = dx f t x y - dx g t x y :=
  ((hf.hasDx ht hx y).sub (hg.hasDx ht hx y)).derivWithin (uniqueDiffOn_Icc_zero_one x hx)

theorem dx_mul (hf : smooth f) (hg : smooth g) (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    dx (f*g) t x y = dx f t x y * g t x y + f t x y * dx g t x y :=
  ((hf.hasDx ht hx y).mul (hg.hasDx ht hx y)).derivWithin (uniqueDiffOn_Icc_zero_one x hx)

theorem dy_add (hf : smooth f) (hg : smooth g) (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    dy (f+g) t x y = dy f t x y + dy g t x y :=
  ((hf.hasDy ht hx y).add (hg.hasDy ht hx y)).deriv

theorem dy_sub (hf : smooth f) (hg : smooth g) (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    dy (f-g) t x y = dy f t x y - dy g t x y :=
  ((hf.hasDy ht hx y).sub (hg.hasDy ht hx y)).deriv

theorem dy_mul (hf : smooth f) (hg : smooth g) (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    dy (f*g) t x y = dy f t x y * g t x y + f t x y * dy g t x y :=
  ((hf.hasDy ht hx y).mul (hg.hasDy ht hx y)).deriv

theorem dt_add (hf : smooth f) (hg : smooth g) (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    dt (f+g) t x y = dt f t x y + dt g t x y :=
  ((hf.hasDt ht hx y).add (hg.hasDt ht hx y)).derivWithin (uniqueDiffOn_Ici 0 t ht)

theorem dt_sub (hf : smooth f) (hg : smooth g) (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    dt (f-g) t x y = dt f t x y - dt g t x y :=
  ((hf.hasDt ht hx y).sub (hg.hasDt ht hx y)).derivWithin (uniqueDiffOn_Ici 0 t ht)

theorem dt_mul (hf : smooth f) (hg : smooth g) (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    dt (f*g) t x y = dt f t x y * g t x y + f t x y * dt g t x y :=
  ((hf.hasDt ht hx y).mul (hg.hasDt ht hx y)).derivWithin (uniqueDiffOn_Ici 0 t ht)

theorem lap_sub (hf : smooth f) (hg : smooth g) (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    lap (f-g) t x y = lap f t x y - lap g t x y := by
  have ex : dx (dx (f-g)) t x y = dx (dx f-dx g) t x y := by
    exact derivWithin_congr (fun z hz => dx_sub hf hg ht hz y) (dx_sub hf hg ht hx y)
  have ey : dy (dy (f-g)) t x y = dy (dy f-dy g) t x y := by
    exact congrArg (fun h => deriv h y) (funext (dy_sub hf hg ht hx))
  rw [lap, ex, ey, dx_sub hf.dx hg.dx ht hx, dy_sub hf.dy hg.dy ht hx, lap, lap]
  ring

def base (c : Params) : Field := fun _ x _ => c.G*(1-x)

theorem base_smooth (c : Params) : smooth (base c) := by
  unfold smooth base
  fun_prop

theorem base_dx (c : Params) (t : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    dx (base c) t x y = -c.G := by
  have h := (((hasDerivAt_id' x).const_sub 1).const_mul c.G).hasDerivWithinAt
    (s := Icc 0 1)
  simpa using! h.derivWithin (uniqueDiffOn_Icc_zero_one x hx)

theorem base_lap (c : Params) (t : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    lap (base c) t x y = 0 := by
  have h : dx (dx (base c)) t x y = derivWithin (fun _ => -c.G) (Icc (0:ℝ) 1) x :=
    derivWithin_congr (fun z hz => base_dx c t hz y) (base_dx c t hx y)
  rw [lap,h]
  unfold dy base
  simp

theorem pv_smooth {c : Params} {u : Fields} {wall : Wall} (hu : Solution c u wall) :
    smooth (u.pv c) :=
  (hu.potential_smooth.lap.sub ((base_smooth c).add hu.density_smooth))

theorem pv_equation (c : Params) (u : Fields) (hu : Solution c u .stressFree) :
    ∀ t > 0, ∀ x ∈ Ioo (0:ℝ) 1, ∀ y,
      dt (u.pv c) t x y + jac u.φ (u.pv c) t x y =
        c.μ * lap (u.pv c) t x y + (c.μ-c.D) * lap u.n t x y := by
  intro t ht x hx y
  have hxc := Ioo_subset_Icc_self hx
  have hf : smooth u.ζ := hu.potential_smooth.lap
  have hg := hu.density_smooth
  have hb := base_smooth c
  have hid : u.pv c = (u.ζ - u.n) - base c := by
    change u.ζ - (base c + u.n) = _
    rw [add_comm, ← sub_sub]
  rw [hid, dt_sub (hf.sub hg) hb ht.le hxc, dt_sub hf hg ht.le hxc,
    lap_sub (hf.sub hg) hb ht.le hxc, lap_sub hf hg ht.le hxc, base_lap c t hxc]
  have hv := hu.vorticity t ht x hx y
  have hn := hu.density t ht x hx y
  unfold jac at *
  rw [dx_sub (hf.sub hg) hb ht.le hxc, dy_sub (hf.sub hg) hb ht.le hxc,
    dx_sub hf hg ht.le hxc, dy_sub hf hg ht.le hxc, base_dx c t hxc]
  have hdt : dt (base c) t x y = 0 := by simp [dt,base]
  have hdy : dy (base c) t x y = 0 := by unfold dy base; simp
  rw [hdt,hdy]
  linarith

end Proofs
end Transport
