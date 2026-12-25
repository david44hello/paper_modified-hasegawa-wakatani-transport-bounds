/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Green
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
noncomputable section
open Set
namespace Transport.Proofs

theorem mixed_product {c : Params} {f : Field} {t : ℝ} (hf : smooth f)
    (hp : PeriodicY c f) (hw : WallZero f) (ht : 0 ≤ t) :
    mean c (dx (dx f)*dy (dy f)) t = normSq c (dx (dy f)) t := by
  let X := dx (dx f)
  let Y := dy (dy f)
  let B := dx (dy f)
  have hy : smooth Y := hf.dy.dy
  have h : mean c (X*Y) t = normSq c B t := by
    have h1 := parts_x hf.dx hy (by rw [mul_comm]; exact hw.dy.dy.mul _) c ht
    have h2 := parts_y hf.dx hf.dy.dx hp.dx hp.dy.dx ht
    have e1 : mean c (dx f * dx Y) t = mean c (dx f * dy B) t :=
      mean_congr c fun x hx' y => by
        simp only [Pi.mul_apply, Y, B, hf.dy.dxdy ht (Ioo_subset_Icc_self hx')]
    have e2 : mean c (dy (dx f) * B) t = normSq c B t :=
      mean_congr c fun x hx' y => by
        simp only [B, Pi.mul_apply, hf.dxdy ht (Ioo_subset_Icc_self hx')]
    change mean c (X*Y) t + mean c (dx f*dx Y) t = 0 at h1
    rw [e1] at h1
    change mean c (dy (dx f)*B) t + mean c (dx f * dy B) t = 0 at h2
    linarith only [h1,h2,e2]
  exact h

/-- The mixed partial controls the radial derivative of the normal velocity.
Only Dirichlet potential and periodicity are needed. -/
theorem mixed_partial {c : Params} {f : Field} {t : ℝ} (hf : smooth f)
    (hp : PeriodicY c f) (hw : WallZero f) (ht : 0 ≤ t) :
    4 * normSq c (dx (dy f)) t ≤ normSq c (lap f) t := by
  let X := dx (dx f)
  let Y := dy (dy f)
  have hx : smooth X := hf.dx.dx
  have hy : smooth Y := hf.dy.dy
  have ident : normSq c (lap f) t = normSq c (X-Y) t + 4 * mean c (X*Y) t := by
    have hab := hx.sub hy
    rw [normSq, normSq, ← mean_smul,
      ← mean_add (hab.mul hab) ((hx.mul hy).smul 4) c ht]
    apply mean_congr
    intro x _ y
    simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,X,Y,lap]
    ring
  rw [ident,show mean c (X*Y) t = _ from mixed_product hf hp hw ht]
  exact le_add_of_nonneg_left (normSq_nonneg _ _ _)

end Transport.Proofs
end
