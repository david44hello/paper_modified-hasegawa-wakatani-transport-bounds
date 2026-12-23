/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Channel
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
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

abbrev slab := Ici (0:ℝ) ×ˢ Icc (0:ℝ) 1 ×ˢ (univ : Set ℝ)

abbrev unpack (f : Field) (p : ℝ × ℝ × ℝ) := f p.1 p.2.1 p.2.2

theorem slab_unique : UniqueDiffOn ℝ slab :=
  (uniqueDiffOn_Ici 0).prod (uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ)

variable {f g : Field} {t x : ℝ}

theorem smooth.cont (hf : smooth f) : ContinuousOn (unpack f) slab :=
  ContDiffOn.continuousOn hf

theorem smooth.slabDeriv (hf : smooth f) (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    HasFDerivWithinAt (unpack f) (fderivWithin ℝ (unpack f) slab (t,x,y)) slab (t,x,y) :=
  (ContDiffOn.differentiableOn hf (by simp) (t,x,y) ⟨ht,hx,mem_univ y⟩).hasFDerivWithinAt

theorem smooth.dx_eq (hf : smooth f) (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    dx f t x y = fderivWithin ℝ (unpack f) slab (t,x,y) (0,1,0) := by
  have h := (hasDerivAt_const x t).prodMk ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
  exact ((hf.slabDeriv ht hx y).comp_hasDerivWithinAt_of_eq x h.hasDerivWithinAt
    (fun z hz => ⟨ht,hz,mem_univ y⟩) rfl).derivWithin (uniqueDiffOn_Icc_zero_one x hx)

theorem smooth.dy_eq (hf : smooth f) (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    dy f t x y = fderivWithin ℝ (unpack f) slab (t,x,y) (0,0,1) := by
  have h := (hasDerivAt_const y t).prodMk ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
  exact ((hf.slabDeriv ht hx y).comp_hasDerivAt_of_eq y h
    (Eventually.of_forall fun z => ⟨ht,hx,mem_univ z⟩) rfl).deriv

theorem smooth.dt_eq (hf : smooth f) (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    dt f t x y = fderivWithin ℝ (unpack f) slab (t,x,y) (1,0,0) := by
  have h := (hasDerivAt_id' t).prodMk ((hasDerivAt_const t x).prodMk (hasDerivAt_const t y))
  exact ((hf.slabDeriv ht hx y).comp_hasDerivWithinAt_of_eq t h.hasDerivWithinAt
    (fun z hz => ⟨hz,hx,mem_univ y⟩) rfl).derivWithin (uniqueDiffOn_Ici 0 t ht)

theorem smooth.direction (hf : smooth f) (v : ℝ × ℝ × ℝ) :
    ContDiffOn ℝ ∞ (fun p => fderivWithin ℝ (unpack f) slab p v) slab := by
  have hd : ContDiffOn ℝ ∞ (fderivWithin ℝ (unpack f) slab) slab :=
    ContDiffOn.fderivWithin hf slab_unique (by simp)
  exact hd.clm_apply contDiffOn_const

theorem smooth.dx (hf : smooth f) : smooth (dx f) :=
  (hf.direction (0,1,0)).congr fun _ hp => hf.dx_eq hp.1 hp.2.1 _

theorem smooth.dy (hf : smooth f) : smooth (dy f) :=
  (hf.direction (0,0,1)).congr fun _ hp => hf.dy_eq hp.1 hp.2.1 _

theorem smooth.dt (hf : smooth f) : smooth (dt f) :=
  (hf.direction (1,0,0)).congr fun _ hp => hf.dt_eq hp.1 hp.2.1 _

theorem smooth.add (hf : smooth f) (hg : smooth g) : smooth (f+g) := ContDiffOn.add hf hg
theorem smooth.sub (hf : smooth f) (hg : smooth g) : smooth (f-g) := ContDiffOn.sub hf hg
theorem smooth.mul (hf : smooth f) (hg : smooth g) : smooth (f*g) := ContDiffOn.mul hf hg
theorem smooth.neg (hf : smooth f) : smooth (-f) := ContDiffOn.neg hf
theorem smooth.lap (hf : smooth f) : smooth (lap f) := hf.dx.dx.add hf.dy.dy
theorem smooth.jac (hf : smooth f) (hg : smooth g) : smooth (jac f g) :=
  (hf.dx.mul hg.dy).sub (hf.dy.mul hg.dx)

theorem smooth.hasDx (hf : smooth f) (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    HasDerivWithinAt (fun z => f t z y) (Transport.dx f t x y) (Icc 0 1) x := by
  rw [hf.dx_eq ht hx]
  have h := (hasDerivAt_const x t).prodMk ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
  exact (hf.slabDeriv ht hx y).comp_hasDerivWithinAt_of_eq x h.hasDerivWithinAt
    (fun z hz => ⟨ht,hz,mem_univ y⟩) rfl

theorem smooth.hasDy (hf : smooth f) (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    HasDerivAt (f t x) (Transport.dy f t x y) y := by
  rw [hf.dy_eq ht hx]
  have h := (hasDerivAt_const y t).prodMk ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
  exact (hf.slabDeriv ht hx y).comp_hasDerivAt_of_eq y h
    (Eventually.of_forall fun z => ⟨ht,hx,mem_univ z⟩) rfl

theorem smooth.hasDt (hf : smooth f) (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    HasDerivWithinAt (fun z => f z x y) (Transport.dt f t x y) (Ici 0) t := by
  rw [hf.dt_eq ht hx]
  have h := (hasDerivAt_id' t).prodMk ((hasDerivAt_const t x).prodMk (hasDerivAt_const t y))
  exact (hf.slabDeriv ht hx y).comp_hasDerivWithinAt_of_eq t h.hasDerivWithinAt
    (fun z hz => ⟨hz,hx,mem_univ y⟩) rfl

end Transport
