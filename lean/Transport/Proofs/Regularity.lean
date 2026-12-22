/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.FieldCalculus
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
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

variable {c : Params} {u : Fields} {wall : Wall} {f g : Field} {t x : ℝ}

private theorem smooth.directional (hf : smooth f) {v : ℝ × ℝ × ℝ}
    (hg : EqOn (unpack g) (fun q => fderivWithin ℝ (unpack f) slab q v) slab)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ slab) (w : ℝ × ℝ × ℝ) :
    fderivWithin ℝ (unpack g) slab p w =
      fderivWithin ℝ (fderivWithin ℝ (unpack f) slab) slab p w v := by
  have hd : ContDiffOn ℝ ∞ (fderivWithin ℝ (unpack f) slab) slab :=
    ContDiffOn.fderivWithin hf slab_unique (by simp)
  rw [fderivWithin_congr' hg hp,
    fderivWithin_clm_apply (slab_unique _ hp) (hd.differentiableOn (by simp) _ hp)
      (differentiableWithinAt_const v)]
  simp [fderivWithin_const_apply]

private theorem smooth.commute (hf : smooth f) {g h : Field} {v w : ℝ × ℝ × ℝ}
    (hg : EqOn (unpack g) (fun q => fderivWithin ℝ (unpack f) slab q v) slab)
    (hh : EqOn (unpack h) (fun q => fderivWithin ℝ (unpack f) slab q w) slab)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ slab) :
    fderivWithin ℝ (unpack g) slab p w = fderivWithin ℝ (unpack h) slab p v := by
  rw [hf.directional hg hp, hf.directional hh hp]
  have hcl : p ∈ closure (interior slab) := by
    simpa only [slab, interior_prod_eq, interior_Ici, interior_Icc, interior_univ,
      closure_prod_eq, closure_Ioi, closure_Ioo zero_ne_one, closure_univ] using hp
  exact ((show ContDiffOn ℝ ∞ (unpack f) slab from hf) p hp).isSymmSndFDerivWithinAt
    (by simp) slab_unique hcl hp w v

theorem smooth.dxdy (hf : smooth f) (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    Transport.dx (Transport.dy f) t x y = Transport.dy (Transport.dx f) t x y := by
  rw [hf.dy.dx_eq ht hx, hf.dx.dy_eq ht hx]
  exact hf.commute (fun _ hp => hf.dy_eq hp.1 hp.2.1 _)
    (fun _ hp => hf.dx_eq hp.1 hp.2.1 _) ⟨ht,hx,mem_univ y⟩

theorem smooth.dtdx (hf : smooth f) (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    Transport.dt (Transport.dx f) t x y = Transport.dx (Transport.dt f) t x y := by
  rw [hf.dx.dt_eq ht hx, hf.dt.dx_eq ht hx]
  exact hf.commute (fun _ hp => hf.dx_eq hp.1 hp.2.1 _)
    (fun _ hp => hf.dt_eq hp.1 hp.2.1 _) ⟨ht,hx,mem_univ y⟩

theorem smooth.dtdy (hf : smooth f) (ht : 0 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    Transport.dt (Transport.dy f) t x y = Transport.dy (Transport.dt f) t x y := by
  rw [hf.dy.dt_eq ht hx, hf.dt.dy_eq ht hx]
  exact hf.commute (fun _ hp => hf.dy_eq hp.1 hp.2.1 _)
    (fun _ hp => hf.dt_eq hp.1 hp.2.1 _) ⟨ht,hx,mem_univ y⟩

def PeriodicY (c : Params) (f : Field) : Prop :=
  ∀ t ≥ 0, ∀ x ∈ Icc (0:ℝ) 1, Function.Periodic (f t x) c.Ly

def WallZero (f : Field) : Prop :=
  ∀ t ≥ 0, ∀ x ∈ ({0,1} : Set ℝ), ∀ y, f t x y = 0

theorem PeriodicY.dx (hf : PeriodicY c f) : PeriodicY c (dx f) := by
  intro t ht x hx y
  exact derivWithin_congr (fun z hz => hf t ht z hz y) (hf t ht x hx y)

theorem PeriodicY.dt (hf : PeriodicY c f) : PeriodicY c (dt f) := by
  intro t ht x hx y
  exact derivWithin_congr (fun z hz => hf z hz x hx y) (hf t ht x hx y)

theorem PeriodicY.dy (hf : PeriodicY c f) : PeriodicY c (dy f) := by
  intro t ht x hx y
  unfold Transport.dy
  rw [← deriv_comp_add_const]
  exact congrArg (fun r => deriv r y) (funext (hf t ht x hx))

theorem PeriodicY.mul (hf : PeriodicY c f) (hg : PeriodicY c g) : PeriodicY c (f*g) :=
  fun t ht x hx => (hf t ht x hx).mul (hg t ht x hx)

theorem PeriodicY.sub (hf : PeriodicY c f) (hg : PeriodicY c g) : PeriodicY c (f-g) :=
  fun t ht x hx => (hf t ht x hx).sub (hg t ht x hx)

theorem PeriodicY.lap (hf : PeriodicY c f) : PeriodicY c (lap f) :=
  fun t ht x hx => (hf.dx.dx t ht x hx).add (hf.dy.dy t ht x hx)

theorem WallZero.dy (hf : WallZero f) : WallZero (dy f) := by
  intro t ht x hx y
  unfold Transport.dy
  rw [show f t x = (fun _ => 0) from funext (hf t ht x hx)]
  simp

theorem WallZero.dt (hf : WallZero f) : WallZero (dt f) := by
  intro t ht x hx y
  have h : EqOn (fun r => f r x y) (fun _ => 0) (Ici 0) := fun r hr => hf r hr x hx y
  unfold Transport.dt
  rw [derivWithin_congr h (hf t ht x hx y)]
  simp

theorem WallZero.mul (hf : WallZero f) (g : Field) : WallZero (f*g) := by
  intro t ht x hx y
  simp [hf t ht x hx y]

theorem Solution.periodicφ (hu : Solution c u wall) : PeriodicY c u.φ :=
  fun t ht x hx => (hu.periodic t ht x hx).1
theorem Solution.periodicN (hu : Solution c u wall) : PeriodicY c u.n :=
  fun t ht x hx => (hu.periodic t ht x hx).2
theorem Solution.zeroφ (hu : Solution c u wall) : WallZero u.φ :=
  fun t ht x hx y => (hu.boundary t ht x hx y).1
theorem Solution.zeroN (hu : Solution c u wall) : WallZero u.n :=
  fun t ht x hx y => (hu.boundary t ht x hx y).2.1

end Transport
