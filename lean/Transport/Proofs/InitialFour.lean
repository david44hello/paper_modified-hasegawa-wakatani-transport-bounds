/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Initial
public import Transport.Proofs.InitialMode
public import Transport.Proofs.DomeFigure
public import Transport.Proofs.ApplyB2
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


namespace StartField
open Initial
variable {c : Params} {u : Fields} {x : ℝ} {f g : Field}

lemma eq_dx (h : Set.EqOn (f 0) (g 0) (Icc (0:ℝ) 1)) :
    Set.EqOn (dx f 0) (dx g 0) (Icc (0:ℝ) 1) := by
  intro x hx
  funext y
  exact derivWithin_congr (fun z hz => congrFun (h hz) y) (congrFun (h hx) y)

lemma eq_lap (h : Set.EqOn (f 0) (g 0) (Icc (0:ℝ) 1)) :
    Set.EqOn (lap f 0) (lap g 0) (Icc (0:ℝ) 1) := by
  intro x hx
  funext y
  rw [lap,lap,eq_dx (eq_dx h) hx]
  unfold dy
  rw [h hx]

lemma lap_add (hf : smooth f) (hg : smooth g) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) :
    lap (f+g) 0 x y = lap f 0 x y + lap g 0 x y := by
  have ex : dx (dx (f+g)) 0 x y = dx (dx f+dx g) 0 x y :=
    derivWithin_congr (fun _ hr => dx_add hf hg le_rfl hr y) (dx_add hf hg le_rfl hx y)
  have ey : dy (dy (f+g)) 0 x y = dy (dy f+dy g) 0 x y :=
    congrArg (fun h => deriv h y) (funext (dy_add hf hg le_rfl hx))
  rw [lap,ex,ey,dx_add hf.dx hg.dx le_rfl hx,dy_add hf.dy hg.dy le_rfl hx,lap,lap]
  ring

structure Bound (f g : Field) (B : ℝ) : Prop where
  potential : smooth f
  density : smooth g
  estimate : ∀ x ∈ Icc (0:ℝ) 1, ∀ y, |dx (lap f-g) 0 x y| ≤ B

lemma Bound.add {p q : Field} {A B : ℝ} (h : Bound f g A) (k : Bound p q B) :
    Bound (f+p) (g+q) (A+B) := by
  refine ⟨h.potential.add k.potential,h.density.add k.density,?_⟩
  intro x hx y
  have he : Set.EqOn ((lap (f+p)-(g+q)) 0) ((lap f-g+(lap p-q)) 0) (Icc 0 1) := by
    intro r hr
    funext z
    simp only [Pi.sub_apply,Pi.add_apply,lap_add h.potential k.potential hr]
    ring
  rw [eq_dx he hx,dx_add (h.potential.lap.sub h.density)
    (k.potential.lap.sub k.density) le_rfl hx]
  exact (abs_add_le _ _).trans (add_le_add (h.estimate x hx y) (k.estimate x hx y))

lemma single (j k : ℕ) (θ ψ : ℝ) :
    Bound ((1/100000:ℝ) • mode j k θ) ((1/10000:ℝ) • mode j k ψ)
      (j*π*(spectrum j k+10)/100000) :=
  ⟨wave_smooth _ _ _ _,wave_smooth _ _ _ _,fun x hx y => (initial_mode j k θ ψ x hx y).2⟩

lemma sum_four (θ ψ : Fin 4 → ℝ) :
    Bound ((1/100000:ℝ) • four θ) ((1/10000:ℝ) • four ψ) (π*(18*π^2+83)/100000) := by
  have h := (((single 1 2 (θ 0) (ψ 0)).add (single 2 2 (θ 1) (ψ 1))).add
    (single 1 3 (θ 2) (ψ 2))).add (single 2 1 (θ 3) (ψ 3))
  simp only [four,smul_add]
  convert! h using 1
  simp only [spectrum,Nat.cast_ofNat,Nat.cast_one]
  ring

end StartField
open StartField

theorem initial_four (u : Fields) (θ ψ : Fin 4 → ℝ) (h : Initial.starts u θ ψ) :
    π*(18*π^2+83)/100000 < 9/1000 ∧
    ∀ x ∈ Icc (0:ℝ) 1, ∀ y, |dx (u.ζ-u.n) 0 x y| ≤ π*(18*π^2+83)/100000 := by
  constructor
  · have hp : π^2 < 10 := by nlinarith [Real.pi_lt_d4,Real.pi_pos]
    have h1 := mul_le_mul Real.pi_lt_d4.le (show 18*π^2+83 ≤ 18*10+83 by linarith)
      (by positivity) (by norm_num)
    linarith only [h1]
  intro x hx y
  have he : Set.EqOn ((u.ζ-u.n) 0)
      ((lap ((1/100000:ℝ) • Initial.four θ) - (1/10000:ℝ) • Initial.four ψ) 0) (Icc 0 1) :=
    fun _ hr => congrArg₂ (· - ·) (eq_lap h.1 hr) (h.2 hr)
  rw [eq_dx he hx]
  exact (sum_four θ ψ).estimate x hx y

theorem initial_ray (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (hc : B1.At c (√1000)) (θ ψ : Fin 4 → ℝ) (h : Initial.starts u θ ψ) :
    9/1000 < c.G ∧ (∀ y, StrictMonoOn (fun x => u.pv c 0 x y) (Icc (0:ℝ) 1)) ∧
    ∀ t ≥ 0, ∀ x ∈ Icc (0:ℝ) 1, ∀ y, u.pv c t x y ∈ Icc (-c.G) 0 := by
  have hg : 9/1000 < c.G := by
    rw [hc.2.2.2.2,Real.lt_sqrt (by norm_num)]
    norm_num
  have hi := initial_four u θ ψ h
  exact ⟨hg,initial_pv_monotone c u hu (hc.1.trans hc.2.1.symm)
    (fun x hx y => (hi.2 x (Ioo_subset_Icc_self hx) y).trans_lt (hi.1.trans hg))⟩

theorem figure_one_percent (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (hc : B2.At c (16/5)) :
    Neutral.linear c < c.G ∧ Upper (c.nu (avg (flux c u))) (1355/1000) ∧
    100*(limsup (c.nu (avg (flux c u))) atTop - 1) ≤ 355/10 := by
  have he := hc.1.trans hc.2.1.symm
  have hd : c.D = 1/1000 := by rw [hc.2.1]; norm_num [B2]
  have hr : c.R = 10000 := by rw [Params.R,hc.2.2.1,hc.1]; norm_num [B2]
  have hg := (dome_figure_onset c he hd hc.2.2.2.1 hr).2.2.1
  obtain ⟨ha,hb,hh⟩ := benchmark_2 c u hu hc
  have h1 : limsup (c.nu (avg (flux c u))) atTop ≤ 1355/1000 :=
    hh.trans (by norm_num [B2])
  exact ⟨hg.trans_eq hc.2.2.2.2.symm,⟨ha,hb,h1⟩,by linarith only [h1]⟩

end Transport.Proofs
end
