/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.DirichletEnergy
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
namespace Shifted
open SkewFlux Dirichlet
open scoped ComplexConjugate

variable {c : Params} {u : Fields} {p : ℝ → ℝ} {t x T β γ : ℝ} {f g : Field} {m : ℤ}

variable {D : Field → Field} {f' g' : Field}

structure Differential (D : Field → Field) : Prop where
  regular : ∀ {f}, smooth f → smooth (D f)
  sub : ∀ {f g}, smooth f → smooth g → ∀ x ∈ Icc (0:ℝ) 1, ∀ y,
    D (f-g) 0 x y = D f 0 x y - D g 0 x y

lemma identity : Differential id := ⟨fun h => h,by intros; rfl⟩

lemma Differential.radial (hd : Differential D) : Differential (fun f => dx (D f)) := by
  refine ⟨fun h => (hd.regular h).dx,?_⟩
  intro f g hf hg x hx y
  have he : dx (D (f-g)) 0 x y = dx (D f-D g) 0 x y :=
    derivWithin_congr (fun r hr => hd.sub hf hg r hr y) (hd.sub hf hg x hx y)
  exact he.trans (dx_sub (hd.regular hf) (hd.regular hg) le_rfl hx y)

lemma Differential.around (hd : Differential D) : Differential (fun f => dy (D f)) := by
  refine ⟨fun h => (hd.regular h).dy,?_⟩
  intro f g hf hg x hx y
  have he : dy (D (f-g)) 0 x y = dy (D f-D g) 0 x y :=
    congrArg (fun h => deriv h y) (funext (hd.sub hf hg x hx))
  exact he.trans (dy_sub (hd.regular hf) (hd.regular hg) le_rfl hx y)

def shift (f : Field) := f - lap f

lemma diff_shift : Differential shift := by
  refine ⟨fun h => h.sub h.lap,?_⟩
  intro f g hf hg x hx y
  simp only [shift,Pi.sub_apply,lap_sub hf hg le_rfl hx]
  ring

lemma core_diff (hf : SmoothZero c f) (hg : SmoothZero c g) : SmoothZero c (f-g) :=
  ⟨hf.1.sub hg.1,PeriodicY.sub hf.2.1 hg.2.1,Channel.wall_sub hf.2.2 hg.2.2⟩

lemma in_cell (c : Params) : ∀ᵐ p ∂measure c, p.1 ∈ Icc (0:ℝ) 1 := by
  unfold SkewFlux.measure
  exact (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono fun _ h =>
    Ioc_subset_Icc_self h.1

lemma embed_sub (c : Params) (hd : Differential D) (hf : smooth f) (hg : smooth g)
    (hf' : smooth f') (hg' : smooth g') :
    embed c (hd.regular hf) (hd.regular hg) - embed c (hd.regular hf') (hd.regular hg') =
      embed c (hd.regular (hf.sub hf')) (hd.regular (hg.sub hg')) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (embed c (hd.regular hf) (hd.regular hg))
    (embed c (hd.regular hf') (hd.regular hg')),embed_ae c (hd.regular hf) (hd.regular hg),
    embed_ae c (hd.regular hf') (hd.regular hg'),embed_ae c (hd.regular (hf.sub hf'))
      (hd.regular (hg.sub hg')),in_cell c] with p hs h1 h2 h3 hx
  rw [hs,Pi.sub_apply,h1,h2,h3]
  simp only [sectionValue,hd.sub hf hf' _ hx,hd.sub hg hg' _ hx,Complex.ofReal_sub]
  ring

lemma embed_shift (c : Params) (hf : smooth f) (hg : smooth g) :
    embed c (diff_shift.regular hf) (diff_shift.regular hg) =
      embed c hf hg - embed c hf.dx.dx hg.dx.dx - embed c hf.dy.dy hg.dy.dy := by
  apply Lp.ext
  filter_upwards [embed_ae c (diff_shift.regular hf) (diff_shift.regular hg),
    Lp.coeFn_sub (embed c hf hg - embed c hf.dx.dx hg.dx.dx) (embed c hf.dy.dy hg.dy.dy),
    Lp.coeFn_sub (embed c hf hg) (embed c hf.dx.dx hg.dx.dx),
    embed_ae c hf hg,embed_ae c hf.dx.dx hg.dx.dx,embed_ae c hf.dy.dy hg.dy.dy]
    with p h h1 h2 h3 h4 h5
  rw [h,h1,Pi.sub_apply,h2,Pi.sub_apply,h3,h4,h5]
  simp only [sectionValue,shift,Pi.sub_apply,lap,Complex.ofReal_sub,Complex.ofReal_add]
  ring

lemma derivative_distance (hd : Differential D) (hb : BoundedPart D)
    (hf : SmoothZero c f) (hg : SmoothZero c g) (hf' : SmoothZero c f') (hg' : SmoothZero c g') :
    dist (embed c (hd.regular hf.1) (hd.regular hg.1))
      (embed c (hd.regular hf'.1) (hd.regular hg'.1)) ≤
    dist (embed c (diff_shift.regular hf.1) (diff_shift.regular hg.1))
      (embed c (diff_shift.regular hf'.1) (diff_shift.regular hg'.1)) := by
  rw [dist_eq_norm,dist_eq_norm,embed_sub c hd hf.1 hg.1 hf'.1 hg'.1,
    embed_sub c diff_shift hf.1 hg.1 hf'.1 hg'.1]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [embed_norm,embed_norm]
  exact mul_le_mul_of_nonneg_right
    (add_le_add (hb (core_diff hf hf')) (hb (core_diff hg hg'))) c.period_pos.le

end Shifted
end Transport.Proofs
end
