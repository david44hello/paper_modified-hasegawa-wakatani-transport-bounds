/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.DirichletCell
public import Transport.Proofs.MixedPartial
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

open SpectralFlux

lemma embed_norm (c : Params) (hf : smooth f) (hg : smooth g) :
    ‖embed c hf hg‖^2 = (normSq c f 0 + normSq c g 0)*c.Ly := by
  have he : (fun p => ‖embed c hf hg p‖^2) =ᵐ[measure c] sectionAt (f*f+g*g) 0 := by
    filter_upwards [embed_ae c hf hg] with p hp
    rw [hp]
    simp [sectionAt,sectionValue,Complex.sq_norm,Complex.normSq_apply]
  rw [← integral_square,integral_congr_ae he,cell_closed]
  unfold normSq
  rw [← mean_add (hf.mul hf) (hg.mul hg) c le_rfl,((hf.mul hf).add (hg.mul hg)).mean_eq c le_rfl,
    div_mul_cancel₀ _ c.period_pos.ne']
  rfl

lemma split_lap (hf : SmoothZero c f) :
    normSq c (lap f) 0 = normSq c (dx (dx f)) 0 +
      2*normSq c (dx (dy f)) 0 + normSq c (dy (dy f)) 0 := by
  let X := dx (dx f)
  let Y := dy (dy f)
  have hx : smooth X := hf.1.dx.dx
  have hy : smooth Y := hf.1.dy.dy
  change normSq c (X+Y) 0 = _
  rw [← mixed_product hf.1 hf.2.1 hf.2.2 le_rfl]
  unfold normSq
  rw [add_mul,mul_add,mul_add,mean_add ((hx.mul hx).add (hx.mul hy))
    ((hy.mul hx).add (hy.mul hy)) c le_rfl,mean_add (hx.mul hx) (hx.mul hy) c le_rfl,
    mean_add (hy.mul hx) (hy.mul hy) c le_rfl,mul_comm Y X]
  unfold X Y
  ring

/-- On smooth Dirichlet functions the square of the shifted graph norm
controls every component of the classical H² norm. -/
lemma graph_norm (hf : SmoothZero c f) :
    normSq c (f-lap f) 0 = normSq c f 0 + 2*(normSq c (dx f) 0 + normSq c (dy f) 0) +
      (normSq c (dx (dx f)) 0 + 2*normSq c (dx (dy f)) 0 + normSq c (dy (dy f)) 0) := by
  rw [← split_lap hf]
  have hd := hf.1.lap
  unfold normSq
  rw [sub_mul,mul_sub,mul_sub,mean_sub ((hf.1.mul hf.1).sub (hf.1.mul hd))
    ((hd.mul hf.1).sub (hd.mul hd)) c le_rfl,mean_sub (hf.1.mul hf.1) (hf.1.mul hd) c le_rfl,
    mean_sub (hd.mul hf.1) (hd.mul hd) c le_rfl,mul_comm (lap f) f,
    green_self hf.1 hf.2.1 hf.2.2 le_rfl]
  rw [gradSq,Pi.add_apply]
  unfold normSq
  ring

def BoundedPart (D : Field → Field) : Prop :=
  ∀ {c : Params} {f : Field}, SmoothZero c f → normSq c (D f) 0 ≤ normSq c (f-lap f) 0

lemma bounds : BoundedPart id ∧ BoundedPart dx ∧ BoundedPart dy ∧
    BoundedPart (fun f => dx (dx f)) ∧ BoundedPart (fun f => dx (dy f)) ∧
    BoundedPart (fun f => dy (dy f)) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro c f hf <;> rw [graph_norm hf] <;>
    (try simp only [id_eq]) <;>
    linarith only [normSq_nonneg c f 0,normSq_nonneg c (dx f) 0,normSq_nonneg c (dy f) 0,
      normSq_nonneg c (dx (dx f)) 0,normSq_nonneg c (dx (dy f)) 0,normSq_nonneg c (dy (dy f)) 0]

end Shifted
end Transport.Proofs
end
