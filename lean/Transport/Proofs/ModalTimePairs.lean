/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ModalAverages
public import Transport.Proofs.PositiveFlux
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
namespace ModalTime
open Channel Master FourierForm
open scoped ComplexConjugate

variable {c : Params} {u : Fields} {p : ℝ → ℝ} {t x T β γ : ℝ} {f g : Field} {m : ℤ}

lemma square_series (hf : Regular f) (hb : ∀ t ≥ 0, baseZero f t) (c : Params) :
    Resolves (fun t z => ‖mode c f t z‖^2) (normSq c f) := by
  refine nonnegative_series (regular_norm_cont hf c) (fun m t => moment c f t m)
    (moment_time hf c) (fun m t => moment_nonneg c f t m) ?_
    (fun t ht => regular_norm_sum hf (hb t ht) c ht)
  intro t ht m
  simp only [mode,moment]
  exact sine_parseval (regular_y_cont hf c ht m) (y_base (hb t ht) c)

lemma grad_series (hf : smooth f) (hw : WallZero f) (hp : PeriodicY c f) :
    Resolves (loss c f) (projectedGrad c f) := by
  let M := fun m t => if m = 0 then 0 else gradient c f t m
  have hc : ContinuousOn (projectedGrad c f) (Ici 0) :=
    (fluct_norm_cont hf.dx c).add (fluct_norm_cont hf.dy c)
  refine nonnegative_series hc M ?_ ?_ ?_ (fun t ht => gradient_exact hf hw hp ht)
  · intro m
    by_cases hm : m = 0
    · simp only [M,hm,↓reduceIte]
      exact continuousOn_const
    · simp only [M,hm,↓reduceIte]
      exact (moment_time hf.dx.cont c m).add (moment_time hf.dy.cont c m)
  · intro m t
    unfold M
    split
    · exact le_rfl
    · exact gradient_nonneg _ _ _ _
  · intro t ht m
    by_cases hm : m = 0
    · simp [M,hm,loss]
    · simpa only [M,hm,↓reduceIte,loss,eigen,mode,derivative_zero hf hw c ht,
        norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] using gradient_sine hf hw hp ht hm

lemma pair_series_time (hf : Regular f) (hg : Regular g) (bf : ∀ t ≥ 0, baseZero f t)
    (bg : ∀ t ≥ 0, baseZero g t) (c : Params) :
    Resolves (fun t z => realPair (mode c f t z) (mode c g t z)) (mean c (f*g)) := by
  have hb : ∀ t ≥ 0, baseZero (f+g) t := fun t ht y => by simp [bf t ht y,bg t ht y]
  have hs := (((square_series (f := f+g) (hf.add hg) hb c).sub (square_series hf bf c)).sub
    (square_series hg bg c)).scale (1/2)
  refine hs.congr ?_ ?_
  · intro t ht z
    rw [regular_linear (h := f+g) hf hg (bf t ht) (bg t ht) ht c 1
      (by intros; simp) z,Complex.ofReal_one,one_mul,← SpectralFlux.polar]
    ring
  · intro t ht
    unfold normSq
    rw [add_mul,mul_add,mul_add,
      regular_add (f := f*f+f*g) (g := g*f+g*g) ((hf.prod hf).add (hf.prod hg))
        ((hg.prod hf).add (hg.prod hg)) c ht,regular_add (hf.prod hf) (hf.prod hg) c ht,
      regular_add (hg.prod hf) (hg.prod hg) c ht,mul_comm g f]
    ring

end ModalTime
end Transport.Proofs
end
