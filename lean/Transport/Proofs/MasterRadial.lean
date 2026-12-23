/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.MasterShift
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped ContDiff Topology ComplexConjugate
namespace Transport.Proofs.Master
open Channel

variable {f g h : Field} {c : Params} {t : ℝ} {u : Fields} {m : ℤ} {P : Profile}

variable {a : Harmonics} {F : ℝ → ℂ}

theorem cosine_limit (ha : ∀ e ∈ a, 0 < e.1)
    (hf : ContinuousOn F (Icc 0 1)) (h0 : F 0 = 0) (i : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      cosAction a N (sine F) i = sine (fun x => ↑(cosSeries a x)*F x) i := by
  induction a with
  | nil =>
    have he : sine (fun x => ↑(cosSeries [] x)*F x) i = (0:ℂ) * sine F i :=
      sine_scale _ (by intros; simp [cosSeries]) i
    exact Eventually.of_forall fun N => by rw [he]; simp [cosAction,cosEntry]
  | cons e a ih =>
    obtain ⟨r,b⟩ := e
    have hr : 0 < r := ha (r,b) (by simp)
    have ht : ∀ e ∈ a, 0 < e.1 := fun e he => ha e (by simp [he])
    let V := fun x => ↑(cosSeries a x)*F x
    let W := fun x => ↑(Real.cos ((r:ℝ)*π*x))*F x
    have hv : ContinuousOn V (Icc 0 1) :=
      (Complex.continuous_ofReal.comp (series_cont a)).continuousOn.mul hf
    have hw : ContinuousOn W (Icc 0 1) :=
      (Complex.continuous_ofReal.comp (show Continuous (fun x => Real.cos ((r:ℝ)*π*x))
        by fun_prop)).continuousOn.mul hf
    have he : sine (fun x => ↑(cosSeries ((r,b)::a) x)*F x) i =
        sine V i + (b:ℂ)*sine W i := by
      apply sine_linear hv hw (by simp [V,h0]) (by simp [W,h0])
      intro x _
      simp only [V,W,cosSeries,List.map_cons,List.sum_cons]
      push_cast
      ring
    filter_upwards [eventually_gt_atTop (i+r),ih ht] with N hN h
    rw [he,cosine_head r b a N _ i hr hN,h]
    unfold V W
    rw [sine_cosine hf h0]
    ring

lemma radial_y (c : Params) (w : ℝ → ℝ) (f : Field) (t : ℝ) (m : ℤ) (x : ℝ) :
    yCoef c (radialWeight w f) t m x = ↑(w x) * yCoef c f t m x := by
  unfold yCoef radialWeight
  simp only [Complex.ofReal_mul,fourierCoeffOn.const_mul]

lemma radial_limit (hf : Regular f) (hw : baseZero f t) (ht : 0 ≤ t) (c : Params)
    (ha : harmonicsValid a) {w : ℝ → ℝ} (b d : ℝ)
    (he : ∀ x, w x = b + d*cosSeries a x) (m : ℤ) (i : ℕ) :
    ∀ᶠ N : ℕ in atTop, (b:ℂ) * mode c f t (m,i) +
        (d:ℂ) * cosAction a N (fun j => mode c f t (m,j)) i =
      mode c (radialWeight w f) t (m,i) := by
  let F := yCoef c f t m
  have hF := regular_y_cont hf c ht m
  have h0 : F 0 = 0 := y_base hw c
  have h1 : ContinuousOn (fun x => (b:ℂ)*F x) (Icc 0 1) := hF.const_mul _
  have h2 : ContinuousOn (fun x => ↑(cosSeries a x)*F x) (Icc 0 1) :=
    (Complex.continuous_ofReal.comp (series_cont a)).continuousOn.mul hF
  have hl : mode c (radialWeight w f) t (m,i) =
      sine (fun x => (b:ℂ)*F x) i + (d:ℂ)*sine (fun x => ↑(cosSeries a x)*F x) i := by
    apply sine_linear h1 h2 (by simp [h0]) (by simp [h0])
    intro x _
    dsimp only
    rw [radial_y,he]
    unfold F
    push_cast
    ring
  filter_upwards [cosine_limit ha.2 hF h0 i] with N h
  rw [hl,sine_scale (G := F) (b:ℂ) (fun _ _ => rfl)]
  exact congrArg (fun z => (b:ℂ)*sine F i + (d:ℂ)*z) h

end Transport.Proofs.Master
