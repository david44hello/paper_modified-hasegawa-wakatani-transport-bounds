/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.MasterRadial
import Mathlib.Analysis.Normed.Group.Tannery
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

variable {a : Harmonics} {v w : ℕ → ℂ} {A B : ℕ → ℕ → ℂ}

private lemma entry_bound (a : Harmonics) : ∃ K : ℝ, 0 ≤ K ∧ ∀ i j, |cosEntry a i j| ≤ K := by
  induction a with
  | nil => exact ⟨0,le_rfl,fun _ _ => by simp [cosEntry]⟩
  | cons e a ih =>
    obtain ⟨K,hK,h⟩ := ih
    refine ⟨|e.2/2|+K,by positivity,fun i j => ?_⟩
    simp only [cosEntry,List.map_cons,List.sum_cons]
    refine (abs_add_le _ _).trans (add_le_add ?_ (h i j))
    rw [abs_mul]
    split_ifs <;> simp

def weightedCutoff (a : Harmonics) (b d : ℝ) (v : ℕ → ℂ) (N i : ℕ) :=
  (b:ℂ)*v i + (d:ℂ)*cosAction a N v i

/-- A uniformly bounded family in which each coefficient eventually stabilizes. -/
structure Approximates (A : ℕ → ℕ → ℂ) (v : ℕ → ℂ) : Prop where
  bound : ∃ M : ℝ, ∀ N i, ‖A N i‖ ≤ M
  fixed : ∀ i, ∀ᶠ N in atTop, A N i = v i

lemma cutoff_bound (a : Harmonics) (b d : ℝ) (hv : Summable (fun i => ‖v i‖)) :
    ∃ M : ℝ, ∀ N i, ‖weightedCutoff a b d v N i‖ ≤ M := by
  obtain ⟨K,hK,h⟩ := entry_bound a
  let S := ∑' j, ‖v j‖
  refine ⟨‖(b:ℂ)‖*S + ‖(d:ℂ)‖*(K*S),fun N i => ?_⟩
  unfold weightedCutoff cosAction
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (hv.le_tsum i (fun _ _ => norm_nonneg _))
    (norm_nonneg _)) (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range N, K*‖v j‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (h i j) (norm_nonneg _)
    _ ≤ K*S := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hv.sum_le_tsum _ (fun _ _ => norm_nonneg _)) hK

lemma Approximates.add (ha : Approximates A v) (hb : Approximates B w) :
    Approximates (fun N i => A N i + B N i) (fun i => v i + w i) := by
  obtain ⟨a,h⟩ := ha.bound
  obtain ⟨b,k⟩ := hb.bound
  refine ⟨⟨a+b,fun N i => (norm_add_le _ _).trans (add_le_add (h N i) (k N i))⟩,fun i => ?_⟩
  filter_upwards [ha.fixed i,hb.fixed i] with N h1 h2 using congrArg₂ (· + ·) h1 h2

lemma Approximates.pair (ha : Approximates A v) (hw : Summable (fun i => ‖w i‖)) :
    Tendsto (fun N => ∑ i ∈ Finset.range N, realPair (A N i) (w i)) atTop
      (𝓝 (∑' i, realPair (v i) (w i))) := by
  obtain ⟨M,hM⟩ := ha.bound
  let F := fun N i => if i < N then realPair (A N i) (w i) else 0
  have h (i : ℕ) : Tendsto (fun N => F N i) atTop (𝓝 (realPair (v i) (w i))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [ha.fixed i,eventually_gt_atTop i] with N h1 h2
    simp [F,h1,h2]
  have hb (N i : ℕ) : ‖F N i‖ ≤ M*‖w i‖ := by
    unfold F
    split
    · have he : realPair (A N i) (w i) = (A N i * conj (w i)).re := by
        simp [realPair,Complex.mul_re]
      rw [he,Real.norm_eq_abs]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul,Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right (hM N i) (norm_nonneg _)
    · rw [norm_zero]
      exact mul_nonneg ((norm_nonneg _).trans (hM N i)) (norm_nonneg _)
  have hs := tendsto_tsum_of_dominated_convergence (f := F) (hw.mul_left M) h
    (Eventually.of_forall hb)
  apply hs.congr'
  apply Eventually.of_forall
  intro N
  dsimp only
  rw [tsum_eq_sum (f := F N) (s := Finset.range N) (fun i hi => by simp [F,mt Finset.mem_range.mpr hi])]
  exact Finset.sum_congr rfl (fun i hi => by simp [F,Finset.mem_range.mp hi])

end Transport.Proofs.Master
