/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Velocity
public import Transport.Proofs.Strain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

public section
noncomputable section
open Real Set
namespace Transport.Proofs

private lemma moment_bound {u v f : ℕ → ℝ} {a b d : ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hf : ∀ i, 0 ≤ f i)
    (ha : HasSum u a) (hb : HasSum v b) (hd : 0 ≤ d)
    (h : ∀ i, f i ≤ d * (√(u i) * √(v i))) :
    Summable f ∧ ∑' i, f i ≤ d * (√a * √b) := by
  have hsum (s : Finset ℕ) : ∑ i ∈ s, f i ≤ d * (√a * √b) := by
    refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hd
    refine (Real.sum_sqrt_mul_sqrt_le s hu hv).trans ?_
    have hu' := ha.summable.sum_le_tsum s (fun i _ => hu i)
    have hv' := hb.summable.sum_le_tsum s (fun i _ => hv i)
    rw [ha.tsum_eq] at hu'
    rw [hb.tsum_eq] at hv'
    gcongr
  exact ⟨summable_of_sum_le hf hsum, Real.tsum_le_of_sum_le hf hsum⟩

private lemma wall_sine (i : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |sin ((i:ℝ)*π*x)| ≤ (i:ℝ)*π*min x (1-x) := by
  rw [mul_min_of_nonneg _ _ (by positivity)]
  have hl := hx.1
  have hr : 0 ≤ 1-x := sub_nonneg.mpr hx.2
  apply le_min
  · exact Real.abs_sin_le_abs.trans_eq (abs_of_nonneg (by positivity))
  · have he : |sin ((i:ℝ)*π*(1-x))| = |sin ((i:ℝ)*π*x)| := by
      rw [mul_sub, mul_one, Real.sin_nat_mul_pi_sub, abs_neg, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul]
    rw [← he]
    exact Real.abs_sin_le_abs.trans_eq (abs_of_nonneg (by positivity))

private lemma velocity_piece (k x : ℝ) (φ : ℕ → ℂ) (hk : 0 < k)
    (hx : x ∈ Icc (0:ℝ) 1) (i : ℕ) :
    ‖velocityTerm k x φ i‖ ≤ √(2*(min x (1-x))^2) *
      (√(strainTerm k i) * √(spectrum (i+1) k ^ 2 * √(spectrum (i+1) k) * ‖φ i‖^2)) := by
  have hs : 0 < spectrum (i+1) k := by unfold spectrum; positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow,
    Real.sq_sqrt (by unfold strainTerm; positivity), Real.sq_sqrt (by positivity)]
  simp only [velocityTerm, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    one_mul, mul_pow, sq_abs, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hw := sq_le_sq.mpr ((wall_sine (i+1) hx).trans (le_abs_self _))
  unfold strainTerm
  rw [← mul_assoc (_ / _) _ _, div_mul_cancel₀ _ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw (sq_nonneg k)) (sq_nonneg ‖φ i‖)]

theorem velocity_mode (k x Z P C : ℝ) (φ : ℕ → ℂ) (hk : 0 < k)
    (hx : x ∈ Icc (0:ℝ) 1) (hC : strainSum k ≤ C)
    (hZ : HasSum (fun i => spectrum (i+1) k ^ 2 * ‖φ i‖^2) Z)
    (hP : HasSum (fun i => spectrum (i+1) k ^ 3 * ‖φ i‖^2) P) :
    Summable (velocityTerm k x φ) ∧
    ‖∑' i, velocityTerm k x φ i‖^2 ≤ 2*C*(min x (1-x))^2*√Z*√P := by
  let w := fun i : ℕ => spectrum (i+1) k ^ 2 * √(spectrum (i+1) k) * ‖φ i‖^2
  have hs (i : ℕ) : 0 < spectrum (i+1) k := by unfold spectrum; positivity
  have hw (i : ℕ) : 0 ≤ w i := by unfold w; positivity
  have hm := moment_bound (f := w) (d := 1)
    (fun i => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun i => mul_nonneg (pow_nonneg (hs i).le _) (sq_nonneg _))
    hw hZ hP zero_le_one (by
      intro i
      have hi := hs i
      apply le_of_sq_le_sq _ (by positivity)
      conv_rhs => rw [one_mul, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      unfold w
      rw [mul_pow, mul_pow, Real.sq_sqrt hi.le]
      exact le_of_eq (by ring))
  rw [one_mul] at hm
  have ht (i : ℕ) : 0 ≤ strainTerm k i := by unfold strainTerm spectrum; positivity
  have hsn : 0 ≤ strainSum k := tsum_nonneg ht
  have hwn : 0 ≤ ∑' i, w i := tsum_nonneg hw
  have hvel := moment_bound ht hw (fun i => norm_nonneg (velocityTerm k x φ i))
    (strain_elementary k hk).1.hasSum hm.1.hasSum (Real.sqrt_nonneg _) (velocity_piece k x φ hk hx)
  refine ⟨hvel.1.of_norm, ?_⟩
  have hvs := (norm_tsum_le_tsum_norm hvel.1).trans hvel.2
  change ‖∑' i, velocityTerm k x φ i‖ ≤
    √(2*(min x (1-x))^2)*(√(strainSum k)*√(∑' i, w i)) at hvs
  refine (pow_le_pow_left₀ (norm_nonneg _) hvs 2).trans ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hsn, Real.sq_sqrt hwn]
  calc
    _ ≤ 2*(min x (1-x))^2 * (C*(√Z*√P)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hC hm.2 hwn (hsn.trans hC)) (by positivity)
    _ = _ := by ring

theorem velocity_pairs (k Z P : ℕ → ℝ) (φ : ℕ → ℕ → ℂ) (x C z p : ℝ)
    (hk : ∀ m, 0 < k m) (hx : x ∈ Icc (0:ℝ) 1) (hC : ∀ m, strainSum (k m) ≤ C)
    (hZ : ∀ m, HasSum (fun i => spectrum (i+1) (k m) ^ 2 * ‖φ m i‖^2) (Z m))
    (hP : ∀ m, HasSum (fun i => spectrum (i+1) (k m) ^ 3 * ‖φ m i‖^2) (P m))
    (hz : HasSum (fun m => 2 * Z m) z) (hp : HasSum (fun m => 2 * P m) p) :
    Summable (fun m => 2 * ‖∑' i, velocityTerm (k m) x (φ m) i‖^2) ∧
    (∑' m, 2 * ‖∑' i, velocityTerm (k m) x (φ m) i‖^2) ≤
      2*C*(min x (1-x))^2*√z*√p := by
  have hz0 (m : ℕ) : 0 ≤ Z m := by
    rw [← (hZ m).tsum_eq]; exact tsum_nonneg fun _ => by positivity
  have hp0 (m : ℕ) : 0 ≤ P m := by
    rw [← (hP m).tsum_eq]; exact tsum_nonneg fun _ => by unfold spectrum; positivity
  have hCn : 0 ≤ C := le_trans (tsum_nonneg (fun _ => by unfold strainTerm spectrum; positivity))
    (hC 0)
  rw [mul_assoc (2*C*(min x (1-x))^2)]
  apply moment_bound (fun m => mul_nonneg (by norm_num) (hz0 m))
    (fun m => mul_nonneg (by norm_num) (hp0 m)) (fun _ => by positivity) hz hp (by positivity)
  intro m
  have hv := (velocity_mode _ _ _ _ _ (φ m) (hk m) hx (hC m) (hZ m) (hP m)).2
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  convert mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ 2 by norm_num) using 1
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

end Transport.Proofs
