/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Gradient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
noncomputable section
open Real
namespace Transport.Proofs

variable {f g y : Field} {c : Params} {T : ℝ}

private lemma linear_norm (hf : Regular f) (hg : Regular g) (ht : 0 < T)
    (a b : ℝ) :
    rms c (a • f - b • g) T ^ 2 =
      a^2 * rms c f T^2 - 2*a*b*corr c f g T + b^2 * rms c g T^2 := by
  have ha := hf.scale a
  have hb := hg.scale b
  rw [rms_sq c _ ht, rms_sq c _ ht, rms_sq c _ ht, corr_sub c ha hb (ha.diff hb) ht,
    corr_comm c (a • f), corr_comm c (b • g) (a • f - b • g),
    corr_sub c ha hb ha ht,corr_sub c ha hb hb ht,
    corr_scale,corr_scale,corr_scale,corr_scale,
    corr_comm c f (a • f), corr_comm c g (a • f), corr_comm c f (b • g), corr_comm c g (b • g),
    corr_scale,corr_scale,corr_scale,corr_scale,corr_comm c g f]
  ring

/-- If two fields have the same flux, test their sum with weights chosen
from their squared norms. The cross terms enter with opposite signs. -/
theorem flux_pair (hf : Regular f) (hg : Regular g) (hy : Regular y)
    (ht : 0 < T) {K : ℝ} (hk : 0 ≤ K)
    (he : corr c f y T = corr c g y T)
    (hn : rms c y T ≤ K * rms c (f-g) T) :
    corr c f y T ≤ K * rms c f T * rms c g T := by
  have hA := rms_nonneg c f T
  have hB := rms_nonneg c g T
  have hY := rms_nonneg c y T
  let A := rms c f T ^ 2
  let B := rms c g T ^ 2
  let D := corr c f g T
  have hA' : 0 ≤ A := sq_nonneg _
  have hB' : 0 ≤ B := sq_nonneg _
  have hh : rms c (f-g) T ^ 2 = A+B-2*D := by
    have h := linear_norm (c := c) hf hg ht 1 1
    simp only [one_smul,one_pow,one_mul,mul_one] at h
    unfold A B D
    linarith only [h]
  rcases (add_nonneg hA' hB').eq_or_lt with h0|hp
  · have hfa : rms c f T = 0 := sq_eq_zero_iff.mp (by
      change A = 0
      linarith only [h0,hA',hB'])
    have h := corr_le c hf hy ht
    simpa only [hfa,mul_zero,zero_mul] using h
  let v := B • f - (-A) • g
  have hv := (hf.scale B).diff (hg.scale (-A))
  have hval : corr c v y T = (A+B)*corr c f y T := by
    unfold v
    rw [corr_sub c (hf.scale B) (hg.scale (-A)) hy ht, corr_scale,corr_scale,← he]
    ring
  have hsq : rms c v T ^ 2 = A*B*(A+B+2*D) := by
    rw [linear_norm hf hg ht B (-A)]
    unfold A B D
    ring
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_corr_le c hv hy ht) 2
  rw [sq_abs,hval,mul_pow] at h1
  have h2 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hY hn 2) (sq_nonneg (rms c v T)))
  rw [mul_pow,hh,hsq] at h2
  have h3 : (corr c f y T)^2 ≤ K^2 * A * B := by
    apply le_of_mul_le_mul_left _ (pow_pos hp 2)
    rw [mul_pow (rms c v T),hsq] at h1
    linarith only [h1,h2,mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg K) hA') hB')
      (sq_nonneg D)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow]
  exact h3

end Transport.Proofs
end
