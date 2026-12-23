/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ModeCoercive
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
open scoped ContDiff Topology
namespace Transport.Proofs.Channel

variable {f g h : Field} {c : Params} {t : ℝ} {u : Fields}

variable {r : ℝ}

lemma modeNL_nonneg (c : Params) (r : ℝ) (j m : ℕ) :
    0 ≤ modeNL c r (spectrum (j+1) (wave c (m+1))) (wave c (m+1)) := by
  have h := c.period_pos
  unfold modeNL spectrum wave
  positivity

lemma threshold_le (c : Params) (r : ℝ) (p : Index) (hm : p.1 ≠ 0) :
    threshold c (modeNL c r) ≤ modeNL c r (eigen c p) |signedWave c p.1| := by
  let F := fun j m : ℕ => modeNL c r (spectrum (j+1) (wave c (m+1))) (wave c (m+1))
  have hi (j : ℕ) : 0 ≤ ⨅ m, F j m := le_ciInf (modeNL_nonneg c r j)
  have ho : BddBelow (range (fun j => ⨅ m, F j m)) :=
    ⟨0,by rintro _ ⟨j,rfl⟩; exact hi j⟩
  have hb : BddBelow (range (F p.2)) :=
    ⟨0,by rintro _ ⟨m,rfl⟩; exact modeNL_nonneg c r p.2 m⟩
  have hle := (ciInf_le ho p.2).trans (ciInf_le hb (p.1.natAbs-1))
  have hnat : p.1.natAbs-1+1 = p.1.natAbs := Nat.sub_add_cancel (Int.natAbs_pos.mpr hm)
  unfold eigen
  rw [lattice]
  unfold F at hle
  rwa [hnat] at hle

theorem drive_fraction (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (hr : r ∈ Ioo (0:ℝ) 1) (hG : c.G < threshold c (modeNL c r)) :
    ∃ ρ ∈ Ico (0:ℝ) 1, ∀ p : Index, p.1 ≠ 0 →
      c.G^2 * signedWave c p.1 ^ 2 ≤ ρ^2 * (4*dissDet c.D c.α r (eigen c p)) := by
  let H := threshold c (modeNL c r)
  have hH : 0 < H := c.drop_pos.trans hG
  let ρ := c.G / H
  have hp : 0 < ρ := div_pos c.drop_pos hH
  refine ⟨ρ,⟨hp.le,(div_lt_one hH).mpr hG⟩,fun p hm => ?_⟩
  have hle : c.G ≤ ρ * modeNL c r (eigen c p) |signedWave c p.1| := by
    calc
      _ = ρ*H := (div_mul_cancel₀ c.G hH.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (threshold_le c r p hm) hp.le
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ c.drop_pos.le hle 2)
    (sq_nonneg (signedWave c p.1))
  rw [determinant_threshold c he ha _ _ _ hr (eigen_pos c p) (abs_pos.mpr (wave_ne c hm)), sq_abs]
  linarith only [hh]

private lemma cross_coordinates (n φ : ℂ) (s : ℝ) :
    dot (-(s:ℂ)*φ-n) (Complex.I*(n-φ)) = (1+s)*dot n (Complex.I*φ) := by
  simp [dot]
  ring

private lemma work_coordinates (n φ : ℂ) (α : ℝ) :
    dot n (α*(φ-n)) - dot φ (α*(φ-n)) = -α*‖n-φ‖^2 := by
  simp [dot,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem coupled_mode {ν α s G k ρ : ℝ} (hν : 0 < ν) (hα : 0 < α) (hs : 0 < s)
    (hr : r ∈ Ioo (0:ℝ) 1) (hρ : 0 ≤ ρ)
    (hd : G^2*k^2 ≤ ρ^2*(4*dissDet ν α r s)) (n φ : ℂ) :
    G*(-dot n (((k:ℂ)*Complex.I)*φ)) +
      ρ*(1-r)*(dot n (α*(φ-n)) - dot φ (α*(φ-n))) ≤
    ρ*((1-r)*(ν*(s*‖n‖^2) + ν*‖-(s:ℂ)*φ‖^2) + r*ν*(s*‖-(s:ℂ)*φ-n‖^2)) := by
  let A := (1-r)*(ν*s/(1+s))+r*ν*s
  let B := (1-r)*(α+ν*s^2/(1+s))
  have hr0 := hr.1
  have hr1 := sub_pos.mpr hr.2
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  have he : (1+s)^2*(A*B) = dissDet ν α r s := by
    rw [determinant_factor]
    unfold A B
    field_simp
    ring
  have hc : (0:ℝ)^2 + (-G*k/(1+s))^2 ≤ ρ^2*(4*A*B) := by
    rw [← he] at hd
    rw [zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_add,div_pow,div_le_iff₀ (by positivity)]
    linarith only [hd]
  have hm := coercive ha hb hρ hc (-(s:ℂ)*φ-n) (n-φ)
  rw [zero_mul,zero_add,cross_coordinates,← mul_assoc,div_mul_cancel₀ _ (by positivity)] at hm
  rw [dot_scale_I,work_coordinates,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs]
  have ho := congrArg (fun z : ℝ => ρ*(1-r)*z) (orthogonal ν α s hs n φ)
  unfold A B at hm
  linarith only [hm,ho]

end Transport.Proofs.Channel
