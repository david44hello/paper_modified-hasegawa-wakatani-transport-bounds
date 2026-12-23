/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.WallPair
import Transport.Proofs.Lift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace Transport.Proofs
namespace Layers
variable {c : Params} {u : Fields} {wall : Wall} {δ T : ℝ}

/-- One endpoint constant for the whole family of layer widths. -/
def endpointCost (c : Params) (u : Fields) := 4*c.G^2 + 2*weighted c u 1 0

theorem endpoint_nonneg (c : Params) (u : Fields) : 0 ≤ endpointCost c u :=
  add_nonneg (by positivity) (mul_nonneg (by norm_num) (weighted_nonneg _ _ _ _))

theorem energy_window (hu : Solution c u wall) (hT : 0 < T) :
    c.D * avg (gradSq c u.n) T + c.μ * avg (normSq c u.ζ) T ≤
      c.G * avg (flux c u) T + (weighted c u 1 0 - weighted c u 1 T)/T := by
  have h := avg_mono (work_cont hu 1) (continuousOn_const (c := (0:ℝ)))
    (fun t ht => by simpa [work] using dissipation_nonneg hu ht) hT
  have h0 : avg (fun _ => 0) T = 0 := by simp [avg]
  rw [h0] at h
  have he := averaged_balance hu 1 hT
  simp only [one_pow,mul_one,one_mul] at he
  linarith only [he,h]

theorem flux_lower (hu : Solution c u wall) (hT : 0 < T) :
    -endpointCost c u/T ≤ c.G*avg (flux c u) T := by
  have hE := weighted_nonneg c u 1 0
  have ht := weighted_nonneg c u 1 T
  have hz := mul_nonneg c.visc_pos.le (avg_nonneg (normSq_nonneg c u.ζ) hT)
  have hv := mul_nonneg c.diff_pos.le (avg_nonneg (gradSq_nonneg c u.n) hT)
  have hc : weighted c u 1 0 - weighted c u 1 T ≤ endpointCost c u := by
    unfold endpointCost
    linarith [sq_nonneg c.G]
  rw [neg_div]
  linarith only [energy_window hu hT,hz,hv,div_le_div_of_nonneg_right hc hT.le]

theorem cost_window (hu : Solution c u wall) (h : layer δ) (hT : 0 < T) :
    avg (radialCost c u δ) T ≤ avg (gradSq c u.n) T +
      c.G^2*(1/(2*δ)-1) + c.G/δ * avg (walls c δ (dx u.n)) T := by
  have hn := hu.density_smooth
  let K := c.G^2*(1/(2*δ)-1)
  have hk : ContinuousOn (fun _ : ℝ => K) (Ici 0) := continuousOn_const
  have hc : ContinuousOn (fun t => gradSq c u.n t + K) (Ici 0) :=
    (grad_cont hn c).add hk
  have hp := (walls_cont c h hn.dx).const_mul (c.G/δ)
  have hK : avg (fun _ => K) T = K := by
    rw [avg, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hT.ne']
  have hw := avg_mono (cost_continuous hu h) (hc.add hp)
    (fun t _ => by
      change radialCost c u δ t ≤ gradSq c u.n t + K + c.G/δ * walls c δ (dx u.n) t
      unfold radialCost gradSq K
      rw [Pi.add_apply]
      linarith only [normSq_nonneg c (dy u.n) t]) hT
  change avg _ T ≤ avg (fun t => gradSq c u.n t + K + c.G/δ * walls c δ (dx u.n) t) T at hw
  rw [avg_add hc hp hT,avg_add (grad_cont hn c) hk hT,hK,avg_mul] at hw
  exact hw

theorem lifted_window (hu : Solution c u wall) (h : layer δ) (hT : 0 < T) :
    c.G*avg (flux c u) T + c.D*avg (radialCost c u δ) T + c.μ*avg (normSq c u.ζ) T ≤
      c.D*c.G^2*(1/(2*δ)-1) + avg (wallWork c u δ) T + endpointCost c u/T := by
  have ep : 2*(moment c δ u.n T - moment c δ u.n 0) +
      (weighted c u 1 0 - weighted c u 1 T) ≤ endpointCost c u := by
    unfold endpointCost
    linarith only [moment_endpoint hu h hT.le 1 (by norm_num),
      moment_endpoint hu h le_rfl (-1) (by norm_num)]
  have he := div_le_div_of_nonneg_right ep hT.le
  rw [add_div, mul_div_assoc] at he
  rw [moment_window hu h hT, show c.G/(2*δ) = c.G/δ/2 by ring] at he
  linarith only [he, energy_window hu hT,
    mul_le_mul_of_nonneg_left (cost_window hu h hT) c.diff_pos.le]

theorem pair_window (hu : Solution c u wall) (h : layer δ) (hT : 0 < T) (k : ℝ) :
    2*k*avg (wallWork c u δ) T ≤ 2*c.G*δ/π^2 *
      (k^2 * avg (normSq c u.ζ) T + avg (radialCost c u δ) T) := by
  have hz : ContinuousOn (fun t => k^2 * normSq c u.ζ t) (Ici 0) :=
    (norm_cont hu.potential_smooth.lap c).const_mul _
  have hh := cost_continuous hu h
  rw [← avg_mul, ← avg_mul (k^2), ← avg_add hz hh hT, ← avg_mul]
  exact avg_mono ((work_continuous hu h).const_mul _) ((hz.add hh).const_mul _)
    (fun _ ht => wall_pair hu h ht.le k) hT

theorem wall_rms (hu : Solution c u wall) (h : layer δ) (hT : 0 < T) :
    0 ≤ avg (radialCost c u δ) T ∧ avg (wallWork c u δ) T ≤
      2*c.G*δ/π^2 * √(avg (radialCost c u δ) T) * √(avg (normSq c u.ζ) T) := by
  have hp : 0 < 2*c.G*δ/π^2 := by have := h.1; have := c.drop_pos; positivity
  have hz := avg_nonneg (normSq_nonneg c u.ζ) hT
  have hh : 0 ≤ avg (radialCost c u δ) T := by
    have h0 := pair_window hu h hT 0
    simp only [mul_zero, zero_mul, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add] at h0
    exact nonneg_of_mul_nonneg_right h0 hp
  refine ⟨hh,?_⟩
  have hx : avg (wallWork c u δ) T / (2*c.G*δ/π^2) ≤
      √(avg (normSq c u.ζ) T) * √(avg (radialCost c u δ) T) := by
    apply optimize_pair hz hh
    intro k
    rw [← mul_div_assoc, div_le_iff₀' hp]
    exact pair_window hu h hT k
  rw [div_le_iff₀ hp] at hx
  exact hx.trans_eq (by ring)

end Layers
open Layers

theorem channel_lift (c : Params) (u : Fields) (wall : Wall) (hu : Solution c u wall) :
    Lift c (avg (flux c u)) := by
  refine ⟨endpointCost c u, endpoint_nonneg c u, fun δ h T hT => ?_⟩
  obtain ⟨hh,hj⟩ := wall_rms hu h hT
  refine ⟨√(avg (radialCost c u δ) T), √(avg (normSq c u.ζ) T), avg (wallWork c u δ) T,
    Real.sqrt_nonneg _, Real.sqrt_nonneg _, ?_, hj, flux_lower hu hT⟩
  rw [Real.sq_sqrt hh,Real.sq_sqrt (avg_nonneg (normSq_nonneg c u.ζ) hT)]
  exact lifted_window hu h hT

theorem global_cap (c : Params) (u : Fields) (wall : Wall) (hu : Solution c u wall) :
    Upper (c.nu (avg (flux c u))) c.linearBound :=
  (from_lift c _ (channel_lift c u wall hu)).1

end Transport.Proofs
end
