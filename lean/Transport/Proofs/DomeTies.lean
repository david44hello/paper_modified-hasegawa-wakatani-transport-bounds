/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.DomeLimit
public import Transport.Proofs.NeutralNeighborhood
import Mathlib.Tactic.FunProp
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
namespace Comparison
open Neutral Stability

variable {c : Params} {r s t k R h ε : ℝ} {j m : ℕ}

lemma tie_power (hm : 1 ≤ m) (hh : 0 < h) :
    tie m h ↔ (1+(π^2+rightWave m h^2))/(1+(π^2+leftWave m h^2)) =
      (((m:ℝ)+1)/m)^((2:ℝ)/3) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm)
  have hx := left_pos hm hh
  have hy := hx.trans (between m hh)
  change tone (leftWave m h) = tone (rightWave m h) ↔ _
  rw [← pow_left_inj₀ (tone_pos hx).le (tone_pos hy).le (by decide : 2 ≠ (0:ℕ)),
    tone_sq hx,tone_sq hy]
  conv_rhs => rw [← pow_left_inj₀ (by positivity) (by positivity) (by decide : 3 ≠ (0:ℕ))]
  rw [← Real.rpow_mul_natCast (by positivity),
    show (2:ℝ)/3 * ↑(3:ℕ) = 2 by norm_num,Real.rpow_two]
  unfold base leftWave rightWave
  field_simp
  constructor <;> intro e <;> linarith only [e]

lemma ratio_attained (hm : 1 ≤ m) (hh : 0 < h) :
    ∃ r ∈ Icc (0:ℝ) 1, IsMaxOn (lossRatio m h) (Icc 0 1) r := by
  have hc : Continuous (lossRatio m h) := continuous_iff_continuousAt.mpr fun r =>
    (ratio_cont hm hh r).comp (f := fun y => (h,y)) (by fun_prop)
  exact isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc.continuousOn

end Comparison
open Comparison Stability Neutral

theorem dome_tie_formula (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 0 < h) :
    let s := π^2+((m:ℝ)*h)^2
    let t := π^2+(((m:ℝ)+1)*h)^2
    (Neutral.tie m h ↔ (1+t)/(1+s) = (((m:ℝ)+1)/m)^((2:ℝ)/3)) ∧
    Neutral.matching s ≠ Neutral.matching t ∧
    (Neutral.tie m h → ((m:ℝ)*h)^2 < Neutral.stationary ∧
      Neutral.stationary < (((m:ℝ)+1)*h)^2) := by
  intro s t
  refine ⟨tie_power hm hh, ?_, fun ht => ?_⟩
  · simpa only [s,t,spectrum,Nat.cast_one,one_mul,leftWave,rightWave] using distinct hm hh
  · obtain ⟨hx,hy⟩ := straddle hm hh ht
    exact ⟨(Real.lt_sqrt (left_pos hm hh).le).mp hx,
      (Real.sqrt_lt stationary_pos.le ((left_pos hm hh).trans (between m hh)).le).mp hy⟩

theorem dome_tie_max (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 0 < h) (ht : Neutral.tie m h) :
    ∃ q ∈ Ioo (0:ℝ) 1, ∀ᶠ L : ℝ in 𝓝 (2*π/h), 0 < L ∧ ∀ c : Params, c.Ly = L →
      let g := fun (j : ℕ) (r : ℝ) => Neutral.coupled r (spectrum 1 (wave c j)) (wave c j)
      let f := fun r => min (g m r) (g (m+1) r) / threshold c Neutral.lead
      ∃ r ∈ Icc (0:ℝ) 1, IsMaxOn f (Icc 0 1) r ∧ f r < q := by
  obtain ⟨q,hq,hu⟩ := uniform_loss hm hh ht
  have hl : 0 < 2*π/h := by positivity
  have he : Tendsto (fun L : ℝ => 2*π/L) (𝓝 (2*π/h)) (𝓝 h) := by
    have h1 : ContinuousAt (fun L : ℝ => 2*π/L) (2*π/h) :=
      continuousAt_const.div continuousAt_id hl.ne'
    simpa only [show 2*π/(2*π/h) = h by field_simp] using h1.tendsto
  refine ⟨q,hq,?_⟩
  filter_upwards [lt_mem_nhds hl,he.eventually hu,he.eventually (nearby hm hh ht)]
    with L hL hratio hx
  refine ⟨hL, fun c hc => ?_⟩
  intro g f
  have hc' : c.Ly = 2*π/(2*π/L) := by rw [hc]; field_simp
  have hf : f = lossRatio m (2*π/L) := by
    funext r
    unfold f g
    rw [bracket_minimum hm hx.1 hx.2 hc', spacing_next hc' hx.1, spacing hc' hx.1]
    rfl
  rw [hf]
  obtain ⟨r,hr,hmx⟩ := ratio_attained hm hx.1
  exact ⟨r,hr,hmx,hratio r hr⟩

end Transport.Proofs
end
