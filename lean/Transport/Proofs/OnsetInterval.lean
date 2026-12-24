/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.OnsetFractions
public import Transport.Proofs.ProfileIntegrals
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
namespace OnsetEstimates
open Onset Near

variable {c : Params} {r s t k δ K₀ h η : ℝ} {j m : ℕ}

lemma rationalized {K : ℝ} (hK : 0 < K) (hx : 0 ≤ 1-8*K*h) :
    root K h = 4*h/(1+√(1-8*K*h)) := by
  rw [root,div_eq_div_iff (by positivity) (by positivity)]
  linarith only [Real.sq_sqrt hx]

end OnsetEstimates
open OnsetEstimates Near Onset

theorem onset_interval (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (δ K₀ : ℝ) (gap : Onset.Gap c r δ K₀)
    (h : ℝ) (hh : h ∈ Ioc (0:ℝ) (Onset.radius c r δ K₀))
    (hg : c.G = Onset.critical c r + h) :
    let K := Onset.K8 c r δ K₀
    let η := Onset.root K h
    let E := Onset.critical c r
    0 ≤ 1-8*K*h ∧ η = 4*h/(1+√(1-8*K*h)) ∧ η ≤ 4*h ∧
    η ≤ Onset.etaMax c r δ ∧ 0 < η-2*h ∧ η-2*h = K*η^2 ∧
    η-2*h ≤ 2*h ∧ 2*h ≤ δ*E/5 ∧ 2*h ≤ E ∧ c.G+h-η = E-(η-2*h) := by
  intro K η E
  have H : Setup c r δ K₀ h η := ⟨he,ha,hr,gap,hh,hg,rfl⟩
  have hK : 0 < K := (onset_constants c he ha r hr δ K₀ gap).2.2.1
  have hb : h ≤ 1/(8*K) := (le_min_iff.mp (le_min_iff.mp hh.2).2).1
  have hx : 0 ≤ 1-8*K*h := sub_nonneg.mpr ((le_div_iff₀' (by positivity)).mp hb)
  have hu : η ≤ 4*h := (root_bounds hK hh.1 hb).2.1
  have hE : 0 < E := H.crit
  have hs : 2*h ≤ δ*E/5 := H.step_bound
  refine ⟨hx,rationalized hK hx,hu,H.amplitude.2.1,H.amplitude.2.2.2.1,
    H.amplitude.2.2.1,by linarith only [hu],hs,?_,?_⟩
  · linarith only [hs,hE,mul_le_mul_of_nonneg_right gap.1.2 hE.le]
  · unfold E
    linarith only [hg]

theorem onset_slope_costs (c : Params) (r h η : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (hh : 0 < h) :
    let P := Onset.profile c r h η
    P.aE+P.aQ = 1/h ∧ P.lam = c.G/h-1 ∧ P.den c = 1 ∧
    (∀ x, P.densitySlope c x = -c.G-η*Real.cos (2*π*x) ∧
      P.pvSlope c x = c.G+η*Real.cos (2*π*x)) ∧
    (∫ x in (0:ℝ)..1, (P.densitySlope c x)^2) = c.G^2+η^2/2 ∧
    (∫ x in (0:ℝ)..1, (P.pvSlope c x)^2) = c.G^2+η^2/2 ∧
    P.cost = (P.aE+P.aQ)*η^2/2 := by
  intro P
  have hi := (profile_integrals c P (profile_valid c hr hh η)).2.2.2
  have h₁ : P.aE+P.aQ = 1/h := by simp only [P,profile]; ring
  refine ⟨h₁,rfl,profile_den c r η hh,?_,?_,?_,?_⟩
  · intro x
    simp [P,profile,Profile.densitySlope,Profile.pvSlope,cosSeries,sub_eq_add_neg]
  · simpa [P,profile,cosCost] using hi.1
  · simpa [P,profile,cosCost] using hi.2
  · rw [h₁,profile_cost c r η hh]
    ring

theorem onset_initial_slope (E K : ℝ) (he : 0 < E) (hk : 0 < K) :
    Onset.ceiling E K 0 = 1 ∧
    Tendsto (fun h => (Onset.ceiling E K h-1)/h) (𝓝[>] 0) (𝓝 (2/E)) := by
  refine ⟨by simp [Onset.ceiling],?_⟩
  let f := fun h : ℝ => 8/((E+h)*(1+√(1-8*K*h))^2)
  have hc : ContinuousAt f 0 := by
    unfold f
    refine continuousAt_const.div (by fun_prop) ?_
    simp only [mul_zero,sub_zero,Real.sqrt_one,add_zero]
    positivity
  have heq : f 0 = 2/E := by
    simp only [f,mul_zero,sub_zero,Real.sqrt_one,add_zero]
    field_simp
    norm_num
  rw [← heq]
  apply (hc.continuousWithinAt (s := Ioi 0)).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (by positivity : (0:ℝ) < 1/(8*K)))] with h hh hu
  have hh' : 0 < h := hh
  have hx : 0 ≤ 1-8*K*h := sub_nonneg.mpr ((le_div_iff₀' (by positivity)).mp hu.le)
  rw [Onset.ceiling,rationalized hk hx]
  unfold f
  field_simp
  ring

end Transport.Proofs
end
