/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Excursion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace Transport.Proofs.Clip

private lemma smaller {μ a b x X : ℝ} (hm : 0 < μ) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (h : x ≤ X) (hbnd : μ*X^2 ≤ a*X+b) :
    μ*x^2 ≤ a*x+b := by
  rcases le_total (μ*x) a with hsmall|hbig
  · linarith only [mul_le_mul_of_nonneg_right hsmall hx,hb]
  · have he : (μ*x-a)*x ≤ (μ*X-a)*X :=
      mul_le_mul (sub_le_sub (mul_le_mul_of_nonneg_left h hm.le) le_rfl) h hx
        (sub_nonneg.mpr (hbig.trans (mul_le_mul_of_nonneg_left h hm.le)))
    linarith only [he,hbnd]

/-- A fixed scalar witness can be chosen without asserting convergence
of the gradients of the smooth approximations. -/
theorem limit_bound {μ κ G q a b : ℝ} (hm : 0 < μ) (hk : 0 < κ) (hb : 0 ≤ b)
    (h : ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, 0 ≤ X ∧ μ*X^2 ≤ a*X+b ∧ q ≤ G/2+ε+X/κ) :
    ∃ x : ℝ, 0 ≤ x ∧ μ*x^2 ≤ a*x+b ∧ q ≤ G/2+x/κ := by
  let f (ε : ℝ) := max 0 ((q-(G/2+ε))*κ)
  have hf : Continuous f := by unfold f; fun_prop
  refine ⟨f 0, le_max_left _ _, ?_, ?_⟩
  · have ht : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (f 0)) := hf.continuousWithinAt
    apply le_of_tendsto_of_tendsto ((ht.pow 2).const_mul μ) ((ht.const_mul a).add_const b)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨X,hX,hbnd,hq⟩ := h ε hε
    have hx : f ε ≤ X := max_le hX ((le_div_iff₀ hk).mp (sub_le_iff_le_add'.mpr hq))
    exact smaller hm hb (le_max_left _ _) hx hbnd
  · rw [← sub_le_iff_le_add', le_div_iff₀ hk]
    simp [f]

theorem window_clip {c : Params} {u : Fields} (hu : Solution c u .stressFree)
    {T : ℝ} (hT : 0 < T) :
    ∃ x : ℝ, 0 ≤ x ∧ c.μ*x^2 ≤ |c.μ-c.D| * gradRms c u.n T*x + normSq c (u.pv c) 0/T ∧
      rms c (fluct c (u.pv c)) T ≤ c.G/2+x/c.κ := by
  have hk : 0 < c.κ := by unfold Params.κ; positivity
  apply limit_bound c.visc_pos hk (div_nonneg (normSq_nonneg _ _ _) hT.le)
  intro ε he
  exact ⟨_,sqrt_nonneg _,clip_energy hu he hT,clip_variance hu he hT⟩

end Transport.Proofs.Clip
end
