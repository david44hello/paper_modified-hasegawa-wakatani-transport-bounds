/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.FieldCalculus
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Algebra.Field.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section
noncomputable section
open Set Filter
open scoped Topology
namespace Transport.Proofs

private lemma maximum_second {f g : ℝ → ℝ} {x z : ℝ}
    (hm : IsLocalMax f x) (hdl : ∀ᶠ r in 𝓝 x, HasDerivAt f (g r) r)
    (hdg : HasDerivAt g z x) : g x = 0 ∧ z ≤ 0 := by
  have hd := hdl.self_of_nhds
  have heq : deriv f =ᶠ[𝓝 x] g := hdl.mono fun _ hr => hr.deriv
  refine ⟨hm.hasDerivAt_eq_zero hd, ?_⟩
  by_contra! hz
  have hd2 : 0 < deriv (deriv f) x := by rw [heq.deriv_eq, hdg.deriv]; exact hz
  have hmin := isLocalMin_of_deriv_deriv_pos hd2 hm.deriv_eq_zero hd.continuousAt
  have hc : f =ᶠ[𝓝 x] (fun _ => f x) := by
    filter_upwards [hm, hmin] with r h₁ h₂ using le_antisymm h₁ h₂
  rw [hc.deriv.deriv_eq] at hd2
  simp at hd2

private lemma time_slope {f : ℝ → ℝ} {x z : ℝ} (hx : 0 < x)
    (hm : ∀ r ∈ Icc 0 x, f r ≤ f x) (hd : HasDerivAt f z x) : 0 ≤ z := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx)]
    with r (hr : r < x) (hr' : 0 < r)
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm r ⟨hr'.le,hr.le⟩)) (sub_nonpos.mpr hr.le)

/-- A barrier with arbitrarily small positive slope rules out a first escape.
The maximizing time may be the right endpoint of the time interval. -/
theorem signed_bound {c : Params} {q φ : Field} (hq : smooth q)
    (hper : ∀ t ≥ 0, ∀ x ∈ Icc (0:ℝ) 1, Function.Periodic (q t x) c.Ly)
    (heq : ∀ t > 0, ∀ x ∈ Ioo (0:ℝ) 1, ∀ y,
      dt q t x y + jac φ q t x y = c.μ * lap q t x y)
    (s M : ℝ) (hinit : ∀ x ∈ Icc (0:ℝ) 1, ∀ y, s*q 0 x y ≤ M)
    (hwall : ∀ t ≥ 0, ∀ x ∈ ({0,1} : Set ℝ), ∀ y, s*q t x y ≤ M)
    (T : ℝ) (hT : 0 ≤ T) (X : ℝ) (hX : X ∈ Icc (0:ℝ) 1) (Y : ℝ) :
    s*q T X Y ≤ M := by
  by_contra! hbad
  have hT' : 0 < T := lt_of_le_of_ne hT (fun h => by
    subst T
    exact (hinit X hX Y).not_gt hbad)
  let ε := (s*q T X Y - M)/(2*T)
  have hε : 0 < ε := div_pos (sub_pos.mpr hbad) (by positivity)
  have hεT : M < s*q T X Y - ε*T := by
    have he : ε*T = (s*q T X Y-M)/2 := by unfold ε; field_simp
    linarith
  let box := Icc 0 T ×ˢ Icc (0:ℝ) 1 ×ˢ Icc 0 c.Ly
  let v (p : ℝ × ℝ × ℝ) := s*unpack q p - ε*p.1
  have hsub : box ⊆ slab := fun p hp => ⟨hp.1.1,hp.2.1,mem_univ _⟩
  have hcompact : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hv : ContinuousOn v box :=
    ((hq.cont.mono hsub).const_mul s).sub (continuous_fst.continuousOn.const_mul ε)
  obtain ⟨⟨t,x,y⟩,⟨⟨ht,htt⟩,hx,hy⟩,hmax⟩ := hcompact.exists_isMaxOn
    ⟨(0,0,0),⟨le_rfl,hT⟩,⟨le_rfl,zero_le_one⟩,⟨le_rfl,c.period_pos.le⟩⟩ hv
  have him (r : ℝ) (hr : r ∈ Icc 0 T) (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (b : ℝ) :
      s*q r a b - ε*r ≤ s*q t x y - ε*t := by
    obtain ⟨b',hb',h⟩ := (hper r hr.1 a ha).exists_mem_Ico₀ c.period_pos b
    rw [h]
    exact hmax (show (r,a,b') ∈ box from ⟨hr,ha,hb'.1,hb'.2.le⟩)
  have high : M < s*q t x y := by
    have h := him T ⟨hT,le_rfl⟩ X hX Y
    linarith only [h,hεT,mul_nonneg hε.le ht]
  have ht' : 0 < t := lt_of_le_of_ne ht (fun h => by
    subst t
    exact (hinit x hx y).not_gt high)
  have hxi : x ∈ Ioo (0:ℝ) 1 := by
    have hn : x ∉ ({0,1} : Set ℝ) := fun h => (hwall t ht x h y).not_gt high
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hn
    exact ⟨lt_of_le_of_ne hx.1 (Ne.symm hn.1),lt_of_le_of_ne hx.2 hn.2⟩
  have htime : 0 ≤ s * dt q t x y - ε := by
    have hd := (hq.hasDt ht hx y).hasDerivAt (Ici_mem_nhds ht')
    have hder : HasDerivAt (fun r => s*q r x y - ε*r) (s*dt q t x y-ε) t := by
      simpa using! (hd.const_mul s).sub ((hasDerivAt_id' t).const_mul ε)
    exact time_slope ht' (fun r hr => him r ⟨hr.1,hr.2.trans htt⟩ x hx y) hder
  have hxm : IsLocalMax (fun a => s*q t a y) x := by
    filter_upwards [Icc_mem_nhds hxi.1 hxi.2] with a ha
    exact (sub_le_sub_iff_right (ε*t)).mp (him t ⟨ht,htt⟩ a ha y)
  have hym : IsLocalMax (fun b => s*q t x b) y :=
    Eventually.of_forall fun b => (sub_le_sub_iff_right (ε*t)).mp (him t ⟨ht,htt⟩ x hx b)
  have hxder : ∀ᶠ a in 𝓝 x,
      HasDerivAt (fun r => s*q t r y) (s*dx q t a y) a := by
    filter_upwards [Ioo_mem_nhds hxi.1 hxi.2] with a ha
    exact ((hq.hasDx ht (Ioo_subset_Icc_self ha) y).hasDerivAt
      (Icc_mem_nhds ha.1 ha.2)).const_mul s
  obtain ⟨h1,h2⟩ := maximum_second (g := fun a => s*dx q t a y) hxm hxder
    (((hq.dx.hasDx ht hx y).hasDerivAt (Icc_mem_nhds hxi.1 hxi.2)).const_mul s)
  obtain ⟨h3,h4⟩ := maximum_second (g := fun b => s*dy q t x b) hym
    (Eventually.of_forall fun b => (hq.hasDy ht hx b).const_mul s) ((hq.dy.hasDy ht hx y).const_mul s)
  have hf := congrArg (s * ·) (heq t ht' x hxi y)
  dsimp [jac,lap] at hf h1 h3
  linarith only [htime,hε,hf,congrArg (dx φ t x y * ·) h3,
    congrArg (dy φ t x y * ·) h1,mul_nonpos_of_nonneg_of_nonpos c.visc_pos.le (add_nonpos h2 h4)]

end Transport.Proofs
end
