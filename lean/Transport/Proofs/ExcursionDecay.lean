/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ProfileIntegrals
public import Transport.Proofs.Enstrophy
public import Transport.Proofs.Decay
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Transport.Proofs
namespace Master

open Clip
variable {G ε t : ℝ} {c : Params} {u : Fields}

private lemma store_lower (hg : 0 < G) (he : 0 < ε) (x : ℝ) :
    excursion G ε x ^ 2 ≤ 2 * storage G ε x := by
  let F (x : ℝ) := 2*storage G ε x - excursion G ε x ^ 2
  let D (x : ℝ) := 2*excursion G ε x * (1 - Clip.slope G ε x)
  have hD (z : ℝ) : HasDerivAt F (D z) z := by
    convert! ((store_deriv G ε z).const_mul 2).sub ((exc_deriv G ε z).pow 2) using 1
    unfold D
    norm_num
    ring
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun z => (hD z).continuousAt
  have hz : F 0 = 0 := by simp [F,storage,primitive,exc_zero he (show (0:ℝ) ∈ Icc (-G) 0 by
    exact ⟨by linarith,le_rfl⟩)]
  rw [← sub_nonneg]
  change 0 ≤ F x
  rw [← hz]
  rcases le_total 0 x with hx|hx
  · have hm : MonotoneOn F (Ici 0) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) hc.continuousOn
        (fun z _ => (hD z).hasDerivWithinAt)
      intro z hz'
      have hz0 : 0 ≤ z := interior_subset hz'
      have hn : 0 ≤ excursion G ε z := by
        rw [excursion,excess_zero he (by linarith : -G-z ≤ 0),sub_zero]
        exact (excess_bounds he hz0).1
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (slope_bounds hg he z).2)
    exact hm le_rfl hx hx
  · have hm : AntitoneOn F (Iic 0) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic _) hc.continuousOn
        (fun z _ => (hD z).hasDerivWithinAt)
      intro z hz'
      have hz0 : z ≤ 0 := mem_Iic.mp (interior_subset hz')
      have hn : excursion G ε z ≤ 0 := by
        rw [excursion,excess_zero he hz0,zero_sub,neg_nonpos]
        rcases le_total 0 (-G-z) with hh|hh
        · exact (excess_bounds he hh).1
        · rw [excess_zero he hh]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hn)
        (sub_nonneg.mpr (slope_bounds hg he z).2)
    exact hm hx le_rfl hx

private lemma store_middle (he : 0 < ε) {x : ℝ} (hx : x ∈ Icc (-G) 0) :
    storage G ε x = 0 := by
  unfold storage primitive
  rw [intervalIntegral.integral_symm]
  have hz : (∫ z in x..0, excursion G ε z) = ∫ _ in x..0, (0:ℝ) :=
    intervalIntegral.integral_congr_Ioo_of_le hx.2 fun _ hz =>
      exc_zero he ⟨hx.1.trans hz.1.le,hz.2.le⟩
  simp [hz]

private lemma store_upper (hg : 0 < G) (he : 0 < ε) (x : ℝ) :
    storage G ε x ≤ 2*(excursion G ε x ^ 2 + ε^2) := by
  rcases le_total 0 x with hx|hx
  · have h : x ≤ excursion G ε x + ε := by
      rw [excursion,excess_zero he (by linarith : -G-x ≤ 0),sub_zero]
      linarith only [(excess_bounds he hx).2.2]
    apply (store_bounds hg he x).2.trans
    nlinarith only [pow_le_pow_left₀ hx h 2,sq_nonneg (excursion G ε x-ε)]
  rcases le_total (-G) x with hl|hl
  · rw [store_middle he ⟨hl,hx⟩]; positivity
  have h : 0 ≤ -G-x := by linarith
  have hd := (exc_smooth G ε).continuous.intervalIntegrable (μ := volume)
  have hp : storage G ε x ≤ (-G-x)^2 := by
    have hi := intervalIntegral.integral_mono_on hl
      (intervalIntegrable_const (c := x+G)) (hd x (-G)) (by
        intro z hz
        rw [excursion,excess_zero he (by linarith [hz.2] : z ≤ 0),zero_sub]
        linarith only [hz.1,(excess_bounds he (sub_nonneg.mpr hz.2)).2.1])
    rw [intervalIntegral.integral_const,smul_eq_mul] at hi
    have heq := intervalIntegral.integral_add_adjacent_intervals (hd x (-G)) (hd (-G) 0)
    have hz := store_middle he (show -G ∈ Icc (-G) 0 from ⟨le_rfl,by linarith⟩)
    unfold storage primitive at hz ⊢
    rw [intervalIntegral.integral_symm] at hz ⊢
    linarith only [hi,heq,hz]
  have hs : -G-x ≤ ε-excursion G ε x := by
    rw [excursion,excess_zero he hx]
    linarith only [(excess_bounds he h).2.2]
  exact hp.trans (by nlinarith only [pow_le_pow_left₀ h hs 2,sq_nonneg (excursion G ε x+ε)])

def flat (a : ℝ) : Field := fun _ _ _ => a

lemma flat_regular (a : ℝ) : Regular (flat a) := continuousOn_const

lemma mean_flat (c : Params) (a t : ℝ) : mean c (flat a) t = a := by
  simp only [mean,zonal,flat,intervalIntegral.integral_const,sub_zero,smul_eq_mul,one_mul,
    mul_div_cancel_left₀ _ c.period_pos.ne']

lemma mean_compare {f g : Field} (hf : Regular f) (hg : Regular g) (c : Params) (ht : 0 ≤ t)
    (hh : ∀ x ∈ Icc (0:ℝ) 1, ∀ y, f t x y ≤ g t x y) :
    mean c f t ≤ mean c g t := by
  rw [← sub_nonneg,← regular_sub hg hf c ht]
  exact mean_nonneg c fun x hx y => sub_nonneg.mpr (hh x hx y)

lemma storage_energy (hu : Solution c u .stressFree) (he : 0 < ε) (ht : 0 ≤ t) :
    normSq c (test c u ε) t ≤ 2 * mean c (stored c u ε) t ∧
      mean c (stored c u ε) t ≤ 2 * (normSq c (test c u ε) t + ε^2) := by
  have hs : smooth (stored c u ε) := smooth_comp (store_smooth _ _) (pv_smooth hu)
  have hr := test_smooth hu ε
  have hrr := (hr.mul hr).cont
  constructor
  · rw [normSq,← mean_smul]
    refine mean_compare hrr (hs.smul 2).cont c ht ?_
    intro x _ y
    simpa only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,test,stored,applyField,sq] using!
      store_lower c.drop_pos he (u.pv c t x y)
  · have hq : Regular (test c u ε * test c u ε + flat (ε^2)) := hrr.add (flat_regular _)
    have h := mean_compare hs.cont (hq.scale 2) c ht (by
      intro x _ y
      simpa only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply,test,stored,flat,
        applyField,sq] using! store_upper c.drop_pos he (u.pv c t x y))
    rw [mean_smul,regular_add hrr (flat_regular _) c ht,mean_flat] at h
    exact h

def damping (c : Params) := c.μ*π^2/2

lemma damping_pos (c : Params) : 0 < damping c := by
  have h := c.visc_pos
  unfold damping; positivity

theorem excursion_decay (hu : Solution c u .stressFree) (he : c.μ = c.D)
    (hε : 0 < ε) (ht : 0 ≤ t) :
    normSq c (test c u ε) t ≤
      2 * normSq c (u.pv c) 0 * Real.exp (-(damping c)*t) + 4*ε^2 := by
  let F (s : ℝ) := mean c (stored c u ε) s - 2*ε^2
  let H (s : ℝ) := c.μ * mean c (test c u ε * lap (u.pv c)) s
  have hs : smooth (stored c u ε) := smooth_comp (store_smooth _ _) (pv_smooth hu)
  have hc : ContinuousOn F (Ici 0) := (hs.mean_cont c).sub continuousOn_const
  have hd (s : ℝ) (hh : 0 < s) : HasDerivAt F (H s) s := by
    have h := transported hu ε hh
    rw [← he,sub_self,zero_mul,add_zero] at h
    exact h.sub_const _
  have hr (s : ℝ) (hh : 0 < s) : H s + damping c * F s ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left (clip_loss hu hε hh.le) c.visc_pos.le
    have h2 := mul_le_mul_of_nonneg_left
      (poincare (test_smooth hu ε) (test_wall hu hε) c hh.le) c.visc_pos.le
    have h3 := mul_le_mul_of_nonneg_left (storage_energy hu hε hh.le).2 (damping_pos c).le
    unfold H F damping
    unfold damping at h3
    linarith only [h1,h2,h3]
  have h := exponential_of_rate hc hd hr t ht
  have h0 : F 0 ≤ normSq c (u.pv c) 0 :=
    (sub_le_self _ (by positivity)).trans (store_mean_bounds hu hε le_rfl).2
  have hb := h.trans (mul_le_mul_of_nonneg_right h0 (Real.exp_pos _).le)
  unfold F at hb
  linarith only [hb, (storage_energy hu hε ht).1]

end Master
end Transport.Proofs
