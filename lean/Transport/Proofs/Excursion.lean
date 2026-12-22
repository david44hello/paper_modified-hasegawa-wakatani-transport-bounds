/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ClipTest
public import Transport.Proofs.Gradient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Transport.Proofs.Clip

variable {c : Params} {u : Fields} {ε T t : ℝ} {q : Field}

lemma store_mean_bounds (hu : Solution c u .stressFree) (he : 0 < ε) (ht : 0 ≤ t) :
    0 ≤ mean c (stored c u ε) t ∧ mean c (stored c u ε) t ≤ normSq c (u.pv c) t := by
  have hq := pv_smooth hu
  have hs : smooth (stored c u ε) := smooth_comp (store_smooth c.G ε) hq
  constructor
  · exact mean_nonneg c fun _ _ _ => (store_bounds c.drop_pos he _).1
  · rw [normSq, ← sub_nonneg, ← mean_sub (hq.mul hq) hs c ht]
    apply mean_nonneg
    intro x _ y
    exact sub_nonneg.mpr (by simpa only [sq] using! (store_bounds c.drop_pos he (u.pv c t x y)).2)

lemma clip_energy (hu : Solution c u .stressFree) (he : 0 < ε) (hT : 0 < T) :
    c.μ * gradRms c (test c u ε) T ^ 2 ≤
      |c.μ - c.D| * gradRms c u.n T * gradRms c (test c u ε) T + normSq c (u.pv c) 0/T := by
  let r := test c u ε
  let b := stored c u ε
  let q := u.pv c
  have hq : smooth q := pv_smooth hu
  have hb : smooth b := smooth_comp (store_smooth _ _) hq
  have hr : smooth r := test_smooth hu ε
  have hn := hu.density_smooth
  have hj := (hr.mul hq.lap).mean_cont c
  have hk := (hr.mul hn.lap).mean_cont c
  have heq : c.μ*corr c r (lap q) T + (c.μ-c.D)*corr c r (lap u.n) T =
      (mean c b T - mean c b 0)/T := by
    unfold corr
    rw [← avg_mul, ← avg_mul (c.μ-c.D), ← avg_add (hj.const_mul _) (hk.const_mul _) hT, avg]
    congr 1
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
      ((hb.mean_cont c).mono Icc_subset_Ici_self)
      (fun _ hx => transported hu ε hx.1) (time_int ((hj.const_mul _).add (hk.const_mul _)) hT)
  have hdiff : corr c r (lap q) T ≤ -avg (gradSq c r) T := by
    have h := avg_mono hj ((grad_cont hr c).const_mul (-1))
      (fun t ht => by simpa using! clip_loss hu he ht.le) hT
    rw [avg_mul, neg_one_mul] at h
    exact h
  have hforce : (c.μ-c.D)*corr c r (lap u.n) T ≤
      |c.μ-c.D| * gradRms c u.n T * gradRms c r T := by
    have h1 := abs_lap_le hr hn (test_periodic hu ε) hu.periodicN ((test_wall hu he).mul _) hT
    apply (le_abs_self _).trans
    rw [abs_mul, mul_assoc, mul_comm (gradRms c u.n T)]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have hl : -normSq c q 0 ≤ mean c b T - mean c b 0 := by
    have h1 : 0 ≤ mean c b T := (store_mean_bounds hu he hT.le).1
    have h2 : mean c b 0 ≤ normSq c q 0 := (store_mean_bounds hu he le_rfl).2
    linarith
  have h0 := div_le_div_of_nonneg_right hl hT.le
  rw [neg_div] at h0
  rw [gradRms_sq _ _ hT]
  dsimp only [r,q,b] at heq hforce h0 hdiff
  linarith only [heq, hforce, h0, mul_le_mul_of_nonneg_left hdiff c.visc_pos.le]

private lemma rms_cap {C : ℝ} (c : Params) (hf : Regular q) (hT : 0 < T)
    (hC : 0 ≤ C) (h : ∀ t x y, |q t x y| ≤ C) :
    rms c q T ≤ C := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨hC,?_⟩
  change avg (normSq c q) T ≤ C^2
  have hreg := regular_norm_cont hf c
  have hu (t : ℝ) (ht : 0 < t) : normSq c q t ≤ C^2 := by
    let k : Field := fun _ _ _ => C^2
    have hm : mean c k t = C^2 := by
      have hp := c.period_pos
      simp only [mean,zonal,k,intervalIntegral.integral_const, sub_zero,smul_eq_mul,one_mul]
      field_simp
    rw [← hm,normSq,← sub_nonneg,← regular_sub
      (show Regular k from continuousOn_const) (hf.prod hf) c ht.le]
    apply mean_nonneg
    intro x _ y
    have e := pow_le_pow_left₀ (abs_nonneg _) (h t x y) 2
    rw [sq_abs, sq (q t x y)] at e
    exact sub_nonneg.mpr e
  exact (avg_mono hreg (continuousOn_const (c := C^2)) hu hT).trans_eq (avg_const _ hT)

lemma clip_variance (hu : Solution c u .stressFree) (he : 0 < ε) (hT : 0 < T) :
    rms c (fluct c (u.pv c)) T ≤ c.G/2 + ε + gradRms c (test c u ε) T / c.κ := by
  let r := test c u ε
  let q := u.pv c
  let v := fluct c q
  let a : Field := fun _ _ _ => -(c.G/2)
  have hq : Regular q := (pv_smooth hu).cont
  have hr : Regular r := (test_smooth hu ε).cont
  have hv : Regular v := hq.project c
  have ha : Regular a := continuousOn_const
  have hh : rms c (q-r-a) T ≤ c.G/2+ε := by
    apply rms_cap c ((hq.diff hr).diff ha) hT (by have := c.drop_pos; positivity)
    intro t x y
    simp only [Pi.sub_apply,a,sub_neg_eq_add]
    exact remainder c.drop_pos he (q t x y)
  have hz : corr c a v T = 0 := by
    have heq : fluct c a = 0 := by
      funext t x y
      have hp := c.period_pos
      simp only [fluct,zonal,a,intervalIntegral.integral_const,sub_zero,smul_eq_mul,
        mul_div_cancel_left₀ _ hp.ne',sub_self,Pi.zero_apply]
    unfold v
    rw [projected_corr c ha hq hT, heq]
    simp [corr,mean,zonal,avg]
  have hc := corr_le c ((hq.diff hr).diff ha) hv hT
  rw [corr_sub c (hq.diff hr) ha hv hT, corr_sub c hq hr hv hT, hz, sub_zero] at hc
  have hid : corr c q v T = (rms c v T)^2 := by
    rw [rms_sq c _ hT]
    exact projected_corr c hq hq hT
  have hr' : corr c r v T ≤ gradRms c r T / c.κ * rms c v T := by
    rw [show corr c r v T = corr c (fluct c r) v T from projected_corr c hr hq hT]
    exact (corr_le c (hr.project c) hv hT).trans (mul_le_mul_of_nonneg_right
      (projected_rms (test_smooth hu ε) (test_wall hu he) (test_periodic hu ε) hT) (rms_nonneg _ _ _))
  change rms c v T ≤ c.G/2+ε+gradRms c r T/c.κ
  rcases (rms_nonneg c v T).eq_or_lt with hzero|hpos
  · rw [← hzero]
    have hg := c.drop_pos
    unfold gradRms Params.κ
    positivity
  apply le_of_mul_le_mul_right _ hpos
  linarith only [hid,hc,hr',mul_le_mul_of_nonneg_right hh hpos.le]

end Transport.Proofs.Clip
end
