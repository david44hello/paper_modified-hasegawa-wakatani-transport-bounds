/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ShortCut
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real
namespace Transport.Proofs.Tail

/-- The determinant divided by the trace is increasing separately in both
positive diagonals, and decreasing in the magnitude of the mixed term. -/
lemma determinant_mono {a b g A B G : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : a ≤ A) (hy : b ≤ B)
    (hg : 0 ≤ G) (hz : G ≤ g) :
    (a*b-g^2)/(a+b) ≤ (A*B-G^2)/(A+B) := by
  have hA := ha.trans_le hx
  have hB := hb.trans_le hy
  calc
    _ ≤ (A*b-g^2)/(A+b) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_nonneg (sub_nonneg.mpr hx) (add_nonneg (sq_nonneg b) (sq_nonneg g))]
    _ ≤ (A*B-g^2)/(A+B) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_nonneg (sub_nonneg.mpr hy) (add_nonneg (sq_nonneg A) (sq_nonneg g))]
    _ ≤ _ := div_le_div_of_nonneg_right
      (sub_le_sub_left (pow_le_pow_left₀ hg hz 2) _) (by positivity)

def topCross (P : Profile) (c : Params) (lo hi t : ℝ) :=
  P.commonLoss c hi + P.cζ*c.α/2 + P.aE*c.α*(1+P.cφ)/(2*lo) +
    t*(|-P.aE*c.G+P.lam/2-P.aQ*c.G| + P.aE*amplitude P.a + P.aQ*amplitude P.b)

lemma cross_nonneg (P : Profile) (c : Params) (hP : P.Valid) {s t : ℝ}
    (hs : 0 < s) (ht : 0 ≤ t) : 0 ≤ P.tailC c s t := by
  obtain ⟨he,hq,hb,hz,_⟩ := hP
  have hD := c.diff_pos
  have ha := c.coupling_nonneg
  have hf := amp_nonneg P.a
  have hg := amp_nonneg P.b
  unfold Profile.tailC Profile.commonLoss
  positivity

lemma envelope (P : Profile) (c : Params) (hP : P.Valid) {lo hi s t r : ℝ}
    (hp : 0 < lo) (hl : lo ≤ s) (hh : s ≤ hi) (ht : 0 ≤ t) (hr : t ≤ r)
    (ha : 0 < P.tailA c lo r) (hb : 0 < P.tailB c lo r)
    (hd : 0 < (P.tailA c lo r * P.tailB c lo r - topCross P c lo hi r ^ 2) /
      (P.tailA c lo r + P.tailB c lo r)) :
    P.TailTest c s t ∧ (P.tailA c lo r * P.tailB c lo r - topCross P c lo hi r ^ 2) /
      (P.tailA c lo r + P.tailB c lo r) ≤ P.tailMargin c s t := by
  have hc := cross_nonneg P c hP (hp.trans_le hl) ht
  obtain ⟨he,hq,hb',hz,_⟩ := hP
  have hD := c.diff_pos
  have hal := c.coupling_nonneg
  have hf := amp_nonneg P.a
  have hg := amp_nonneg P.b
  have hx : P.tailA c lo r ≤ P.tailA c s t := by
    unfold Profile.tailA Profile.commonLoss
    gcongr
  have hy : P.tailB c lo r ≤ P.tailB c s t := by
    unfold Profile.tailB Profile.commonLoss
    gcongr
  have hu : P.tailC c s t ≤ topCross P c lo hi r := by
    unfold Profile.tailC topCross Profile.commonLoss
    gcongr
  have h := determinant_mono ha hb hx hy hc hu
  refine ⟨⟨ha.trans_le hx,hb.trans_le hy,?_⟩,h⟩
  exact sub_pos.mp ((div_pos_iff_of_pos_right
    (add_pos (ha.trans_le hx) (hb.trans_le hy))).mp (hd.trans_le h))

lemma pi_enclosure :
    9869604401089358618 / (1000000000000000000 : ℝ) ≤ π^2 ∧
    π^2 ≤ 9869604401089358619 / (1000000000000000000 : ℝ) := by
  constructor
  · exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.pi_gt_d20.le 2)
  · exact le_trans (pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le 2) (by norm_num)

end Transport.Proofs.Tail
end
