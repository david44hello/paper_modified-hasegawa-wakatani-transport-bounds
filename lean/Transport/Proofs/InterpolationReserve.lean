/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.InterpolationProfile
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped ContDiff Topology ComplexConjugate
namespace Transport.Proofs.Interpolation
open Channel

variable {f g h : Field} {c : Params} {t : ℝ} {u : Fields} {m : ℤ} {P : Profile}

variable {s k : ℝ}

def lossAt (c : Params) (s : ℝ) (n φ : ℂ) :=
  (B2.aE:ℝ) * (c.D*(s*‖n‖^2) + c.D*‖-(s:ℂ)*φ‖^2 + c.α*‖n-φ‖^2) +
  (B2.aQ:ℝ) * c.D * (s*‖-(s:ℂ)*φ-n‖^2)

lemma dissipation_floor (hc : B2.At c c.G) (hs : 10 ≤ s) (n φ : ℂ) :
    54/10000 * ‖-(s:ℂ)*φ-n‖^2 ≤ lossAt c s n φ := by
  have hE : 0 ≤ (B2.aE:ℝ) := by norm_num [B2]
  have hD := c.diff_pos
  have hα := c.coupling_nonneg
  have hpos : 0 ≤ s := by linarith
  unfold lossAt
  apply le_add_of_nonneg_of_le (by positivity)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [(parameters hc).1]
  norm_num [B2]
  linarith

private lemma work_pair (n φ : ℂ) (a : ℝ) :
    dot n (a*(φ-n)) - dot φ (a*(φ-n)) = -a*‖n-φ‖^2 := by
  simp [dot,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem reserved_loss (hc : B2.At c c.G) (hs : 0 < s)
    (hd : (57/20:ℝ)^2*k^2 ≤ (499/500:ℝ)^2*(4*dissDet c.D c.α ratio s)) (n φ : ℂ) :
    lossAt c s n φ / 500 ≤ lossAt c s n φ +
      total*(57/20)*dot n (((k:ℂ)*Complex.I)*φ) := by
  have ha : 0 < c.α := by rw [(parameters hc).2.2.1]; norm_num
  have h := coupled_mode c.diff_pos ha hs ratio_range (by norm_num : (0:ℝ) ≤ 499/500) hd n φ
  rw [work_pair] at h
  have hh := mul_le_mul_of_nonneg_left h total_pos.le
  unfold lossAt
  rw [← density_share,← pv_share]
  linarith only [hh]

private lemma mixed_low (E Q g k s : ℝ) (n φ : ℂ) :
    2*realPair (((↑(-E*g+(E+Q)*g/2):ℂ)*n) +
      ((↑(Q*g):ℂ)*(-(s:ℂ)*φ-n))) (-Complex.I*(k:ℂ)*φ) =
      (E+Q)*g*dot n (((k:ℂ)*Complex.I)*φ) := by
  simp [dot,realPair]
  ring

lemma lower_entry (c : Params) (k s : ℝ) (n φ w : ℂ) (hs : 0 < s) :
    Tail.entry (profile 0) (lower c) k s n (-(s:ℂ)*φ-n) 0 0 w =
      lossAt c s n φ + total*(57/20)*dot n (((k:ℂ)*Complex.I)*φ) := by
  have hz : n + (-(s:ℂ)*φ-n) = -(s:ℂ)*φ := by abel
  have hφ : -(-(s:ℂ)*φ)/(s:ℂ) = φ := by
    rw [div_eq_iff (Complex.ofReal_ne_zero.mpr hs.ne')]
    ring
  have hc : (B2.cφ:ℝ) = 1 := by norm_num [B2]
  have hw : (B2.cζ:ℝ) = 0 := by norm_num [B2]
  simp only [Tail.entry,profile,Fixture.profile,lower,hz,hφ,hc,hw,zero_pow (by decide : 2 ≠ 0),
    Complex.ofReal_one,mul_zero,zero_mul,add_zero,sub_zero,one_mul,mul_one,Tail.pair_self]
  unfold total
  rw [mixed_low]
  unfold lossAt
  ring

theorem entry_reserve (hc : B2.At c c.G) (i m : ℕ) (hm : 1 ≤ m) (n q w : ℂ) :
    1/100000 * ‖q‖^2 ≤
      Tail.entry (profile 0) (lower c) m (spectrum (i+1) m) n q 0 0 w := by
  let s := spectrum (i+1) m
  let φ := -(n+q)/(s:ℂ)
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hs : 10 ≤ s := by unfold s; nlinarith [spectral_floor i m]
  have hs' : 0 < s := by linarith
  have hq : -(s:ℂ)*φ-n = q := by
    have h0 := Complex.ofReal_ne_zero.mpr hs'.ne'
    unfold φ
    field_simp
    ring
  rw [← hq,lower_entry c m s n φ w hs']
  refine le_trans ?_ (reserved_loss hc hs' (determinant_margin hc i m hm) n φ)
  linarith only [dissipation_floor hc hs n φ,sq_nonneg ‖-(s:ℂ)*φ-n‖]

end Transport.Proofs.Interpolation
