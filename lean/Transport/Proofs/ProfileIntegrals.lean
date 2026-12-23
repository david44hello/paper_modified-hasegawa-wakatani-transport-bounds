/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Master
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

def tone (j : ℤ) (x : ℝ) := Real.cos ((j:ℝ)*π*x)

lemma tone_cont (j : ℤ) : Continuous (tone j) := by unfold tone; fun_prop

lemma tone_integral (j : ℤ) :
    (∫ x in (0:ℝ)..1, tone j x) = if j = 0 then 1 else 0 := by
  by_cases hj : j = 0
  · simp [hj,tone]
  have h : (j:ℝ)*π ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hj) Real.pi_pos.ne'
  unfold tone
  rw [intervalIntegral.integral_comp_mul_left Real.cos h, integral_cos]
  simp [hj,Real.sin_int_mul_pi]

lemma two_tones (j k : ℤ) :
    (∫ x in (0:ℝ)..1, 2*(tone j x*tone k x)) =
      (∫ x in (0:ℝ)..1, tone (j-k) x) + ∫ x in (0:ℝ)..1, tone (j+k) x := by
  rw [← intervalIntegral.integral_add ((tone_cont _).intervalIntegrable _ _)
    ((tone_cont _).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro x _
  dsimp only [tone]
  rw [← mul_assoc,Real.two_mul_cos_mul_cos]
  push_cast
  ring_nf

lemma orthogonal_tones (j k : ℕ) (hj : 0 < j) (hk : 0 < k) :
    (∫ x in (0:ℝ)..1, tone j x * tone k x) = if j = k then 1/2 else 0 := by
  have h := two_tones (j:ℤ) (k:ℤ)
  rw [intervalIntegral.integral_const_mul,tone_integral,tone_integral] at h
  have hne : (j:ℤ)+k ≠ 0 := by omega
  by_cases he : j = k
  · subst k
    simp only [sub_self,↓reduceIte,hne,add_zero] at h ⊢
    linarith
  · have hs : (j:ℤ)-k ≠ 0 := by omega
    simp only [he,hne,hs,↓reduceIte,add_zero] at h ⊢
    linarith

lemma series_cons (e : ℕ × ℝ) (a : Harmonics) (x : ℝ) :
    cosSeries (e::a) x = e.2*tone e.1 x + cosSeries a x := by
  simp [cosSeries,tone]

lemma series_cont (a : Harmonics) : Continuous (cosSeries a) := by
  induction a with
  | nil => simpa only [show cosSeries [] = (fun _ => 0) by funext x; simp [cosSeries]]
      using (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))
  | cons e a ih =>
    rw [funext (series_cons e a)]
    exact (continuous_const.mul (tone_cont _)).add ih

private lemma tail_valid {e : ℕ × ℝ} {a : Harmonics} (h : harmonicsValid (e::a)) :
    harmonicsValid a :=
  ⟨(List.nodup_cons.mp h.1).2,fun j hj => h.2 j (List.mem_cons_of_mem e hj)⟩

lemma series_integral {a : Harmonics} (h : harmonicsValid a) :
    (∫ x in (0:ℝ)..1, cosSeries a x) = 0 := by
  induction a with
  | nil => simp [cosSeries]
  | cons e a ih =>
    have he : (e.1:ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (h.2 e (by simp)).ne'
    simp_rw [series_cons]
    rw [intervalIntegral.integral_add (((tone_cont _).intervalIntegrable _ _).const_mul _)
      ((series_cont _).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
      tone_integral,ih (tail_valid h)]
    simp only [he,↓reduceIte,mul_zero,add_zero]

lemma tone_series {a : Harmonics} (h : harmonicsValid a) {j : ℕ} (hj : 0 < j)
    (hne : j ∉ a.map Prod.fst) :
    (∫ x in (0:ℝ)..1, tone j x * cosSeries a x) = 0 := by
  induction a with
  | nil => simp [cosSeries]
  | cons e a ih =>
    have he := h.2 e (by simp)
    simp only [List.map_cons,List.mem_cons,not_or] at hne
    simp_rw [series_cons,mul_add,mul_left_comm (tone j _) e.2]
    have hu : Continuous (fun x => tone j x * tone e.1 x) := (tone_cont _).mul (tone_cont _)
    have hv : Continuous (fun x => tone j x * cosSeries a x) := (tone_cont _).mul (series_cont _)
    rw [intervalIntegral.integral_add ((hu.intervalIntegrable _ _).const_mul _)
      (hv.intervalIntegrable _ _),intervalIntegral.integral_const_mul,orthogonal_tones j e.1 hj he,
      ih (tail_valid h) hne.2]
    simp [hne.1]

private lemma square_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : (∫ x in (0:ℝ)..1, f x*g x) = 0) (a : ℝ) :
    (∫ x in (0:ℝ)..1, (a*f x + g x)^2) =
      a^2 * (∫ x in (0:ℝ)..1, f x * f x) + ∫ x in (0:ℝ)..1, g x^2 := by
  have h1 : IntervalIntegrable (fun x => f x*f x) volume 0 1 := (hf.mul hf).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x => f x*g x) volume 0 1 := (hf.mul hg).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun x => g x^2) volume 0 1 := (hg.pow 2).intervalIntegrable _ _
  have he (x : ℝ) : (a*f x + g x)^2 = a^2*(f x*f x) + (2*a)*(f x*g x) + g x^2 := by ring
  simp_rw [he]
  rw [intervalIntegral.integral_add ((h1.const_mul _).add (h2.const_mul _)) h3,
    intervalIntegral.integral_add (h1.const_mul _) (h2.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hfg,mul_zero,add_zero]

lemma series_cost {a : Harmonics} (h : harmonicsValid a) :
    (∫ x in (0:ℝ)..1, cosSeries a x ^ 2) = cosCost a := by
  induction a with
  | nil => simp [cosSeries,cosCost]
  | cons e a ih =>
    have he := h.2 e (by simp)
    have ht := tail_valid h
    have hn : e.1 ∉ a.map Prod.fst := (List.nodup_cons.mp h.1).1
    simp_rw [series_cons]
    rw [square_add (tone_cont _) (series_cont _) (tone_series ht he hn),
      orthogonal_tones e.1 e.1 he he,ih ht]
    simp only [↓reduceIte,cosCost,List.map_cons,List.sum_cons]
    ring

lemma shift_mass {a : Harmonics} (h : harmonicsValid a) (s : ℝ) :
    (∫ x in (0:ℝ)..1, s+cosSeries a x) = s := by
  rw [intervalIntegral.integral_add intervalIntegrable_const ((series_cont _).intervalIntegrable _ _),
    series_integral h,intervalIntegral.integral_const]
  simp

lemma shift_cost {a : Harmonics} (h : harmonicsValid a) (s : ℝ) :
    (∫ x in (0:ℝ)..1, (s+cosSeries a x)^2) = s^2+cosCost a := by
  have hsq := square_add (f := fun _ => 1) continuous_const (series_cont a)
    (by simpa using series_integral h) s
  simpa [series_cost h] using hsq

end Master
open Master

theorem profile_integrals (c : Params) (P : Profile) (h : P.Valid) :
    (∫ x in (0:ℝ)..1, P.densitySlope c x) = -c.G ∧
    (∫ x in (0:ℝ)..1, P.pvSlope c x) = c.G ∧
    (∫ x in (0:ℝ)..1, P.weight x) = 1 ∧
    (∫ x in (0:ℝ)..1, (P.densitySlope c x)^2) = c.G^2 + cosCost P.a ∧
    (∫ x in (0:ℝ)..1, (P.pvSlope c x)^2) = c.G^2 + cosCost P.b := by
  obtain ⟨_,_,_,_,_,ha,hb,hp,_⟩ := h
  refine ⟨shift_mass ha _,shift_mass hb _,shift_mass hp _,?_,shift_cost hb _⟩
  simpa only [Profile.densitySlope,neg_sq] using! shift_cost ha (-c.G)

end Transport.Proofs
