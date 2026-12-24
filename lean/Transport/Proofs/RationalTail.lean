/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.TailEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
open Real
namespace Transport.Proofs.RationalTest

def size (a : List (ℕ × ℚ)) : ℚ := (a.map (fun e => |e.2|)).sum

def lo (k L : ℕ) : ℚ :=
  ((L:ℚ)+1)^2 * (9869604401089358618/1000000000000000000) + (k:ℚ)^2

def hi (k L : ℕ) : ℚ :=
  ((L:ℚ)+1)^2 * (9869604401089358619/1000000000000000000) + (k:ℚ)^2

def ratio (k L : ℕ) := (k:ℚ) / lo k L

def loss (f : Fixture) (s : ℚ) := f.aE*f.cφ*f.ν + f.cζ*f.ν*s

def diagN (f : Fixture) (s t : ℚ) :=
  f.aE*(f.ν*s+f.α) + loss f s + f.cζ*f.α - 2*t*(f.aE*size f.a)

def diagQ (f : Fixture) (s t : ℚ) :=
  f.aQ*f.ν*s + f.γ*(1-size f.p) + loss f s - 2*t*(f.aQ*size f.b)

def mixed (f : Fixture) (s S t : ℚ) :=
  loss f S + f.cζ*f.α/2 + f.aE*f.α*(1+f.cφ)/(2*s) +
    t*(|-f.aE*f.G+f.lam/2-f.aQ*f.G| + f.aE*size f.a + f.aQ*size f.b)

def charge (f : Fixture) (t : ℚ) :=
  f.γ*size f.p + 4*t*(f.aE*size f.a + f.aQ*size f.b)

def floorAt (f : Fixture) (k L : ℕ) (t : ℚ) :=
  let a := diagN f (lo k L) t
  let b := diagQ f (lo k L) t
  let g := mixed f (lo k L) (hi k L) t
  if 0 < a ∧ 0 < b then (a*b-g^2)/(a+b) else 0

def reserve (f : Fixture) (k L : ℕ) := floorAt f k L (ratio k L)

def passes (f : Fixture) (k J d L : ℕ) (m : ℚ) : Bool :=
  let D := reserve f k J
  let E := reserve f k L
  let H := charge f (ratio k (J-d))
  decide (L+d ≤ J ∧ 0 < D ∧ 0 < E ∧ 0 ≤ m ∧ m ≤ E ∧ H^2 ≤ (E-m)*D)

lemma size_real (a : List (ℕ × ℚ)) : (size a:ℝ) = amplitude (scaleHarmonics 1 a) := by
  induction a with
  | nil => simp [size,amplitude,scaleHarmonics]
  | cons x xs ih =>
    simp only [size,amplitude,scaleHarmonics,List.map_cons,List.sum_cons,
      Rat.cast_add,Rat.cast_abs,one_mul] at ih ⊢
    rw [ih]

lemma lo_pos (k L : ℕ) : 0 < (lo k L:ℝ) := by
  unfold lo
  push_cast
  positivity

lemma limits (k L : ℕ) :
    (lo k L:ℝ) ≤ spectrum (L+1) k ∧ spectrum (L+1) k ≤ (hi k L:ℝ) := by
  unfold lo hi spectrum
  rw [mul_pow]
  push_cast
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left Tail.pi_enclosure.1 (sq_nonneg _)) le_rfl,
    add_le_add (mul_le_mul_of_nonneg_left Tail.pi_enclosure.2 (sq_nonneg _)) le_rfl⟩

lemma ratio_le (k L : ℕ) : Tail.ratio k L ≤ (ratio k L:ℝ) := by
  rw [Tail.ratio,ratio,Rat.cast_div,Rat.cast_natCast]
  exact div_le_div_of_nonneg_left (by positivity) (lo_pos _ _) (limits _ _).1

lemma diagN_real (f : Fixture) (c : Params) (hc : f.At c f.G) (s t : ℚ) :
    (diagN f s t:ℝ) = (f.profile 1).tailA c s t := by
  simp only [diagN,loss,Profile.tailA,Profile.commonLoss,Fixture.profile,hc.2.1,hc.2.2.1,
    Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,size_real]

lemma diagQ_real (f : Fixture) (c : Params) (hc : f.At c f.G) (s t : ℚ) :
    (diagQ f s t:ℝ) = (f.profile 1).tailB c s t := by
  simp only [diagQ,loss,Profile.tailB,Profile.commonLoss,Fixture.profile,hc.2.1,
    Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one,size_real]

lemma mixed_real (f : Fixture) (c : Params) (hc : f.At c f.G) (s S t : ℚ) :
    (mixed f s S t:ℝ) = Tail.topCross (f.profile 1) c s S t := by
  simp only [mixed,loss,Tail.topCross,Profile.commonLoss,Fixture.profile,hc.2.1,hc.2.2.1,hc.2.2.2.2,
    Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one,Rat.cast_div,Rat.cast_neg,
    Rat.cast_abs,size_real,one_mul]

lemma charge_real (f : Fixture) (t : ℚ) :
    (charge f t:ℝ) = Tail.charge (f.profile 1) t := by
  simp only [charge,Tail.charge,Fixture.profile,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,size_real]

lemma safe (f : Fixture) (c : Params) (hc : f.At c f.G) (hf : (f.profile 1).Valid)
    (k L : ℕ) (t : ℚ) (r : ℝ) (hr : 0 ≤ r) (ht : r ≤ t) (hp : 0 < floorAt f k L t) :
    (f.profile 1).TailTest c (spectrum (L+1) k) r ∧ (floorAt f k L t:ℝ) ≤
      (f.profile 1).tailMargin c (spectrum (L+1) k) r := by
  unfold floorAt at hp ⊢
  dsimp only at hp ⊢
  split at hp
  · rename_i h
    rw [ite_eq_left h]
    have hn : 0 < (diagN f (lo k L) t : ℝ) := by exact_mod_cast h.1
    have hq : 0 < (diagQ f (lo k L) t : ℝ) := by exact_mod_cast h.2
    have hd := (fun z : ℚ => (show 0 < z → 0 < (z:ℝ) from Rat.cast_pos.mpr)) _ hp
    simp only [Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_pow,diagN_real f c hc,
      diagQ_real f c hc,mixed_real f c hc] at hn hq hd ⊢
    exact Tail.envelope _ c hf (lo_pos _ _) (limits _ _).1 (limits _ _).2 hr ht hn hq hd
  · exact (lt_irrefl _ hp).elim

end Transport.Proofs.RationalTest
