/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.GridRound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Transport.Proofs.Grid
open RationalTest

variable {f : Fixture} {P : Profile} {c : Params} {s : ℤ} {r : ℝ}

lemma Coefficients.common_near (h : Coefficients f P c) (hs : Encloses s r) :
    Near (common f s) (Parity.common P c r) 9403 := by
  have h₁ := (precise h.dk).add (hs.square_bound h.ak h.ak_le)
  have h₂ := (h₁.add (hs.direct_bound h.dz h.dz_le)).add (hs.inverse_bound h.az h.az_le)
  unfold common Parity.common
  convert h₂ using 1 <;> first | norm_num1; done | ring

lemma Coefficients.extra_near (h : Coefficients f P c) (hs : Encloses s r) :
    Near (extra f s) (Parity.extra P c r) 2001 := by
  exact ((precise h.az).add (hs.inverse_bound h.ax h.ax_le)).relax (by norm_num)

lemma radial_lt {par t : ℕ} (hpar : par < 2) (ht : t < 80) : Parity.radial par t < 80 := by
  unfold Parity.radial
  omega

lemma exact_floor (p : Plan) (k : ℕ) :
    Near (p.value k) (p.floor k) 0 := by
  apply precise
  rw [Plan.floor,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,Int.cast_natCast]
  exact (mul_div_cancel₀ _ positive.ne').symm

lemma diagonal_near {p : Plan} (h : Coefficients p.f P c) {par t : ℕ} (k : ℕ)
    (hpar : par < 2) (ht : t < 80) :
    Near (diagonal p.f k (p.cut k) (p.value k) par t)
      (Parity.diag P c k (p.cut k) (p.floor k) par t) 17805 := by
  let i := Parity.radial par t
  have hs := encloses k i (radial_lt hpar ht)
  unfold diagonal Parity.diag
  dsimp only
  split
  · split
    · have hn := (hs.direct_bound h.dn h.dn_le).add (precise h.an)
      have hu := (hn.add (h.common_near hs)).add (h.extra_near hs)
      rw [mul_add P.aE,← mul_assoc P.aE]
      exact hu.relax (by norm_num)
    · have hq := (hs.direct_bound h.dq h.dq_le).add (h.common_near hs)
      have hu := (hq.add (precise h.gamma)).add (precise (h.weight i i))
      rw [mul_add P.γ,mul_one,← add_assoc]
      exact hu.relax (by norm_num)
  · exact (exact_floor p k).relax (by norm_num)

lemma above_real {k par t L u : ℕ} (h : Coefficients f P c) (hpar : par < 2) (ht : t < 80) :
    Near (above f k L par t u).1 (Parity.off P c k L par t u).re 10405 := by
  have hs := encloses k _ (radial_lt hpar ht)
  have hz : Near 0 0 10405 := by norm_num [Near]
  unfold above Parity.off
  dsimp only
  split
  · dsimp only
    split
    · exact ((h.common_near hs).add (h.extra_near hs).half).relax (by norm_num)
    · split
      · exact (precise (h.weight _ _)).relax (by norm_num)
      · exact hz
  · exact hz

lemma above_imag {k par t L u : ℕ} (h : Coefficients f P c)
    (hk : k ≤ 64) (hpar : par < 2) (ht : t < 80) (hu : u < 80) :
    Near (above f k L par t u).2 (Parity.off P c k L par t u).im 32896 := by
  let i := Parity.radial par t
  let j := Parity.radial par u
  have hs := encloses k i (radial_lt hpar ht)
  have hr := encloses k j (radial_lt hpar hu)
  have hx := hr.inverse_bound (h.speed_eq (t%2) i j) (h.speed_le _ _ _)
  have hy := hs.inverse_bound (h.speed_eq (u%2) i j) (h.speed_le _ _ _)
  unfold above Parity.off
  dsimp only
  split
  · exact ((hx.sub hy).scaleNat k).relax (by linarith only [show (k:ℝ) ≤ 64 by exact_mod_cast hk])
  · simp [Near]

end Transport.Proofs.Grid
end
