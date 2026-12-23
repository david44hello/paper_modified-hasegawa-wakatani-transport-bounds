/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ProfileIntegrals
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace Transport.Proofs
open MeasureTheory


/-- The two physical drives on the 32 ray use a common diffusivity.
B1 here is at the true drive, before any upward rational approximation. -/
theorem physical_drive_ratio (x y : Params)
    (hx : B2.At x (16/5)) (hy : B1.At y (√(512/5))) :
    x.D = y.D ∧ x.G = 32*√(x.α*x.D) ∧ y.G = 32*√(y.α*y.D) ∧
    y.G / x.G = √10 := by
  have h₁ : x.D = 1/1000 := by norm_num [hx.2.1,B2]
  have h₂ : y.D = 1/1000 := by norm_num [hy.2.1,B1]
  have ha : x.α = 10 := by norm_num [hx.2.2.1,B2]
  have hb : y.α = 100 := by norm_num [hy.2.2.1,B1]
  rw [h₁,h₂,ha,hb,hx.2.2.2.2,hy.2.2.2.2]
  refine ⟨rfl,?_,?_,?_⟩
  all_goals
    rw [← pow_left_inj₀ (by positivity) (by positivity) (by decide : 2 ≠ (0:ℕ))]
    norm_num [mul_pow,div_pow,Real.sq_sqrt]

/-- Parameter conversion for the four resolution tests on the 100 ray. -/
theorem resolution_drives (c : Params) (he : c.μ = c.D) (hd : c.D = 1/1000)
    (hL : c.Ly = 2*π) (hg : c.G = 100*√(c.α*c.D)) :
    (c.R = 100 → c.α = 1/10 ∧ c.G = 1) ∧
    (c.R = 1000 → c.α = 1 ∧ c.G = √10) ∧
    (c.R = 10000 → c.α = 10 ∧ c.G = 10 ∧ B3.At c B3.G) ∧
    (c.R = 100000 → c.α = 100 ∧ c.G = √1000 ∧ B1.At c (√1000) ∧
      c.G ∈ Ioo (31615/1000:ℝ) (31625/1000)) := by
  have hR : c.R = c.α*1000 := by rw [Params.R,he,hd]; ring
  have h2 : c.G^2 = c.R/100 := by
    have ha := c.coupling_nonneg
    rw [hg,hd,hR,mul_pow,Real.sq_sqrt (by positivity)]
    ring
  have hg' := c.drop_pos
  refine ⟨fun h => ⟨by linarith,?_⟩,fun h => ⟨by linarith,?_⟩,?_,?_⟩
  · nlinarith
  · rw [← pow_left_inj₀ hg'.le (by positivity) (by decide : 2 ≠ (0:ℕ)),
      Real.sq_sqrt (by norm_num)]
    linarith
  · intro h
    have ha : c.α = 10 := by linarith
    have hG : c.G = 10 := by nlinarith
    exact ⟨ha,hG,by norm_num [Fixture.At,B3,hG,hL,he,hd,ha]⟩
  · intro h
    have ha : c.α = 100 := by linarith
    have hG : c.G = √1000 := by
      rw [← pow_left_inj₀ hg'.le (by positivity) (by decide : 2 ≠ (0:ℕ)),
        Real.sq_sqrt (by norm_num)]
      linarith
    refine ⟨ha,hG,by norm_num [Fixture.At,B1,hG,hL,he,hd,ha],?_⟩
    constructor <;> nlinarith

/-- The two constant slopes and the individual cosine costs in the search. -/
theorem search_tone_cost (P : Profile) (c : Params) (j : ℕ) (hj : 1 ≤ j) :
    (P.aE+P.aQ)*c.G^2-P.lam*c.G = c.G*P.den c ∧
    (∫ x in (0:ℝ)..1, Real.cos ((j:ℝ)*π*x)^2) = 1/2 := by
  constructor
  · unfold Profile.den
    ring
  · simpa only [Master.tone,Int.cast_natCast,sq,↓reduceIte] using
      Master.orthogonal_tones j j hj hj

end Transport.Proofs
end
