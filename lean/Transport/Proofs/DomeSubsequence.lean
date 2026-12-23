/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.DomeScalar
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace Transport.Proofs
namespace Comparison
open Neutral Stability

variable {c : Params} {r s t k R h ε : ℝ} {j m : ℕ}

variable {R g B : ℕ → ℝ} {G b : ℝ}

private lemma bounded_pair (hR : Tendsto R atTop (𝓝 0)) (hB : ∀ n, 0 < B n)
    (hs : ∀ n, (g n)^2+(B n+(R n)^2)^2 ≤ 4*B n*(s+R n)*(s^2+R n)) :
    ∃ C : ℝ, ∀ n, g n ≤ C ∧ B n ≤ C := by
  obtain ⟨C,hC⟩ := ((hR.const_add s).mul (hR.const_add (s^2))).bddAbove_range
  refine ⟨4*C, fun n => ?_⟩
  have h := hB n
  have h₁ : (s+R n)*(s^2+R n) ≤ C := hC (mem_range_self n)
  have h₂ : g n ^ 2 + B n ^ 2 ≤ 4*B n*C := by
    refine (add_le_add le_rfl (pow_le_pow_left₀ h.le
      (le_add_of_nonneg_right (sq_nonneg (R n))) 2)).trans ((hs n).trans ?_)
    rw [mul_assoc (4*B n)]
    exact mul_le_mul_of_nonneg_left h₁ (by positivity)
  have h₃ : B n ≤ 4*C := by
    apply le_of_mul_le_mul_left _ h
    nlinarith [sq_nonneg (g n)]
  exact ⟨by nlinarith [sq_nonneg (g n-B n),sq_nonneg (g n+B n)], h₃⟩

private lemma choose_pair {C : ℝ} (hg : ∀ n, 0 ≤ g n) (hB : ∀ n, 0 < B n)
    (h : ∀ n, g n ≤ C ∧ B n ≤ C) :
    ∃ b : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (g ∘ φ) atTop (𝓝 (limsup g atTop)) ∧ Tendsto (B ∘ φ) atTop (𝓝 b) ∧
      0 ≤ limsup g atTop ∧ 0 ≤ b := by
  have hu : IsBoundedUnder (· ≤ ·) atTop g := ⟨C, eventually_map.mpr (Eventually.of_forall fun n => (h n).1)⟩
  obtain ⟨ψ,hψ,ht⟩ := (MapClusterPt.limsup (isCoboundedUnder_le_of_le atTop hg) hu).tendsto_subseq
  obtain ⟨b,hb,χ,hχ,hc⟩ := isCompact_Icc.tendsto_subseq (x := B ∘ ψ)
    (fun n => show (B ∘ ψ) n ∈ Icc 0 C from ⟨(hB _).le, (h _).2⟩)
  exact ⟨b,ψ ∘ χ,hψ.comp hχ,ht.comp hχ.tendsto_atTop,hc,
    ge_of_tendsto ht (Eventually.of_forall fun n => hg _),hb.1⟩

private lemma pair_limit (hg : Tendsto g atTop (𝓝 G)) (hB : Tendsto B atTop (𝓝 b))
    (hR : Tendsto R atTop (𝓝 0)) (k s : ℝ)
    (hs : ∀ n, (g n)^2*k^2+(B n+(R n)^2)^2 ≤ 4*B n*(s+R n)*(s^2+R n)) :
    G^2*k^2+b^2 ≤ 4*b*s^3 := by
  have h := le_of_tendsto_of_tendsto'
    (((hg.pow 2).mul_const (k^2)).add ((hB.add (hR.pow 2)).pow 2))
    (((hB.const_mul 4).mul (hR.const_add s)).mul (hR.const_add (s^2))) hs
  simp only [zero_pow (by decide : 2 ≠ (0:ℕ)),add_zero] at h
  linarith only [h]

private lemma normalized_pair (h₁ : G^2+b^2 ≤ 4*b*(π^2+1)^3)
    (h₂ : G^2*4+b^2 ≤ 4*b*(π^2+4)^3) :
    (G/(π^2+1)^3)^2 ≤
      let x := b/(π^2+1)^3
      min (4*x-x^2) ((4*scalarRatio*x-x^2)/4) := by
  dsimp only
  rw [le_min_iff, scalarRatio]
  constructor <;> field_simp <;> linarith only [h₁,h₂]

end Comparison
open Comparison Stability

theorem dome_scalar_subsequence (c : ℕ → Params) (ε : ℕ → ℝ)
    (he : ∀ n, (c n).μ = (c n).D) (ha : ∀ n, 0 < (c n).α)
    (hL : ∀ n, (c n).Ly = 2*π) (hε : ∀ n, 0 < ε n)
    (hs : ∀ n, smallTest (c n) (ε n)) (hR : Tendsto (fun n => (c n).R) atTop (𝓝 0)) :
    let g := fun n => Dome.scaledDrive (c n)
    let B := fun n => Dome.beta (c n) (ε n)
    let G := limsup g atTop
    (∃ C : ℝ, ∀ n, g n ≤ C ∧ B n ≤ C) ∧
    ∃ b : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (g ∘ φ) atTop (𝓝 G) ∧
      Tendsto (B ∘ φ) atTop (𝓝 b) ∧ 0 ≤ G ∧ 0 ≤ b ∧ (G ≠ 0 → 0 < b) ∧
      (G/(π^2+1)^3)^2 ≤
        let x := b/(π^2+1)^3
        min (4*x-x^2) ((4*Neutral.scalarRatio*x-x^2)/4) := by
  intro g B G
  have hg (n : ℕ) : 0 ≤ g n := by
    have := (c n).drop_pos
    have := ha n
    unfold g Dome.scaledDrive
    positivity
  have hb (n : ℕ) : 0 < B n := by
    have := hε n
    have hr : 0 < (c n).R := div_pos (ha n) (c n).visc_pos
    unfold B Dome.beta
    positivity
  have h (n m : ℕ) (hm : 1 ≤ m) :=
    dome_scalar_mode (c n) (he n) (ha n) (hL n) (ε n) (hε n) (hs n) m hm
  have hbnd := bounded_pair (g := g) (s := π^2+1) hR hb
    (fun n => by simpa only [Nat.cast_one, one_pow, mul_one] using h n 1 le_rfl)
  refine ⟨hbnd, ?_⟩
  obtain ⟨C,hC⟩ := hbnd
  obtain ⟨b,φ,hφ,hl,ht,hG,hb'⟩ := choose_pair hg hb hC
  have lim (m : ℕ) (hm : 1 ≤ m) := pair_limit hl ht (hR.comp hφ.tendsto_atTop)
    (m:ℝ) (π^2+(m:ℝ)^2) (fun n => h (φ n) m hm)
  have h₁ : G^2+b^2 ≤ 4*b*(π^2+1)^3 := by
    simpa only [Nat.cast_one,one_pow,mul_one] using lim 1 le_rfl
  have h₂ : G^2*4+b^2 ≤ 4*b*(π^2+4)^3 := by
    simpa only [Nat.cast_ofNat,show (2:ℝ)^2 = 4 by norm_num] using lim 2 (by decide)
  refine ⟨b,φ,hφ,hl,ht,hG,hb',fun hn => ?_,normalized_pair h₁ h₂⟩
  by_contra! hneg
  have hzero := le_antisymm hneg hb'
  rw [hzero] at h₁
  nlinarith only [h₁,sq_pos_of_ne_zero hn]

end Transport.Proofs
end
