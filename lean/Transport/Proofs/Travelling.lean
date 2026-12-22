/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.NeutralThreshold
public import Transport.Defs.Generator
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


/-- The non-zonal linearized generator has the stated eigenvectors. -/
theorem onset_generator (c : Params) (he : c.μ = c.D)
    (s k : ℝ) (hs : 0 < s) (z : ℂ) :
    let A := Neutral.generator c s k
    Neutral.Eigen c s k z ↔ ∃ v : ℂ × ℂ, v ≠ 0 ∧ A v = z • v := by
  intro A
  have hs' : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have h1 (p n : ℂ) :
      ((s:ℂ)*(z+↑(c.D*s))+c.α)*p-c.α*n =
        -(s:ℂ)*((A (p,n)).1-z*p) := by
    simp only [A,Neutral.generator,he,Complex.ofReal_div]
    field_simp
    ring
  have h2 (p n : ℂ) :
      (Complex.I*(k:ℂ)*c.G-c.α)*p+(z+↑(c.D*s)+c.α)*n =
        -((A (p,n)).2-z*n) := by
    simp only [A,Neutral.generator]
    ring
  constructor
  · rintro ⟨p,n,hne,hp,hn⟩
    rw [h1,mul_eq_zero,or_iff_right (neg_ne_zero.mpr hs'),sub_eq_zero] at hp
    rw [h2,neg_eq_zero,sub_eq_zero] at hn
    refine ⟨(p,n),?_,Prod.ext hp hn⟩
    intro hv
    exact hne.elim (fun h => h (congrArg Prod.fst hv)) (fun h => h (congrArg Prod.snd hv))
  · rintro ⟨⟨p,n⟩,hne,hv⟩
    refine ⟨p,n,?_,?_,?_⟩
    · by_cases h : p = 0
      · exact Or.inr (fun hn => hne (Prod.ext h hn))
      · exact Or.inl h
    · rw [h1,hv,Prod.smul_fst,smul_eq_mul,sub_self,mul_zero]
    · rw [h2,hv,Prod.smul_snd,smul_eq_mul,sub_self,neg_zero]

/-- At onset a positive poloidal mode has negative temporal frequency
and nonzero phase speed. Its generator is not symmetric for any complex
inner product, of which only scaling and positivity on the diagonal are used. -/
theorem onset_travelling (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (hc : c.G = Neutral.linear c) :
    ∃ m : ℕ, 1 ≤ m ∧
      let k := wave c m
      let s := spectrum 1 k
      let ω := Neutral.frequency c s k
      let A := Neutral.generator c s k
      ω < 0 ∧ 0 < -ω/k ∧ Neutral.Eigen c s k (Complex.I*ω) ∧
      ∀ B : (ℂ × ℂ) → (ℂ × ℂ) → ℂ, (∀ v ≠ 0, 0 < (B v v).re) →
        (∀ z : ℂ, ∀ v, B (z • v) v = star z * B v v ∧ B v (z • v) = z * B v v) →
        ¬ ∀ x y, B (A x) y = B x (A y) := by
  obtain ⟨m,hm⟩ := (linear_threshold c he ha).2.1
  let k := wave c m
  let s := spectrum 1 k
  let ω := Neutral.frequency c s k
  have hk : 0 < k := Near.wave_pos c hm.2.1
  have hs : 0 < s := Near.spectral_pos le_rfl k
  have hd := c.diff_pos
  have hg := c.drop_pos
  have hw : ω < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity : 0 < k*c.G*c.α))
      (by positivity : 0 < 2*c.D*s^2+c.α*(1+s))
  have h : Neutral.Eigen c s k (Complex.I*ω) :=
    ((linear_neutral c he ha s k hs hk).1 ω).mpr ⟨hc.trans hm.2.2.symm,rfl⟩
  refine ⟨m,hm.2.1,hw,div_pos (neg_pos.mpr hw) hk,h,?_⟩
  intro B hB hz hsym
  obtain ⟨v,hv,hA⟩ := (onset_generator c he s k hs _).mp h
  have heq := hsym v v
  rw [hA,(hz _ _).1,(hz _ _).2] at heq
  have hn : B v v ≠ 0 := fun hzero => (hB v hv).ne' (by rw [hzero,Complex.zero_re])
  have hi := congrArg Complex.im (mul_right_cancel₀ hn heq)
  simp at hi
  linarith

end Transport.Proofs
end
