/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.InterpolationGap
public import Transport.Proofs.TailEntry
public import Transport.Proofs.Conjugation
public import Transport.Proofs.FixtureData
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

def total : ℝ := (B2.aE:ℝ) + B2.aQ

lemma total_pos : 0 < total := by norm_num [total,B2]
lemma density_share : total * (1-ratio) = B2.aE := by
  have ht := total_pos
  change total * (1-(B2.aQ:ℝ)/total) = _
  rw [mul_sub,mul_one,mul_div_cancel₀ _ ht.ne']
  unfold total
  ring

lemma pv_share : total * ratio = B2.aQ :=
  mul_div_cancel₀ _ total_pos.ne'

def profile (r : ℝ) : Profile :=
  { B2.profile r with
    lam := (1-r)*total*(57/20)+r*B2.lam
    γ := r^2*B2.γ }

def lower (c : Params) : Params := {c with G := 57/20, drop_pos := by norm_num}
def upper (c : Params) : Params := {c with G := 16/5, drop_pos := by norm_num}

lemma upper_at (hc : B2.At c c.G) : B2.At (upper c) B2.G :=
  ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,by norm_num [upper,B2]⟩

lemma valid (r : ℝ) : (profile r).Valid := by
  obtain ⟨⟨hE,hQ,hφ,hζ,hγ,ha,hb,hp,_⟩,hf,hw⟩ := fixture_valid B2 (by simp) r
  exact ⟨hE,hQ,hφ,hζ,mul_nonneg (sq_nonneg _) hγ,ha,hb,hp,Or.inr ⟨_,hf,hw⟩⟩

lemma denominator (c : Params) (r : ℝ) (hg : c.G = (1-r)*(57/20)+r*(16/5)) :
    (profile r).den c = r*(16/5) := by
  rw [Profile.den,hg]
  simp only [profile,Fixture.profile,total]
  norm_num [B2]
  ring

lemma lower_den (c : Params) : (profile 0).den (lower c) = 0 := by
  rw [denominator (lower c) 0 (by simp [lower]),zero_mul]

lemma slope_zero (a : List (ℕ × ℚ)) (N : ℕ) (n : ℕ → ℂ) (i : ℕ) :
    cosAction (scaleHarmonics 0 a) N n i = 0 := by
  rw [Transfer.action_scale a N n i 0,Complex.ofReal_zero,zero_mul]

lemma block_entry (P : Profile) (c : Params) (k : ℝ) (N : ℕ) (n q : ℕ → ℂ) :
    P.block c k N n q = ∑ i ∈ Finset.range N,
      Tail.entry P c k (spectrum (i+1) k) (n i) (q i)
        (cosAction P.a N n i) (cosAction P.b N q i) (cosAction P.p N q i) := rfl

end Transport.Proofs.Interpolation
