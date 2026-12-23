/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.OnsetAbsorb
public import Transport.Proofs.MasterExtension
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
namespace Near
open Onset

variable {c : Params} {r s t k δ K₀ h η : ℝ} {j m : ℕ}

lemma recover (k : ℝ) (n q : ℕ → ℂ) :
    Onset.pv k n (fun i => -(n i+q i)/(spectrum (i+1) k:ℂ)) = q := by
  funext i
  have hs := Complex.ofReal_ne_zero.mpr (spectral_pos (by omega : 1 ≤ i+1) k).ne'
  unfold Onset.pv
  dsimp only
  field_simp
  ring

end Near
open Near

theorem onset_blocks (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (δ K₀ : ℝ) (gap : Onset.Gap c r δ K₀)
    (h : ℝ) (hh : h ∈ Ioc (0:ℝ) (Onset.radius c r δ K₀))
    (hg : c.G = Onset.critical c r + h) :
    let η := Onset.root (Onset.K8 c r δ K₀) h
    (Onset.profile c r h η).BlocksPositive c := by
  intro η
  have H : Setup c r δ K₀ h η := ⟨he,ha,hr,gap,hh,hg,rfl⟩
  intro m hm N n q
  have hn := H.finite hm n (fun i => -(n i+q i)/(spectrum (i+1) (wave c m):ℂ)) N
  rw [recover] at hn
  exact hn

theorem onset_transport (c : Params) (he : c.μ = c.D) (ha : 0 < c.α)
    (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (δ K₀ : ℝ) (gap : Onset.Gap c r δ K₀)
    (h : ℝ) (hh : h ∈ Ioc (0:ℝ) (Onset.radius c r δ K₀))
    (hg : c.G = Onset.critical c r + h)
    (u : Fields) (hu : Solution c u .stressFree) :
    let η := Onset.root (Onset.K8 c r δ K₀) h
    Upper (c.nu (avg (flux c u))) (1 + η^2/(2*c.G*h)) := by
  have hb := onset_blocks c he ha r hr δ K₀ gap h hh hg
  obtain ⟨_,_,_,hv,hd,_,ho⟩ := onset_profile c he ha r hr δ K₀ gap h hh hg
  have hx := master_blocks c u hu he _ hv (by rw [hd]; exact zero_lt_one) hb
  rwa [ho] at hx

end Transport.Proofs
