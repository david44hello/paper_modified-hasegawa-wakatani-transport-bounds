/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.TransferCells
public import Transport.Proofs.MasterExtension
public import Transport.Defs.Tails
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Set
open scoped Topology
namespace Transport.Proofs

theorem transfer_margin (P : Profile) (c₀ c : Params)
    (hD : c.D = c₀.D) (hα : c.α = c₀.α) (hG : c.G ≤ c₀.G)
    (k : ℝ) (N : ℕ) (δ : ℝ)
    (hp : ∀ n q, δ*modeMass N n q ≤ P.block c₀ k N n q) :
    let R := DriveTransfer.profile (c.G/c₀.G) P
    ∀ n q, δ*modeMass N n q ≤ R.block c k N n q := by
  intro R n q
  let t := c.G/c₀.G
  have ht : 0 < t := div_pos c.drop_pos c₀.drop_pos
  have ht' : t ≤ 1 := (div_le_one c₀.drop_pos).mpr hG
  have ha : 0 ≤ (1+t)/2 := by positivity
  have hb : 0 ≤ (1-t)/2 := div_nonneg (sub_nonneg.mpr ht') (by norm_num)
  have hstar := hp (fun i => star (n i)) (fun i => star (q i))
  simp only [modeMass,norm_star] at hstar
  change δ*modeMass N n q ≤ _ at hstar
  unfold R
  rw [transfer_pv P c₀ c hD hα]
  change _ ≤ (1+t)/2 * P.block c₀ k N n q +
    (1-t)/2 * P.block c₀ k N (fun i => star (n i)) (fun i => star (q i))
  refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_left (hp n q) ha)
    (mul_le_mul_of_nonneg_left hstar hb))
  ring

theorem transfer_positive (P : Profile) (c₀ c : Params)
    (hD : c.D = c₀.D) (hα : c.α = c₀.α) (hG : c.G ≤ c₀.G) (k : ℝ) (N : ℕ) :
    let R := DriveTransfer.profile (c.G/c₀.G) P
    ((∀ n q, 0 ≤ P.block c₀ k N n q) → ∀ n q, 0 ≤ R.block c k N n q) ∧
    ((∀ n φ, 0 ≤ (ModalMatrix.form P c₀ k N n φ).re) →
      ∀ n φ, 0 ≤ (ModalMatrix.form R c k N n φ).re) := by
  intro R
  have h (hp : ∀ n q, 0 ≤ P.block c₀ k N n q) : ∀ n q, 0 ≤ R.block c k N n q := by
    simpa only [zero_mul] using transfer_margin P c₀ c hD hα hG k N 0
      (fun n q => by rw [zero_mul]; exact hp n q)
  exact ⟨h, fun hp => (modal_positive c R k N).2.mpr
    (h ((modal_positive c₀ P k N).2.mp hp))⟩

theorem transfer_blocks (P : Profile) (c₀ c : Params)
    (hD : c.D = c₀.D) (hα : c.α = c₀.α) (hG : c.G ≤ c₀.G)
    (hL : c.Ly = c₀.Ly) (hp : P.BlocksPositive c₀) :
    (DriveTransfer.profile (c.G/c₀.G) P).BlocksPositive c := by
  intro m hm N
  have hw : wave c m = wave c₀ m := by rw [wave, wave, hL]
  rw [hw]
  exact (transfer_positive P c₀ c hD hα hG _ N).1 (hp m hm N)

theorem transfer_continuum (P : Profile) (c₀ c : Params)
    (hD : c.D = c₀.D) (hα : c.α = c₀.α) (hG : c.G ≤ c₀.G)
    (hL : c.Ly = c₀.Ly) (h : P.Valid) (hd : 0 < P.den c₀) (hp : P.BlocksPositive c₀)
    (he : c.μ = c.D) (u : Fields) (hu : Solution c u .stressFree) :
    let R := DriveTransfer.profile (c.G/c₀.G) P
    R.Positive c ∧ Upper (c.nu (avg (flux c u))) (P.objective c₀) := by
  intro R
  have hv : R.Valid := (transfer_slopes P c₀ c h).2.2.1
  have hb : R.BlocksPositive c := transfer_blocks P c₀ c hD hα hG hL hp
  obtain ⟨_,hd',_,_,_,_,_,_,_,ho⟩ := transfer_cost P c₀ c h hD hd
  refine ⟨master_extension c he R hv hb, ?_⟩
  rw [← ho]
  exact master_blocks c u hu he R hv hd' hb

end Transport.Proofs
end
