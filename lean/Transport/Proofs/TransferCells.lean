/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.TransferSlopes
public import Transport.Proofs.ModalMatrix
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

open ModalMatrix DriveTransfer
open scoped ComplexConjugate
namespace Retarget

lemma entry (a : Harmonics) (t : ℝ) (i j : ℕ) :
    cosEntry (slopes t a) i j = t*cosEntry a i j := by
  induction a with
  | nil => simp [slopes,cosEntry]
  | cons e a ih =>
    simp only [cosEntry, slopes, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

def mix (t : ℝ) (z : ℂ) := ((1+(t:ℂ))/2)*z + ((1-(t:ℂ))/2)*star z

lemma parts (t : ℝ) (z : ℂ) : Interpolates t z (mix t z) := by
  have plus : (1+(t:ℂ))/2 = ↑((1+t)/2:ℝ) := by push_cast; rfl
  have minus : (1-(t:ℂ))/2 = ↑((1-t)/2:ℝ) := by push_cast; rfl
  refine ⟨?_,?_,rfl⟩ <;>
    simp only [mix,plus,minus,Complex.star_def,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.conj_re,Complex.conj_im] <;> ring

lemma mix_split (t a b : ℝ) :
    mix t ((a:ℂ)+Complex.I*b) = (a:ℂ) + Complex.I*↑(t*b) := by
  simp [mix]
  ring

variable {P : Profile} {c₀ c : Params} {t : ℝ}

lemma entries (P : Profile) (hD : c.D = c₀.D) (hα : c.α = c₀.α) (hG : c.G = t*c₀.G)
    (k : ℝ) (i j : ℕ) :
    NN (profile t P) c k i j = mix t (NN P c₀ k i j) ∧
    NP (profile t P) c k i j = mix t (NP P c₀ k i j) ∧
    PP (profile t P) c k i j = mix t (PP P c₀ k i j) := by
  have hm (b : ℝ) (a : Harmonics) : M (t*b) (slopes t a) i j = t*M b a i j := by
    rw [M, M, entry]; ring
  refine ⟨?_,?_,?_⟩
  · simp [NN,profile,hD,hα,mix]
    ring
  · simp only [NP,profile,hD,hα,hG,← mul_neg,hm]
    have minus (a b : ℝ) : mix t ((a:ℂ)-Complex.I*b) = (a:ℂ) - Complex.I*↑(t*b) := by
      simpa only [mul_neg, Complex.ofReal_neg, ← sub_eq_add_neg] using mix_split t a (-b)
    rw [minus]
    push_cast
    ring
  · simp only [PP,profile,hD,hα,hG,ModalMatrix.comm,hm]
    rw [mix_split]
    push_cast
    ring

lemma mix_cell (P : Profile) (hD : c.D = c₀.D) (hα : c.α = c₀.α) (hG : c.G = t*c₀.G)
    (k : ℝ) (i j : ℕ) (a b x y : ℂ) :
    cell (profile t P) c k i j a b x y =
      ((1+(t:ℂ))/2)*cell P c₀ k i j a b x y +
      ((1-(t:ℂ))/2)*star (cell P c₀ k i j (star a) (star b) (star x) (star y)) := by
  obtain ⟨h₁,h₂,h₃⟩ := entries P hD hα hG k i j
  have h₄ := (entries P hD hα hG k j i).2.1
  simp only [cell,h₁,h₂,h₃,h₄,mix,Complex.star_def,map_add,map_mul,map_div₀,
    map_sub,map_one,map_ofNat,Complex.conj_ofReal,starRingEnd_self_apply]
  ring

lemma real_entries (P : Profile) (hD : c.D = c₀.D) (hα : c.α = c₀.α) (hG : c.G = t*c₀.G)
    (k : ℝ) (i j : ℕ) (a b x y : ℝ) :
    Interpolates t (cell P c₀ k i j a b x y) (cell (profile t P) c k i j a b x y) := by
  rw [mix_cell P hD hα hG]
  simp only [Complex.star_def, Complex.conj_ofReal]
  exact parts _ _

end Retarget
open Retarget

theorem transfer_coordinates (P : Profile) (c : Params) (k : ℝ) (N : ℕ) (n φ q : ℕ → ℂ) :
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      DriveTransfer.cell P c k i j (n i) (φ i) (n j) (φ j)) = ModalMatrix.form P c k N n φ ∧
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      DriveTransfer.pvCell P c k i j (n i) (q i) (n j) (q j)) = ↑(P.block c k N n q) := by
  exact ⟨rfl,(modal_positive c P k N).1 n q⟩

theorem transfer_entries (P : Profile) (c₀ c : Params)
    (hD : c.D = c₀.D) (hα : c.α = c₀.α) (k : ℝ) (i j : ℕ) (a b x y : ℝ) :
    let t := c.G/c₀.G
    let R := DriveTransfer.profile t P
    DriveTransfer.Interpolates t
      (DriveTransfer.cell P c₀ k i j a b x y) (DriveTransfer.cell R c k i j a b x y) ∧
    DriveTransfer.Interpolates t
      (DriveTransfer.pvCell P c₀ k i j a b x y) (DriveTransfer.pvCell R c k i j a b x y) := by
  intro t R
  have hG : c.G = t*c₀.G := (div_mul_cancel₀ _ c₀.drop_pos.ne').symm
  refine ⟨real_entries P hD hα hG k i j a b x y, ?_⟩
  simpa only [pvCell, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_add] using
    real_entries P hD hα hG k i j a (-(a+b)/S k i) x (-(x+y)/S k j)

theorem transfer_potential (P : Profile) (c₀ c : Params)
    (hD : c.D = c₀.D) (hα : c.α = c₀.α) (k : ℝ) (N : ℕ) (n φ : ℕ → ℂ) :
    let t := c.G/c₀.G
    let R := DriveTransfer.profile t P
    ModalMatrix.form R c k N n φ =
      ((1+(t:ℂ))/2)*ModalMatrix.form P c₀ k N n φ +
      ((1-(t:ℂ))/2)*ModalMatrix.form P c₀ k N (fun i => star (n i)) (fun i => star (φ i)) := by
  intro t R
  have hG : c.G = t*c₀.G := (div_mul_cancel₀ _ c₀.drop_pos.ne').symm
  have hr (u v : ℕ → ℂ) : star (form P c₀ k N u v) = form P c₀ k N u v := by
    rw [modal_matrix]
    simp
  conv_rhs => rhs; rhs; rw [← hr]
  simp only [form, star_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact mix_cell P hD hα hG k i j (n i) (φ i) (n j) (φ j)

theorem transfer_pv (P : Profile) (c₀ c : Params)
    (hD : c.D = c₀.D) (hα : c.α = c₀.α) (k : ℝ) (N : ℕ) (n q : ℕ → ℂ) :
    let t := c.G/c₀.G
    let R := DriveTransfer.profile t P
    R.block c k N n q =
      (1+t)/2*P.block c₀ k N n q +
      (1-t)/2*P.block c₀ k N (fun i => star (n i)) (fun i => star (q i)) := by
  intro t R
  have hc : (fun i => star (potential k n q i)) =
      potential k (fun i => star (n i)) (fun i => star (q i)) := by
    funext i
    simp [potential]
  have hm := transfer_potential P c₀ c hD hα k N n (potential k n q)
  change form R c k N n (potential k n q) = _ at hm
  rw [hc, (modal_positive c R k N).1, (modal_positive c₀ P k N).1,
    (modal_positive c₀ P k N).1] at hm
  apply Complex.ofReal_injective
  push_cast
  exact hm

end Transport.Proofs
end
