/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.ModalMatrix
public import Transport.Proofs.ModalMatrix
public import Transport.Proofs.CombinedWindow
public import Transport.Proofs.SkewFlux
import Mathlib.Tactic.Abel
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


open ModalMatrix
namespace Blocks
open Finset
variable {i j : ℕ} {P : Profile} {c : Params} {k : ℝ}

lemma valid (c : Params) : (energyProfile c).Valid := by
  simp [energyProfile,Profile.Valid,harmonicsValid]

lemma diagonal_energy (c : Params) (k : ℝ) (n φ : ℕ → ℂ) (i j : ℕ) :
    (term (energyProfile c) c k n φ i j).re =
      if i=j then c.D*S k i*‖n i‖^2 + c.D*(S k i)^2*‖φ i‖^2 + c.α*‖n i-φ i‖^2 -
        c.G*(star (n i)*(-Complex.I*(k:ℂ)*φ i)).re else 0 := by
  by_cases h : i = j
  · subst j
    simp [term,NN,NP,PP,energyProfile,ModalMatrix.comm,M,cosEntry,ModalMatrix.delta,
      Complex.sq_norm,Complex.normSq_apply,-Complex.ofReal_pow]
    ring
  · simp [term,NN,NP,PP,energyProfile,ModalMatrix.comm,M,cosEntry,ModalMatrix.delta,h,Ne.symm h]

lemma energy_edge (c : Params) (u : Fields) (t : ℝ) :
    Combination.B c u (energyProfile c) t = -energy c u t := by
  have he : Combination.offset [] = 0 := by funext x; simp [Combination.offset,cosSeries]
  have hz : Lifted.radial 0 = 0 := rfl
  simp only [Combination.B,energyProfile,Lifted.densityEnd,Lifted.endpoint,Lifted.shifted,
    he,hz,sub_zero,one_mul,sub_self,zero_mul,energy]
  have h0 : Lifted.cost 0 = 0 := by simp [Lifted.cost]
  rw [h0]
  ring

open Master Channel
lemma mode_coordinate {u : Fields} {t : ℝ} (hu : Test c u) (ht : 0 ≤ t) (m : ℕ) :
    let v := fun f i => SkewFlux.coeff c f t ((m:ℤ)+1,i)
    potential (wave c (m+1)) (v u.n) (v (u.ζ-u.n)) = v u.φ := by
  intro v
  have hw : wave c (m+1) = signedWave c ((m:ℤ)+1) := by
    unfold wave signedWave
    push_cast
    rfl
  funext i
  simp only [potential,S,v,hw,
    SpectralFlux.coeff_mode hu.n.cont (hu.wn t ht 0 (by simp)) c ht,
    SpectralFlux.coeff_mode hu.p.cont (hu.wp t ht 0 (by simp)) c ht,
    SpectralFlux.coeff_mode hu.q.cont (hu.wq t ht 0 (by simp)) c ht,mode_zeta hu ht]
  exact mode_potential hu ht (by omega : (m:ℤ)+1 ≠ 0) i

end Blocks
open Blocks

theorem modal_energy (c : Params) (k : ℝ) (N : ℕ) (n φ : ℕ → ℂ) :
    let P := ModalMatrix.energyProfile c
    P.Valid ∧ P.den c = 0 ∧
    ModalMatrix.form P c k N n φ =
      ↑(ModalMatrix.dissipation c k N n φ - c.G*ModalMatrix.modalFlux k N n φ) := by
  intro P
  refine ⟨valid c,by simp [P,energyProfile,Profile.den],?_⟩
  rw [form_real]
  congr 1
  simp only [P,diagonal_energy,Finset.sum_ite_eq,Finset.mem_range,dissipation,
    ModalMatrix.modalFlux,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ hi => ite_eq_left (Finset.mem_range.mp hi)

theorem modal_energy_rate (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (t : ℝ) (ht : 0 < t) :
    let P := ModalMatrix.energyProfile c
    ∃ Q : ℕ → ℝ, (∀ m : ℕ,
      let v := fun f i => SkewFlux.coeff c f t ((m:ℤ)+1,i)
      Tendsto (fun N => (ModalMatrix.form P c (wave c (m+1)) N (v u.n) (v u.φ)).re)
        atTop (𝓝 (Q m))) ∧
      HasSum (fun m => 2*Q m) (P.form c u t) ∧
      -deriv (energy c u) t = Combination.Z c u P t + ∑' m, 2*Q m := by
  intro P
  have hx : SpatialTest c u := ⟨hu.potential_smooth,hu.density_smooth,hu.periodic,hu.boundary⟩
  obtain ⟨Q,_,hl,hs,_⟩ := averaged_modal_identity c u hx P (valid c)
  refine ⟨fun m => Q m t,?_,hs t ht.le,?_⟩
  · intro m v
    have hv : potential (wave c (m+1)) (v u.n) (v (u.ζ-u.n)) = v u.φ :=
      mode_coordinate (Master.test_of_spatial hx) ht.le m
    refine (hl t ht.le m).congr' (Eventually.of_forall ?_)
    intro N
    change P.block c (wave c (m+1)) N (v u.n) (v (u.ζ-u.n)) =
      (form P c (wave c (m+1)) N (v u.n) (v u.φ)).re
    rw [← hv,(modal_positive c P _ N).1,Complex.ofReal_re]
  · rw [(hs t ht.le).tsum_eq]
    have h := master_balance c u hu he P (valid c) t ht
    have hz : P.den c = 0 := by simp [P,energyProfile,Profile.den]
    have hc : P.cost = 0 := by simp [P,energyProfile,Profile.cost,cosCost]
    rw [show Combination.B c u P = -energy c u from funext (energy_edge c u),
      hz,hc,show P.γ = 0 from rfl,zero_mul,mul_zero,zero_mul,zero_add,add_zero,sub_zero] at h
    rw [← h.deriv,deriv.neg]

end Transport.Proofs
end
