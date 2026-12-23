/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.RadialDensity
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
namespace RadialForm
open RadialL2 Onset
open scoped ComplexConjugate

variable {v w : ℝ → ℂ} {p : ℝ → ℝ} {N : ℕ}

open Weight
variable {D : Operator}

lemma envelope_nn (j : ℕ) : 0 ≤ envelope j := by
  unfold envelope
  split <;> positivity

lemma envelope_bound (i : ℕ) : envelope (i+1) ≤ 1 := by
  unfold envelope
  split
  · exact le_rfl
  · next hi =>
    have hh : (2:ℝ) ≤ ↑(i+1) := by exact_mod_cast (show 2 ≤ i+1 by omega)
    rw [div_le_one (by positivity)]
    nlinarith

abbrev SeqSpace := lp (fun _ : ℕ => ℂ) 2

lemma scalar_bound (a : SeqSpace) (i : ℕ) :
    ‖(envelope (i+1):ℂ)*a i‖ ≤ ‖a i‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (envelope_nn _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (envelope_bound i)

def act : SeqSpace →ₗ[ℂ] SeqSpace where
  toFun a := ⟨fun i => (envelope (i+1):ℂ)*a i,(lp.memℓp a).mono' (scalar_bound a)⟩
  map_add' a b := lp.ext (funext fun i => mul_add (envelope (i+1):ℂ) (a i) (b i))
  map_smul' r a := lp.ext (funext fun i => mul_left_comm (envelope (i+1):ℂ) r (a i))

lemma act_bound (a : SeqSpace) : ‖act a‖ ≤ 1 * ‖a‖ := by
  rw [one_mul]
  exact lp.norm_mono (by norm_num) (scalar_bound a)

def diagonal : Operator :=
  basis.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((act.mkContinuous 1 act_bound).comp basis.repr.toContinuousLinearEquiv.toContinuousLinearMap)

lemma act_eq (V : Space) : basis.repr (diagonal V) = act (basis.repr V) :=
  basis.repr.apply_symm_apply _

lemma diagonal_spec : Diagonal envelope diagonal := by
  intro v i
  rw [← transform,act_eq,← transform]
  rfl

lemma diagonal_unique (hD : Diagonal envelope D) : D = diagonal := by
  apply ContinuousLinearMap.ext
  intro v
  apply basis.repr.injective
  apply lp.ext
  funext i
  rw [transform,transform,hD v i,diagonal_spec v i]

lemma diagonal_norm : ‖diagonal‖ ≤ 1 := by
  refine diagonal.opNorm_le_bound zero_le_one fun V => ?_
  rw [← basis.repr.norm_map (diagonal V),act_eq]
  exact (act_bound _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

lemma pairing (V W : Space) :
    HasSum (fun i => inner ℂ (sineCoeff V i) (sineCoeff W i)) (inner ℂ V W) := by
  simp_rw [← transform]
  rw [← basis.repr.inner_map_map V W]
  exact lp.hasSum_inner _ _

lemma diag_self (hD : Diagonal envelope D) : IsSelfAdjoint D := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro V W
  change inner ℂ (D V) W = inner ℂ V (D W)
  rw [← (pairing (D V) W).tsum_eq,← (pairing V (D W)).tsum_eq]
  refine tsum_congr fun i => ?_
  rw [hD V i,hD W i,RCLike.inner_apply,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

lemma diag_series (hD : Diagonal envelope D) (V : Space) :
    HasSum (term envelope V) (inner ℂ V (D V)).re := by
  refine (Complex.hasSum_re (pairing V (D V))).congr_fun fun i => ?_
  rw [term,hD V i,RCLike.inner_apply,mul_assoc,Complex.re_ofReal_mul,← RCLike.inner_apply]
  exact congrArg (fun r => envelope (i+1)*r) (inner_self_eq_norm_sq (𝕜 := ℂ) (sineCoeff V i)).symm

end RadialForm
open RadialForm

theorem radial_diagonal :
    ∃! D : RadialL2.Operator, RadialL2.Diagonal Weight.envelope D := by
  exact ⟨RadialForm.diagonal,diagonal_spec,fun _ => diagonal_unique⟩

theorem radial_diagonal_form (D : RadialL2.Operator) (hD : RadialL2.Diagonal Weight.envelope D) :
    IsSelfAdjoint D ∧ ‖D‖ ≤ 1 ∧
    ∀ v : RadialL2.Space, 0 ≤ (inner ℂ v (D v)).re ∧
      HasSum (RadialL2.term Weight.envelope v) (inner ℂ v (D v)).re := by
  refine ⟨diag_self hD,by rw [diagonal_unique hD]; exact diagonal_norm,
    fun v => ⟨?_,diag_series hD v⟩⟩
  rw [← (diag_series hD v).tsum_eq]
  exact tsum_nonneg (fun _ => mul_nonneg (envelope_nn _) (sq_nonneg _))

end Transport.Proofs
end
