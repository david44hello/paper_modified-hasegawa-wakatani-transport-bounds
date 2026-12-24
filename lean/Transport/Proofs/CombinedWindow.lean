/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Combination
public import Transport.Proofs.CombinedEndpoint
public import Transport.Proofs.AveragedModal
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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


namespace FullBalance
open Master Combination
variable {c : Params} {u : Fields} {t : ℝ} {f : Field} {P : Profile} {a : Harmonics} {T : ℝ}

lemma avg_sum {f g : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hg : ContinuousOn g (Ici 0)) (ht : 0 < T) :
    avg (f+g) T = avg f T + avg g T := avg_add hf hg ht

lemma numerator (c : Params) (h : P.Valid) :
    Combination.numerator c P = P.den c + (P.cost + P.γ*c.G^2/(4*c.D))/c.G := by
  have hg := c.drop_pos
  have hd := c.diff_pos
  obtain ⟨_,_,_,hx,hy⟩ := profile_integrals c P h
  rw [Combination.numerator,Lifted.cost,Lifted.cost,hx,hy,Profile.cost,Profile.den]
  field_simp
  ring

lemma normalized {x y V : ℝ} (c : Params) (h : P.Valid) (ht : 0 < T)
    (hb : P.den c*x + y ≤ c.D*P.cost + P.γ*c.G^2/4 + V/T) :
    P.den c*(1+x/(c.D*c.G)) ≤ Combination.numerator c P -
      y/(c.D*c.G) + V/(c.D*c.G)/T := by
  have hg := c.drop_pos
  have hd := c.diff_pos
  apply le_of_mul_le_mul_left _ (mul_pos hd hg)
  rw [numerator c h]
  calc
    _ = c.D*c.G*P.den c + (P.den c*x+y) - y := by field_simp; ring
    _ ≤ c.D*c.G*P.den c + (c.D*P.cost + P.γ*c.G^2/4 + V/T) - y := by gcongr
    _ = _ := by field_simp; ring

end FullBalance
open FullBalance

theorem master_full_window (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (P : Profile) (h : P.Valid) :
    let B := Combination.B c u P
    let Z := Combination.Z c u P
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T > 0,
      let L := P.den c * avg (flux c u) T + avg Z T + avg (P.form c u) T
      L = c.D*P.cost + P.γ*avg (P.variance c u) T + (B T-B 0)/T ∧
      L ≤ c.D*P.cost + P.γ*c.G^2/4 + (B T-B 0)/T + C/T := by
  intro B Z
  obtain ⟨C,hC,hv⟩ := profile_variance c u hu he P h
  refine ⟨C,hC,fun T hT => ?_⟩
  intro L
  have hf := (flux_cont hu).const_mul (P.den c)
  have hz : ContinuousOn Z (Ici 0) := FullBalance.zonal_cont hu P
  have hb : ContinuousOn B (Ici 0) := edge_cont hu P
  have hm := Master.form_cont hu P
  have hr := (Master.variance_cont hu P).const_mul P.γ
  have hc : ContinuousOn (fun _ => c.D*P.cost) (Ici (0:ℝ)) := continuousOn_const
  have hi := integrate_rate hb (((hf.add hz).add hm).sub (hc.add hr))
    (fun t ht => master_balance c u hu he P h t ht) hT
  rw [avg_sub_fn ((hf.add hz).add hm) (hc.add hr) hT,avg_sum (hf.add hz) hm hT,
    avg_sum hf hz hT,avg_sum hc hr hT,avg_mul (P.den c),avg_mul P.γ,avg_const _ hT] at hi
  change L - (c.D*P.cost + P.γ*avg (P.variance c u) T) = (B T-B 0)/T at hi
  constructor <;> linarith only [hi,hv T hT]

theorem master_normalized (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (P : Profile) (h : P.Valid) (hd : 0 < P.den c) :
    Combination.numerator c P / P.den c = P.objective c ∧
    ∃ Q : ℕ → ℝ → ℝ, ∃ C : ℝ, 0 ≤ C ∧ (∀ m, ContinuousOn (Q m) (Ici 0)) ∧
      (∀ t ≥ 0, ∀ m : ℕ,
        let v := fun f i => SkewFlux.coeff c f t ((m:ℤ)+1,i)
        Tendsto (fun N => P.block c (wave c (m+1)) N (v u.n) (v (u.ζ-u.n))) atTop (𝓝 (Q m t))) ∧
      ∀ T > 0, HasSum (fun m => 2*avg (Q m) T) (avg (P.form c u) T) ∧
        P.den c * c.nu (avg (flux c u)) T ≤ Combination.numerator c P -
          (∑' m, 2*avg (Q m) T)/(c.D*c.G) + C/T := by
  constructor
  · rw [FullBalance.numerator c h,Profile.objective,add_div,div_self hd.ne']
    ring
  obtain ⟨Q,hq,hl,_,ha⟩ := averaged_modal_identity c u
    ⟨hu.potential_smooth,hu.density_smooth,hu.periodic,hu.boundary⟩ P h
  obtain ⟨V,hV,hv⟩ := master_window c u hu he P h
  refine ⟨Q,V/(c.D*c.G),div_nonneg hV (mul_pos c.diff_pos c.drop_pos).le,hq,hl,fun T hT =>
    ⟨ha T hT,?_⟩⟩
  rw [(ha T hT).tsum_eq]
  exact FullBalance.normalized c h hT (hv T hT)

end Transport.Proofs
end
