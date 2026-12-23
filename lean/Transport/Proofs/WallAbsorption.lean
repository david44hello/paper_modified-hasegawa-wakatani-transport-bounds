/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.WallLimits
public import Transport.Proofs.WallStrainFlux
public import Transport.Proofs.PVAbsorb
public import Transport.Proofs.WallBandTime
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



namespace WallLimits
open WallStrain

lemma absorb {j h x δ D G : ℝ} (hh : 0 ≤ h) (hδ : 0 < δ)
    (hD : 0 < D) (hG : 0 < G)
    (hj : j/δ ≤ 2/√15 * δ^((3:ℝ)/2) * x * √h) :
    (1/(D*G*δ))*j ≤ (1/G^2)*h + (δ^3/(15*D^2))*x^2 := by
  have hp : (δ^((3:ℝ)/2))^2 = δ^3 := by
    rw [← Real.rpow_mul_natCast hδ.le]
    norm_num
  have hs := sq_nonneg (√h/G - δ^((3:ℝ)/2)*x/(√15*D))
  rw [sub_sq,div_pow,Real.sq_sqrt hh,div_pow,mul_pow,mul_pow,hp,Real.sq_sqrt (by norm_num)] at hs
  rw [show 1/(D*G*δ)*j = j/δ/(D*G) by ring]
  refine (div_le_div_of_nonneg_right hj (by positivity : 0 ≤ D*G)).trans ?_
  simp only [div_eq_mul_inv,mul_inv] at hs ⊢
  linarith only [hs]

lemma band_limit {c : Params} {u : Fields} {δ T : ℝ} (hu : Solution c u .stressFree)
    (hδ : layer δ) (hT : 0 < T) {H J : ℝ → ℝ} (hc : ContinuousOn H (Ici 0))
    (hn : ∀ t, 0 ≤ H t) (hj : ContinuousOn J (Ici 0))
    (hf : ∀ t ≥ 0, J t/δ ≤ 2/√15 * δ^((3:ℝ)/2) * X c u t * √(H t)) :
    avg J T/(c.D*c.G*δ) ≤ avg H T/c.G^2 + δ^3*(W c u T/c.D)^2/15 := by
  obtain ⟨hx,he,_⟩ := wall_strain_time c u hu T hT
  have h1 := hc.const_mul (1/c.G^2)
  have h2 := (hx.pow 2).const_mul (δ^3/(15*c.D^2))
  have h := avg_mono (hj.const_mul (1/(c.D*c.G*δ))) (h1.add h2)
    (fun t ht => absorb (hn t) hδ.1 c.diff_pos c.drop_pos (hf t ht.le)) hT
  rw [avg_mul,WeakLift.avg_add_fn h1 h2 hT,avg_mul,avg_mul] at h
  change W c u T ^ 2 = avg (X c u ^ 2) T at he
  rw [div_pow,he]
  convert h using 1 <;> ring

lemma gradient_nonneg (c : Params) (f : Field) (g : ℝ → ℝ) (t : ℝ) :
    0 ≤ Lifted.gradient c f g t := add_nonneg (normSq_nonneg _ _ _) (normSq_nonneg _ _ _)

end WallLimits

theorem strain_pv_window (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (δ : ℝ) (hδ : layer δ) (T : ℝ) (hT : 0 < T) :
    let q := u.ζ-u.n
    let b := Lifted.offset (-c.G) (Edge.profile (-c.G) δ)
    c.nu (avg (flux c u)) T ≤ 1/(2*δ) + δ^3*(WallStrain.W c u T/c.D)^2/15 +
      (Lifted.endpoint c q b T-Lifted.endpoint c q b 0)/(T*c.D*c.G^2) := by
  intro q b
  have hf : smooth q := smooth_disturbance hu
  have hj : Regular (fluct c q * (-dy u.φ)) :=
    (fluct_regular hf.cont c).prod (show Regular (-dy u.φ) from hu.potential_smooth.dy.cont.neg)
  have hc : ContinuousOn (Edge.convection c u q δ) (Ici 0) := Edges.band_time c hj hδ
  have hs := WallLimits.band_limit hu hδ hT
    (Edges.gradient_cont c hf (Edges.trace (-c.G) hδ)) (WallLimits.gradient_nonneg _ _ _)
    (hc.const_mul (-1)) (fun t ht => by
      rw [neg_one_mul]
      have h := wall_strain_pv c u hu δ hδ t ht
      exact (div_le_div_of_nonneg_right (neg_le_abs _) hδ.1.le).trans (h.1.trans h.2))
  rw [avg_mul,neg_one_mul,neg_div] at hs
  have hw := pv_wall_window c u hu he δ hδ T hT
  dsimp only at hw
  unfold q at hs
  unfold b q
  linarith only [hs,hw]

theorem strain_density_window (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (δ : ℝ) (hδ : layer δ) (T : ℝ) (hT : 0 < T) :
    let b := Lifted.offset c.G (Edge.profile c.G δ)
    avg (flux c u) T/(c.D*c.G) ≤ 1/(2*δ) - 1 + δ^3*(WallStrain.W c u T/c.D)^2/15 +
      (c.G^2-Lifted.densityEnd c u b 0)/(T*c.D*c.G^2) := by
  intro b
  let g := Lifted.slope c.G (Edge.derivative c.G δ)
  let H := Lifted.gradient c u.n g
  let J := WallStrain.absoluteFlux c u u.n δ
  have hj : Regular (fluct c u.n * (-dy u.φ)) := (fluct_regular hu.density_smooth.cont c).prod
    (show Regular (-dy u.φ) from hu.potential_smooth.dy.cont.neg)
  have hs := WallLimits.band_limit hu hδ hT (H := H) (J := J)
    (Edges.gradient_cont c hu.density_smooth (Edges.trace c.G hδ))
    (WallLimits.gradient_nonneg _ _ _) (Edges.band_time_abs c hj hδ)
    (wall_strain_density c u hu δ hδ)
  have hw : c.G*avg (flux c u) T + c.D*avg H T ≤
      c.D*c.G^2*(1/(2*δ)-1) + c.G/δ*avg J T + (c.G^2-Lifted.densityEnd c u b 0)/T :=
    density_band_window c u hu δ hδ T hT
  have hd := c.diff_pos
  have hg := c.drop_pos
  have hp := hδ.1
  have hw' := div_le_div_of_nonneg_right hw (by positivity : 0 ≤ c.D*c.G^2)
  have h : avg (flux c u) T/(c.D*c.G) + avg H T/c.G^2 ≤
      1/(2*δ)-1 + avg J T/(c.D*c.G*δ) + (c.G^2-Lifted.densityEnd c u b 0)/(T*c.D*c.G^2) := by
    convert hw' using 1 <;> field_simp
  linarith only [hs,h]

end Transport.Proofs
end
