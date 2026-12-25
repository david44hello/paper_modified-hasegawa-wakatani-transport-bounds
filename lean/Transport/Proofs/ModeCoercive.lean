/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ModeForce
public import Transport.Proofs.Small
public import Transport.Proofs.Dissipation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped ContDiff Topology
namespace Transport.Proofs.Channel

variable {f g h : Field} {c : Params} {t : ℝ} {u : Fields}

lemma dot_scale_I (n φ : ℂ) (k : ℝ) :
    dot n (((k:ℂ)*Complex.I)*φ) = k*dot n (Complex.I*φ) := by
  simp [dot]
  ring

lemma dot_identity (n φ : ℂ) :
    dot n φ ^ 2 + dot n (Complex.I*φ) ^ 2 = ‖n‖^2 * ‖φ‖^2 := by
  simp [dot,Complex.sq_norm,Complex.normSq_apply]
  ring

/-- A uniform relative discriminant margin leaves the same fraction
of both diagonal dissipations. -/
theorem coercive {A B r a b : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (h : a^2+b^2 ≤ r^2*(4*A*B)) (n φ : ℂ) :
    a*dot n φ + b*dot n (Complex.I*φ) ≤ r*(A*‖n‖^2+B*‖φ‖^2) := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ (a^2+b^2)*(dot n φ^2+dot n (Complex.I*φ)^2) := by
      nlinarith only [sq_nonneg (a*dot n (Complex.I*φ)-b*dot n φ)]
    _ ≤ r^2*(4*A*B)*(‖n‖^2*‖φ‖^2) := by
      rw [dot_identity]; exact mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := by
      nlinarith only [mul_nonneg (sq_nonneg r) (sq_nonneg (A*‖n‖^2-B*‖φ‖^2))]

def injection (c : Params) (u : Fields) (t : ℝ) (p : Index) :=
  -dot (mode c u.n t p) (mode c (dy u.φ) t p)

def transfer (c : Params) (u : Fields) (t ε : ℝ) (p : Index) :=
  ε*dot (mode c u.n t p) (mode c (force c u) t p) -
    dot (mode c u.φ t p) (mode c (force c u) t p)

lemma sum_injection (hu : Solution c u .stressFree) (ht : 0 ≤ t) :
    HasSum (injection c u t) (flux c u t) := by
  rw [flux,mean_neg]
  exact (mode_pair hu.density_smooth hu.potential_smooth.dy (wall_base hu.zeroN ht)
    (wall_base hu.zeroφ.dy ht) c ht).neg

lemma sum_transfer (hu : Solution c u .stressFree) (ht : 0 < t) (r : ℝ) :
    HasSum (transfer c u t (r^2)) (work c u r t) :=
  ((mode_pair hu.density_smooth (force_smooth hu) (wall_base hu.zeroN ht.le)
    (force_base hu ht) c ht.le).mul_left (r^2)).sub
    (mode_pair hu.potential_smooth (force_smooth hu) (wall_base hu.zeroφ ht.le)
      (force_base hu ht) c ht.le)

lemma anti_zonal (hu : Solution c u .stressFree) (ht : 0 < t) {p : Index} (hm : p.1 = 0)
    (ε : ℝ) : injection c u t p = 0 ∧ transfer c u t ε p = 0 := by
  rw [injection,transfer,mode_dy hu.potential_smooth hu.periodicφ ht.le,
    mode_force hu ht]
  simp [hm,signedWave,dot]

lemma transfer_expand (n φ : ℂ) (ε α : ℝ) :
    ε*dot n (α*(φ-n)) - dot φ (α*(φ-n)) =
      α*(1+ε)*dot n φ - ε*α*‖n‖^2 - α*‖φ‖^2 := by
  simp [dot,Complex.sq_norm,Complex.normSq_apply]
  ring

lemma mode_bound_small (hu : Solution c u .stressFree) (ht : 0 < t)
    {ε ρ : ℝ} (he : 0 < ε) (hr : ρ ∈ Ico (0:ℝ) 1)
    (h : allModes c (fun s k =>
      ε^2*c.G^2*k^2 + c.α^2*(1+ε)^2 ≤ ρ^2*(4*ε*(c.D*s+c.α)*(c.μ*s^2+c.α))))
    (p : Index) :
    ε*c.G*injection c u t p + transfer c u t ε p ≤
      ρ*(c.D*ε*loss c u.n t p + c.μ*‖mode c u.ζ t p‖^2) := by
  have hρ := hr.1
  have hμ := c.visc_pos
  have hD := c.diff_pos
  have ha := c.coupling_nonneg
  by_cases hm : p.1 = 0
  · obtain ⟨hi,htr⟩ := anti_zonal hu ht hm ε
    rw [hi,htr]
    simp only [loss,hm,↓reduceIte,mul_zero,add_zero,zero_add]
    positivity
  let s := eigen c p
  let k := signedWave c p.1
  let n := mode c u.n t p
  let φ := mode c u.φ t p
  have hs : 0 < s := eigen_pos c p
  have htest := h (p.2+1) p.1.natAbs (by omega) (Int.natAbs_pos.mpr hm)
  rw [← lattice] at htest
  change ε^2*c.G^2*|k|^2 + c.α^2*(1+ε)^2 ≤
    ρ^2*(4*ε*(c.D*s+c.α)*(c.μ*s^2+c.α)) at htest
  rw [sq_abs] at htest
  have hd : (c.α*(1+ε))^2+(-ε*c.G*k)^2 ≤
      ρ^2*(4*(ε*(c.D*s+c.α))*(c.μ*s^2+c.α)) := by linarith only [htest]
  have hh := coercive (by positivity) (by positivity) hρ hd n φ
  have hz : ‖mode c u.ζ t p‖^2 = s^2*‖φ‖^2 := sine_lap_sq hu ht.le hm p.2
  rw [injection,transfer,mode_dy hu.potential_smooth hu.periodicφ ht.le, dot_scale_I,
    mode_force hu ht, hz]
  simp only [loss,hm,↓reduceIte]
  rw [transfer_expand]
  change ε*c.G*(-(k*dot n (Complex.I*φ))) +
    (c.α*(1+ε)*dot n φ - ε*c.α*‖n‖^2 - c.α*‖φ‖^2) ≤
      ρ*(c.D*ε*(s*‖n‖^2) + c.μ*(s^2*‖φ‖^2))
  linarith only [hh, mul_nonneg (sub_nonneg.mpr hr.2.le)
    (show 0 ≤ ε*c.α*‖n‖^2+c.α*‖φ‖^2 by positivity)]

end Transport.Proofs.Channel
