/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.SmoothModal
public import Transport.Defs.SkewFlux
import Mathlib.Analysis.Calculus.Deriv.Add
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
namespace SpectralFlux
open SkewFlux
open scoped ComplexConjugate

variable {c : Params} {u : Fields} {p : ℝ → ℝ} {t x T β γ : ℝ} {f g : Field} {m : ℤ}

open Master Channel FourierForm

lemma derivative_project (c : Params) (f : Field) : dy (fluct c f) = dy f := by
  funext t x y
  exact deriv_sub_const (f := f t x) (x := y) (zonal c f t x)

lemma coeff_mode (hf : Regular f) (h0 : baseZero f t) (c : Params) (ht : 0 ≤ t)
    (z : SkewFlux.Index) : coeff c f t z = mode c f t z :=
  (sine_integral (regular_y_cont hf c ht _) (y_base h0 c) z.2).symm

lemma q_mode (hu : Test c u) (ht : 0 ≤ t) (z : SkewFlux.Index) :
    coeff c (q c u) t z =
      if z.1 = 0 then 0 else mode c u.ζ t z - mode c u.n t z := by
  rw [q,coeff_mode (fluct_regular hu.q.cont c) (fluct_base c hu.wq ht) c ht,
    fluct_mode hu.q hu.pq ht,mode_sub hu.z hu.n hu.wz hu.wn c ht]

lemma w_regular (hu : Test c u) : Regular (Lifted.w c u) :=
  (fluct_regular hu.n.cont c).diff (fluct_regular hu.p.cont c)

lemma w_mode (hu : Test c u) (ht : 0 ≤ t) (z : SkewFlux.Index) :
    coeff c (Lifted.w c u) t z =
      if z.1 = 0 then 0 else mode c u.n t z - mode c u.φ t z := by
  have bn := fluct_base c hu.wn ht
  have bp := fluct_base c hu.wp ht
  have b : baseZero (Lifted.w c u) t := fun y => by simp [Lifted.w,bn y,bp y]
  rw [coeff_mode (w_regular hu) b c ht,regular_linear (h := Lifted.w c u)
    (fluct_regular hu.n.cont c) (fluct_regular hu.p.cont c) bn bp ht c (-1)
    (by intros; simp [Lifted.w,sub_eq_add_neg]) z,fluct_mode hu.n hu.pn ht,fluct_mode hu.p hu.pp ht]
  split <;> simp [sub_eq_add_neg]

lemma coordinate_rel (hu : Test c u) (ht : 0 ≤ t) (z : SkewFlux.Index) :
    coeff c (q c u) t z =
      -↑(1+eigenvalue c z)*coeff c (fluct c u.φ) t z - coeff c (Lifted.w c u) t z := by
  obtain ⟨m,i⟩ := z
  rw [q_mode hu ht,w_mode hu ht,coeff_mode (fluct_regular hu.p.cont c)
    (fluct_base c hu.wp ht) c ht,fluct_mode hu.p hu.pp ht]
  by_cases hm : m = 0
  · simp [hm]
  simp only [hm,↓reduceIte,mode,spatial_lap (u := u) hu.p hu.pp hu.wp hu.wz ht hm,
    eigenvalue,spectrum,sq_abs,waveNumber,signedWave]
  push_cast
  ring

lemma derivative_mode (hu : Test c u) (ht : 0 ≤ t) (z : SkewFlux.Index) :
    coeff c (dy (fluct c u.φ)) t z =
      Complex.I * ↑(waveNumber c z.1) * coeff c (fluct c u.φ) t z := by
  rw [derivative_project,coeff_mode hu.p.dy.cont (wall_base hu.wp.dy ht) c ht,
    mode_dy hu.p hu.pp ht,coeff_mode (fluct_regular hu.p.cont c) (fluct_base c hu.wp ht) c ht,
    fluct_mode hu.p hu.pp ht]
  by_cases hm : z.1 = 0
  · simp [hm,signedWave,waveNumber]
  rw [ite_eq_right hm,mul_comm _ Complex.I]
  rfl

end SpectralFlux
open SpectralFlux SkewFlux

theorem skew_coordinates (c : Params) (u : Fields) (hu : SpatialTest c u)
    (t : ℝ) (ht : 0 ≤ t) (z : SkewFlux.Index) :
    let q := SkewFlux.coeff c (SkewFlux.q c u) t z
    let w := SkewFlux.coeff c (Lifted.w c u) t z
    let φ := SkewFlux.coeff c (fluct c u.φ) t z
    q = -↑(1+SkewFlux.eigenvalue c z)*φ-w ∧
    SkewFlux.coeff c (dy (fluct c u.φ)) t z = -SkewFlux.symbol c z*q-SkewFlux.symbol c z*w := by
  have hs := Master.test_of_spatial hu
  dsimp only
  refine ⟨coordinate_rel hs ht z,?_⟩
  rw [derivative_mode hs ht,coordinate_rel hs ht,symbol]
  have hn : (↑(1+eigenvalue c z):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by unfold eigenvalue spectrum; positivity)
  field_simp
  ring

end Transport.Proofs
end
