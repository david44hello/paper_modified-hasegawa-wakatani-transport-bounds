/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Defs.Balances
import Transport.Proofs.Scalar
import Transport.Proofs.Lift
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section
noncomputable section
open Real Filter
open scoped Topology
namespace Transport.Proofs

private def pvMajorant (c : Params) (F r : ℝ) :=
  c.G/2 + c.d * √((c.G*F+r)/c.D) + √(r/c.μ)/c.κ

private lemma clip_bound {c : Params} {q v x F r : ℝ} (hv : 0 ≤ v) (_hr : 0 ≤ r)
    (hen : c.D*v^2 ≤ c.G*F+r) (hex : c.μ*x^2 ≤ |c.μ-c.D| * v*x + r)
    (hclip : q ≤ c.G/2 + x/c.κ) : q ≤ pvMajorant c F r := by
  have hμ := c.visc_pos
  have hd := c.diff_pos
  have hκ : 0 < c.κ := by unfold Params.κ; positivity
  have hV : v ≤ √((c.G*F+r)/c.D) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hd, mul_comm]
    exact hen
  let b := |c.μ-c.D| * v/c.μ
  have hb : 0 ≤ b := by unfold b; positivity
  have hX : x ≤ b + √(r/c.μ) := by
    rw [← sub_le_iff_le_add']
    by_cases hsmall : x ≤ b
    · exact (sub_nonpos.mpr hsmall).trans (Real.sqrt_nonneg _)
    have hroot : x*(x-b) ≤ r/c.μ := by
      unfold b
      field_simp
      linarith
    exact Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg hb (sub_nonneg.mpr (le_of_not_ge hsmall))])
  calc
    q ≤ c.G/2 + x/c.κ := hclip
    _ ≤ c.G/2 + (b+√(r/c.μ))/c.κ := by gcongr
    _ = c.G/2 + c.d*v + √(r/c.μ)/c.κ := by
      unfold b Params.d
      field_simp
      ring
    _ ≤ pvMajorant c F r := by
      unfold pvMajorant
      have hnd : 0 ≤ c.d := by unfold Params.d; positivity
      gcongr

private lemma strain_bound {c : Params} {q z p w r : ℝ} (ha : 0 < c.α)
    (he : c.μ*p^2 + c.α*z^2 ≤ c.α*q*z+r) (hw : w^2 ≤ z*p/π) :
    w^2 ≤ √c.R*(q^2+5*(r/c.α)/2)/(3*π) := by
  have hμ := c.visc_pos
  have hR : 0 < c.R := div_pos ha hμ
  have hs : 0 < √c.R := Real.sqrt_pos.mpr hR
  have norm : (p/√c.R)^2 + z^2 ≤ q*z + r/c.α := by
    rw [div_pow, Real.sq_sqrt hR.le, Params.R]
    field_simp
    linarith
  have hj := joint_enstrophy q z (p/√c.R) (r/c.α) norm
  apply hw.trans
  field_simp at hj ⊢
  linarith

lemma absorb_flux {G D δ J h w : ℝ} (hd : 0 < D) (hs : 0 < δ)
    (hj : 15*J^2 ≤ 4*G^2*δ^3*w^2*h^2) :
    J ≤ D*h^2 + G^2*δ^3*w^2/(15*D) := by
  let B := G^2*δ^3*w^2/(15*D)
  have hb : 0 ≤ B := by unfold B; positivity
  have hid : D*h^2*B = G^2*δ^3*w^2*h^2/15 := by unfold B; field_simp
  change J ≤ D*h^2 + B
  by_contra! hbad
  have hlt := pow_lt_pow_left₀ hbad (by positivity) (by decide : (2:ℕ) ≠ 0)
  linarith only [hj, hid, hlt, sq_nonneg (D*h^2 - B)]

private lemma wall_window {c : Params} {T F δ E : ℝ}
    (ha : 0 < c.α) (hT : 0 < T) (hδ : layer δ) (hE : 0 ≤ E)
    (h : Window c T F δ E) :
    1 + F/(c.D*c.G) ≤ 1/(2*δ) +
      δ^3*√c.R*((pvMajorant c F (E/T))^2 + 5*(E/T/c.α)/2)/(45*π*c.D^2) +
      E/T/(c.D*c.G^2) := by
  obtain ⟨v,x,q,z,p,w,y,J,hv,_,hq,_,_,_,_,hen,hex,hclip,he,hw,hl,hj⟩ := h
  have hd := c.diff_pos
  have hg := c.drop_pos
  have hs := hδ.1
  have hq' := clip_bound hv (div_nonneg hE hT.le) hen hex hclip
  have hw' := strain_bound ha he hw
  have hp := absorb_flux hd hs hj
  calc
    _ ≤ 1/(2*δ) + δ^3*w^2/(15*c.D^2) + E/T/(c.D*c.G^2) := by
      rw [show (1:ℝ) + F/(c.D*c.G) =
          (c.D*c.G^2+c.G*F)/(c.D*c.G^2) by field_simp]
      rw [div_le_iff₀ (by positivity)]
      have ht : (1/(2*δ) + δ^3*w^2/(15*c.D^2) + E/T/(c.D*c.G^2)) * (c.D*c.G^2) =
          c.D*c.G^2*(1/(2*δ)) + c.G^2*δ^3*w^2/(15*c.D) + E/T := by field_simp
      rw [ht]
      linarith only [hp,hl]
    _ ≤ 1/(2*δ) + δ^3*(√c.R*(q^2+5*(E/T/c.α)/2)/(3*π))/(15*c.D^2) +
        E/T/(c.D*c.G^2) := by gcongr
    _ = 1/(2*δ) + δ^3*√c.R*(q^2+5*(E/T/c.α)/2)/(45*π*c.D^2) +
        E/T/(c.D*c.G^2) := by ring
    _ ≤ _ := by gcongr

theorem from_windows (c : Params) (F : ℝ → ℝ) (ha : 0 < c.α) (h : WallData c F) :
    WallLaw c (limsup F atTop) := by
  obtain ⟨hl,E,hE,hwin⟩ := h
  obtain ⟨_,hb,hl',hn⟩ := from_lift c F hl
  obtain ⟨t, ht, ht'⟩ := exists_seq_tendsto_limsup hl'.isCoboundedUnder_le hb
  have hz : Tendsto (fun n => E/t n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht'
  have hq : Tendsto (fun n => pvMajorant c (F (t n)) (E/t n)) atTop
      (𝓝 (c.G/2 + c.d*√(c.G * limsup F atTop / c.D))) := by
    have aux := (((((ht.const_mul c.G).add hz).div_const c.D).sqrt.const_mul c.d).const_add
      (c.G/2)).add ((hz.div_const c.μ).sqrt.div_const c.κ)
    simpa [pvMajorant, Function.comp_def] using aux
  refine ⟨hn, ?_⟩
  intro δ hδ
  have hleft := (ht.div_const (c.D*c.G)).const_add 1
  have hright := ((((((hq.pow 2).add (((hz.div_const c.α).const_mul 5).div_const 2)).const_mul
    (δ^3*√c.R)).div_const (45*π*c.D^2)).const_add (1/(2*δ))).add (hz.div_const (c.D*c.G^2)))
  simp only [zero_div, mul_zero, add_zero] at hright
  apply le_of_tendsto_of_tendsto hleft hright
  filter_upwards [ht'.eventually (eventually_gt_atTop 0)] with n hn'
  exact wall_window ha hn' hδ hE (hwin δ hδ _ hn')

end Transport.Proofs
end
