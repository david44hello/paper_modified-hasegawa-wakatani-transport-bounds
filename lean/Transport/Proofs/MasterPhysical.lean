/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.MasterWindow
import Transport.Proofs.ChannelLift
import Transport.Proofs.Lift
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace Transport.Proofs

theorem master_physical (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (P : Profile) (h : P.Valid)
    (hd : 0 < P.den c) (hp : P.Positive c) :
    Upper (c.nu (avg (flux c u))) (P.objective c) := by
  obtain ⟨K,_,hK⟩ := master_window c u hu he P h
  have hs : SpatialTest c u := ⟨hu.potential_smooth, hu.density_smooth, hu.periodic, hu.boundary⟩
  have hflux (T : ℝ) (hT : 0 < T) :
      P.den c * avg (flux c u) T ≤ c.D * P.cost + P.γ*c.G^2/4 + K/T := by
    have hn : 0 ≤ avg (P.form c u) T := div_nonneg
      (intervalIntegral.integral_nonneg hT.le (fun t ht => hp u hs t ht.1)) hT.le
    exact (le_add_of_nonneg_right hn).trans (hK T hT)
  obtain ⟨_,hb,hl,_⟩ := from_lift c _ (channel_lift c u _ hu)
  obtain ⟨t,ht,ht'⟩ := exists_seq_tendsto_limsup hl.isCoboundedUnder_le hb
  have hz : Tendsto (fun n => K/t n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht'
  have hm : P.den c * limsup (avg (flux c u)) atTop ≤ c.D * P.cost + P.γ*c.G^2/4 := by
    have hr := hz.const_add (c.D * P.cost + P.γ*c.G^2/4)
    rw [add_zero] at hr
    apply le_of_tendsto_of_tendsto (ht.const_mul (P.den c)) hr
    filter_upwards [ht'.eventually (eventually_gt_atTop 0)] with n hn
    exact hflux _ hn
  apply upper_nu c _ hb hl
  have hD := c.diff_pos
  have hG := c.drop_pos
  unfold Profile.objective
  apply add_le_add_right
  field_simp
  linarith only [hm]

end Transport.Proofs
