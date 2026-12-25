/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.MasterSpectral
public import Transport.Proofs.MasterPhysical

public section
noncomputable section
open Real Set Filter
namespace Transport.Proofs
open Master

private lemma sum_by_mode {F : ℤ × ℕ → ℝ} {b : ℝ} (h : HasSum F b) :
    HasSum (fun m => ∑' i, F (m,i)) b :=
  h.prod_fiberwise fun m => (h.summable.prod_factor m).hasSum

/-- The spatial implication uses only the nonnegative coefficients. The equal
diffusivity hypothesis is needed when applying it to the evolution. -/
theorem master_extension (c : Params) (_he : c.μ = c.D)
    (P : Profile) (h : P.Valid) (hp : P.BlocksPositive c) : P.Positive c := by
  intro u hu t ht
  have hs := test_of_spatial hu
  obtain ⟨B,hB,hd⟩ := diagonal_sum hs ht h
  have hv := sum_by_mode (variance_sum hs ht P)
  have hw := sum_by_mode (mixed_sum hs ht P)
  have hall := ((sum_by_mode hd).add (hv.mul_left P.γ)).add (hw.mul_left 2)
  have hn : 0 ≤ ∑' m, fiber c P u t m := tsum_nonneg (fiber_positive hs h hp ht hd.summable)
  unfold fiber at hn
  rw [hall.tsum_eq] at hn
  exact hn.trans (add_le_add_left (add_le_add_left hB _) _)

theorem master_blocks (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (he : c.μ = c.D) (P : Profile) (h : P.Valid)
    (hd : 0 < P.den c) (hp : P.BlocksPositive c) :
    Upper (c.nu (avg (flux c u))) (P.objective c) := by
  exact master_physical c u hu he P h hd (master_extension c he P h hp)

end Transport.Proofs
