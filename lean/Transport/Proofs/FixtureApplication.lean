/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.Transfer
public import Transport.Proofs.FixtureData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

public section
noncomputable section
open Set
namespace Transport.Proofs

/-- Assemble the exact numerical ceiling after the analytical master
inequality and the all-cutoff block test have been supplied. -/
theorem apply_fixture
    (master : ∀ (c : Params) (u : Fields), Solution c u .stressFree →
      c.μ = c.D → ∀ P : Profile, P.Valid → 0 < P.den c → P.BlocksPositive c →
      Upper (c.nu (avg (flux c u))) (P.objective c))
    (f : Fixture) (hf : f ∈ [B1, B2, B3, B4, B5])
    (hp : ∀ c₀ : Params, f.At c₀ f.G → (f.profile 1).BlocksPositive c₀)
    (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (hc : f.At c c.G) (hG : c.G ≤ (f.G:ℝ)) :
    Upper (c.nu (avg (flux c u))) f.exactValue := by
  have ha := stored_arithmetic f hf
  have hg : 0 < (f.G:ℝ) := by exact_mod_cast (show 0 < f.G from ha.1)
  let c₀ := { c with G := (f.G:ℝ), drop_pos := hg }
  have h₀ : f.At c₀ f.G := ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,rfl⟩
  let r := c.G/(f.G:ℝ)
  have hr : r ∈ Ioc (0:ℝ) 1 := ⟨div_pos c.drop_pos hg,(div_le_one hg).mpr hG⟩
  have hc' : f.At c (r*(f.G:ℝ)) := by
    unfold r
    rwa [div_mul_cancel₀ _ hg.ne']
  have hblocks := block_transfer f c₀ c r h₀ hc' hr (hp c₀ h₀)
  obtain ⟨hd,ho⟩ := scaled_objective f ha c r hr.1 hc'
  have he : c.μ = c.D := hc.1.trans hc.2.1.symm
  rw [← ho]
  exact master c u hu he _ (fixture_valid f hf r).1 (hd.symm ▸ c.drop_pos) hblocks

end Transport.Proofs
end
