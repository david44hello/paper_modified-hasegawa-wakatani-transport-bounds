/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.GridPositive
public import Transport.Proofs.FixtureApplication
public import Transport.Proofs.MasterExtension
public import Transport.Proofs.Interpolation
import Mathlib.Tactic.NormNum

public section
noncomputable section
open Real
namespace Transport.Proofs

theorem from_plan (p : RationalTest.Plan) (h : p.f ∈ [B1,B2,B3,B4,B5])
    (band : (p.f.profile 1).Band p.d) (even : Parity.evenHarmonics (p.f.profile 1))
    (hd : p.d % 2 = 0) (hp : p.Checked) (hr : Grid.Ready p.f) (hw : Grid.Success p)
    (c : Params) (hc : p.f.At c p.f.G) : (p.f.profile 1).FiniteTests c p.J 64 p.d :=
  Grid.finite p c hc (fixture_valid p.f h 1).1 band even hd hp hr hw

theorem blocks_at (f : Fixture) (h : f ∈ [B1,B2,B3,B4,B5]) {J d : ℕ}
    (c : Params) (hc : f.At c f.G) (hp : (f.profile 1).FiniteTests c J 64 d) :
    (f.profile 1).BlocksPositive c :=
  poloidal_extension _ c (fixture_valid f h 1).1 hc.2.2.2.1 J 64 d hp

theorem numerical_bound (f : Fixture) (h : f ∈ [B1,B2,B3,B4,B5])
    (hp : ∀ c : Params, f.At c f.G → (f.profile 1).BlocksPositive c)
    (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (G : ℝ) (hc : f.At c G) (hg : G ≤ (f.G:ℝ)) :
    Upper (c.nu (avg (flux c u))) f.ceiling := by
  have hc' : f.At c c.G := ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,rfl⟩
  obtain ⟨ha,hb,hl⟩ := apply_fixture master_blocks f h hp c u hu hc' (hc.2.2.2.2.trans_le hg)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hle⟩ := stored_arithmetic f h
  exact ⟨ha,hb,hl.trans (by exact_mod_cast hle)⟩

end Transport.Proofs
end
