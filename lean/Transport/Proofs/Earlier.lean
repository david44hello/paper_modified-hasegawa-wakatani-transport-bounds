/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.MatrixEarlier
public import Transport.Proofs.ArchiveData
public import Transport.Proofs.MasterExtension
public import Transport.Proofs.GridPositive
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


/-- Earlier B5 input. Its own profile satisfies the continuous weight condition. -/
theorem earlier_valid :
    (Archive.earlier.profile 1).Valid ∧
    ∀ x ∈ Icc (0:ℝ) 1, (Archive.earlier.floor:ℝ) ≤ (Archive.earlier.profile 1).weight x := by
  have hf : ∀ x ∈ Icc (0:ℝ) 1, (Archive.earlier.floor:ℝ) ≤
      (Archive.earlier.profile 1).weight x := by
    intro x _
    norm_num [Archive.earlier,Fixture.profile,Profile.weight,cosSeries,scaleHarmonics]
    linarith only [Real.cos_le_one (2*π*x)]
  refine ⟨?_,hf⟩
  unfold Profile.Valid
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,Or.inr ⟨_,?_,hf⟩⟩ <;>
    norm_num [Archive.earlier,Fixture.profile,scaleHarmonics,harmonicsValid,List.nodup_cons]

/-- The superseded B5 check at its original radial and poloidal cutoffs. -/
theorem earlier_finite (c : Params) (hc : Archive.earlier.At c 2) :
    (Archive.earlier.profile 1).FiniteTests c 32 64 8 := by
  have he : Archive.earlier.At c Archive.earlier.G := by
    rw [show (Archive.earlier.G:ℝ) = 2 by norm_num [Archive.earlier]]
    exact hc
  refine Grid.finite RationalTest.planEarlier c he earlier_valid.1 ?_ ?_ (by decide)
    RationalTest.checkedEarlier Grid.readyEarlier Grid.successEarlier
  all_goals norm_num [RationalTest.planEarlier,Archive.earlier,Profile.Band,Parity.evenHarmonics,
    Fixture.profile,scaleHarmonics]

/-- B5, all modes at the earlier weights and their exact continuum ceiling. -/
theorem earlier_transport (c : Params) (u : Fields) (hu : Solution c u .stressFree)
    (hc : B5.At c 2) :
    (Archive.earlier.profile 1).BlocksPositive c ∧
    Upper (c.nu (avg (flux c u))) (4015416774096689964891/407483066087500000000) := by
  have h : Archive.earlier.At c 2 := hc
  have hscaled : Archive.earlier.At c (1*(Archive.earlier.G:ℝ)) := by
    rwa [one_mul,show (Archive.earlier.G:ℝ) = 2 by norm_num [Archive.earlier]]
  have hP := earlier_valid.1
  have hblocks := poloidal_extension _ c hP hc.2.2.2.1 32 64 8 (earlier_finite c h)
  obtain ⟨hden,hobj⟩ := scaled_objective _ archive_earlier.1 c 1 zero_lt_one hscaled
  have hpos : 0 < (Archive.earlier.profile 1).den c := hden.symm ▸ c.drop_pos
  have hupp := master_blocks c u hu (hc.1.trans hc.2.1.symm) _ hP hpos hblocks
  rw [hobj,show (Archive.earlier.exactValue:ℝ) =
    4015416774096689964891/407483066087500000000 by norm_num [Archive.earlier]] at hupp
  exact ⟨hblocks,hupp⟩

end Transport.Proofs
end
