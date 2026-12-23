/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.GridData

@[expose] public section
namespace Transport.Proofs.Grid
open RationalTest

def waves (p : Plan) (start count : ℕ) : Bool :=
  (List.range' start count).all (waveTest p)

def Success (p : Plan) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 64 → waveTest p k = true

lemma waves_at {p : Plan} {start count k : ℕ}
    (h : waves p start count = true) (hl : start ≤ k) (hu : k < start + count) :
    waveTest p k = true :=
  List.all_eq_true.mp h _ (List.mem_range'.mpr ⟨k-start, by omega, by omega⟩)

end Transport.Proofs.Grid
