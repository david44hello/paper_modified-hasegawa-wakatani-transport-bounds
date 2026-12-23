/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.CheckedEarlier

@[expose] public section
namespace Transport.Proofs.RationalTest

/-- At the zero cut no finite triangle is used. Keep a strictly positive
reserve there as well to prove strictness for every nonzero section. -/
def extraAt (p : Plan) (k : ℕ) : Bool :=
  if p.cut k = 0 then passes p.f k p.J p.d 0 (1/scale)
  else decide (0 < p.floor k)

def extraBatch (p : Plan) (j : ℕ) :=
  (List.range' (16*j+1) 16).all (extraAt p)

def Extra (p : Plan) : Prop :=
  extraBatch p 0 = true ∧ extraBatch p 1 = true ∧ extraBatch p 2 = true ∧ extraBatch p 3 = true

lemma extra_at {p : Plan} (h : Extra p) (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 64) :
    extraAt p k = true := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h
  have hb (j : ℕ) (hh : extraBatch p j = true) (hl : 16*j+1 ≤ k) (hh' : k < 16*j+1+16) :
      extraAt p k = true :=
    List.all_eq_true.mp hh _ (List.mem_range'.mpr ⟨k-(16*j+1),by omega,by omega⟩)
  rcases (show k ≤ 16 ∨ (17 ≤ k ∧ k ≤ 32) ∨ (33 ≤ k ∧ k ≤ 48) ∨ 49 ≤ k by omega)
    with h | h | h | h
  · exact hb _ h₀ (by omega) (by omega)
  · exact hb _ h₁ (by omega) (by omega)
  · exact hb _ h₂ (by omega) (by omega)
  · exact hb _ h₃ (by omega) (by omega)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem extraB1 : Extra planB1 := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem extraB2 : Extra planB2 := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem extraB3 : Extra planB3 := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem extraB4 : Extra planB4 := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem extraB5 : Extra planB5 := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem extraEarlier : Extra planEarlier := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

end Transport.Proofs.RationalTest
end
