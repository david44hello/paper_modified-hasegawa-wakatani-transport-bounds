/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.RationalReduction

@[expose] public section
namespace Transport.Proofs.RationalTest

/-- The first cut belongs to k = 1. The omitted higher modes use the
analytical test with cut zero. Each proposed cut is checked separately. -/
structure Plan where
  f : Fixture
  J : ℕ
  d : ℕ
  cuts : List ℕ

def planB1 : Plan where
  f := B1
  J := 32
  d := 8
  cuts := [4,8,6,6,6,4,4,4,4,4,4,4]

def planB2 : Plan where
  f := B2
  J := 32
  d := 8
  cuts := [4,10,4,4,4,4,4,2,2,2,2,2]

def planB3 : Plan where
  f := B3
  J := 32
  d := 8
  cuts := [10,10,12,16,14,14,14,14,14,16,16,16,16,16,16,16,16,18,18,18,
    18,18,18,20,20,20,20,20,22,22,22,22,22,22,22,24,24,24,24,24,
    24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,22,22,
    22,22,22,22]

def planB4 : Plan where
  f := B4
  J := 32
  d := 8
  cuts := [6,10,10,8,8,6,6,6,6,6,6,6,6,6,4,4,4,4,4,4,
    4,2,2]

def planB5 : Plan where
  f := B5
  J := 64
  d := 16
  cuts := [8,18,16,12,12,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,
    10,10,10,10,8,8,8,8,8,8,8,8,8,6,6,6,6,6,4,4,
    2,2]

def scale : ℕ := 1000000000000000000

def Plan.cut (p : Plan) (k : ℕ) : ℕ := p.cuts[k-1]?.getD 0

/-- A proposed replacement in integer scale units. The proof uses the
explicit comparison in passes, independently of how this value was found. -/
def Plan.value (p : Plan) (k : ℕ) : ℕ :=
  let L := p.cut k
  if L = 0 then 0 else
    let H := charge p.f (ratio k (p.J-p.d))
    let balance := reserve p.f k L - H^2 / reserve p.f k p.J
    let r := balance * (99/100) * scale
    r.num.toNat / r.den

def Plan.floor (p : Plan) (k : ℕ) : ℚ := (p.value k:ℚ)/scale

def Plan.atMode (p : Plan) (k : ℕ) : Bool :=
  passes p.f k p.J p.d (p.cut k) (p.floor k) &&
    decide (p.cut k % 2 = 0 ∧ p.cut k + p.d ≤ 80)

def Plan.outer (p : Plan) : Bool := decide (0 < floorAt p.f 65 0 (1/65))

def Plan.batch (p : Plan) (b : ℕ) :=
  (List.range' (16*b+1) 16).all p.atMode

def Plan.Checked (p : Plan) : Prop :=
  p.outer = true ∧ p.batch 0 = true ∧ p.batch 1 = true ∧ p.batch 2 = true ∧ p.batch 3 = true

theorem Plan.checked_mode {p : Plan} (h : p.Checked) (k : ℕ) (hk : 1 ≤ k) (hmax : k ≤ 64) :
    p.atMode k = true := by
  obtain ⟨_,h₀,h₁,h₂,h₃⟩ := h
  have hb (b : ℕ) (hh : p.batch b = true) (hl : 16*b+1 ≤ k) (hu : k < 16*b+1+16) :
      p.atMode k = true :=
    List.all_eq_true.mp hh _ (List.mem_range'.mpr ⟨k-(16*b+1),by omega,by omega⟩)
  rcases (show k ≤ 16 ∨ (17 ≤ k ∧ k ≤ 32) ∨ (33 ≤ k ∧ k ≤ 48) ∨ 49 ≤ k by omega)
    with h | h | h | h
  · exact hb _ h₀ (by omega) (by omega)
  · exact hb _ h₁ (by omega) (by omega)
  · exact hb _ h₂ (by omega) (by omega)
  · exact hb _ h₃ (by omega) (by omega)

theorem Plan.finite (p : Plan) (h : p.Checked) (c : Params) (hc : p.f.At c p.f.G)
    (hf : (p.f.profile 1).Valid) (hb : (p.f.profile 1).Band p.d)
    (matrices : ∀ k : ℕ, 1 ≤ k → k ≤ 64 → p.cut k ≠ 0 →
      ∀ n q, 0 ≤ (p.f.profile 1).augmented c k (p.cut k) p.d (p.floor k) n q) :
    (p.f.profile 1).FiniteTests c p.J 64 p.d := by
  refine ⟨hb,outer_safe p.f c hc hf 64 ?_,fun k hk hu => ?_⟩
  · have ho := of_decide_eq_true (show decide (0 < floorAt p.f 65 0 (1/65)) = true from h.1)
    norm_num
    exact ho
  · have hp := (Bool.and_eq_true_iff.mp (Plan.checked_mode h k hk hu)).1
    exact low_safe _ c hc hf k p.J p.d (p.cut k) (p.floor k) hk hb hp (matrices k hk hu)

end Transport.Proofs.RationalTest
