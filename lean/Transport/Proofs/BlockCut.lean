/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.TailEntry
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset
namespace Transport.Proofs.Tail

def atIndex (P : Profile) (c : Params) (k : ℝ) (N : ℕ) (n q : ℕ → ℂ) (i : ℕ) :=
  entry P c k (spectrum (i+1) k) (n i) (q i) (cosAction P.a N n i)
    (cosAction P.b N q i) (cosAction P.p N q i)

lemma block_sum (P : Profile) (c : Params) (k : ℝ) (N : ℕ) (n q : ℕ → ℂ) :
    P.block c k N n q = ∑ i ∈ range N, atIndex P c k N n q i := rfl

def pad (N : ℕ) (v : ℕ → ℂ) (i : ℕ) := if i < N then v i else 0

private lemma action_pad (a : Harmonics) {N M : ℕ} (h : N ≤ M) (v : ℕ → ℂ) (i : ℕ) :
    cosAction a M (pad N v) i = cosAction a N v i := by
  unfold cosAction
  rw [← sum_subset (range_mono h) (f := fun j => (cosEntry a i j : ℂ) * pad N v j)
    (fun j _ hj => by simp [pad,mt mem_range.mpr hj])]
  exact sum_congr rfl fun j hj => by rw [pad,ite_eq_left (mem_range.mp hj)]

lemma block_pad (P : Profile) (c : Params) (k : ℝ) {N M : ℕ} (h : N ≤ M) (n q : ℕ → ℂ) :
    P.block c k M (pad N n) (pad N q) = P.block c k N n q := by
  rw [block_sum,block_sum,← sum_subset (range_mono h)
    (f := atIndex P c k M (pad N n) (pad N q)) (fun i _ hi => by
      unfold atIndex
      rw [pad,ite_eq_right (mt mem_range.mpr hi),pad,ite_eq_right (mt mem_range.mpr hi),zero_entry])]
  apply sum_congr rfl
  intro i hi
  simp only [atIndex,action_pad _ h]
  rw [pad,ite_eq_left (mem_range.mp hi),pad,ite_eq_left (mem_range.mp hi)]

private lemma action_near (a : Harmonics) {J d N i : ℕ} (ha : ∀ e ∈ a, e.1 ≤ d)
    (h : J+d ≤ N) (hi : i < J) (x : ℕ → ℂ) :
    cosAction a (J+d) x i = cosAction a N x i := by
  apply sum_subset (range_mono h)
  intro j _ hj
  have hji : i+d < j := by have := mt mem_range.mpr hj; omega
  rw [cosine_band a d i j ha (.inl hji),Complex.ofReal_zero,zero_mul]

private lemma action_far (a : Harmonics) {J d i : ℕ} (ha : ∀ e ∈ a, e.1 ≤ d)
    (hi : J+d ≤ i) (N : ℕ) (x : ℕ → ℂ) :
    cosAction a N x i = cosAction a N (high J x) i := by
  apply sum_congr rfl
  intro j _
  by_cases h : j < J
  · rw [cosine_band a d i j ha (.inr (by omega)),Complex.ofReal_zero,zero_mul,zero_mul]
  · rw [high,ite_eq_right h]

private lemma action_delta (a : Harmonics) {J M N : ℕ} (hj : J ≤ M) (h : M ≤ N)
    (x : ℕ → ℂ) (i : ℕ) :
    cosAction a M x i - cosAction a M (high J x) i =
      cosAction a N x i - cosAction a N (high J x) i := by
  simp only [cosAction,← sum_sub_distrib]
  apply sum_subset (range_mono h)
  intro j _ hmem
  have hm := mt mem_range.mpr hmem
  rw [high,ite_eq_right (show ¬ j < J by omega),sub_self]

private lemma entry_delta (P : Profile) (c : Params) (k r : ℝ) (n q u v w u' v' w' : ℂ) :
    entry P c k r n q u v w - entry P c k r n q u' v' w' =
    entry P c k r n q (u-u') (v-v') (w-w') - entry P c k r n q 0 0 0 := by
  simp only [entry_exact]
  simp only [realPair,Complex.sub_re,Complex.sub_im,Complex.zero_re,Complex.zero_im]
  ring

lemma block_delta (P : Profile) (c : Params) (k : ℝ) {J d N : ℕ} (hband : P.Band d)
    (h : J+d ≤ N) (n q : ℕ → ℂ) :
    P.block c k (J+d) n q - P.block c k (J+d) (high J n) (high J q) =
    P.block c k N n q - P.block c k N (high J n) (high J q) := by
  obtain ⟨ha,hb,hp⟩ := hband
  simp only [block_sum,← sum_sub_distrib]
  refine Eq.trans ?_ (sum_subset (range_mono h) (f := fun i =>
    atIndex P c k N n q i - atIndex P c k N (high J n) (high J q) i) ?_)
  · apply sum_congr rfl
    intro i _
    unfold atIndex
    by_cases hi : i < J
    · simp only [action_near _ ha h hi,action_near _ hb h hi,action_near _ hp h hi]
    · have hn : high J n i = n i := ite_eq_right hi
      have hq : high J q i = q i := ite_eq_right hi
      have hj : J ≤ J+d := by omega
      rw [hn,hq,entry_delta,action_delta P.a hj h,action_delta P.b hj h,action_delta P.p hj h,
        ← entry_delta]
  · intro i _ hi
    have hfar : J+d ≤ i := le_of_not_gt (mt mem_range.mpr hi)
    have hn : high J n i = n i := ite_eq_right (by omega)
    have hq : high J q i = q i := ite_eq_right (by omega)
    unfold atIndex
    rw [hn,hq,action_far P.a ha hfar N n,action_far P.b hb hfar N q,
      action_far P.p hp hfar N q,sub_self]

end Transport.Proofs.Tail
end
