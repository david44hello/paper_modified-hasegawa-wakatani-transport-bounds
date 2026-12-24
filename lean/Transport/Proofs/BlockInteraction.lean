/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.BlockExtension
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset Real
namespace Transport.Proofs.Tail

/-- One direction of the coupling between disjoint radial supports.
The three nonconstant cosine actions come from the other support. -/
def link (P : Profile) (t : ℝ) (n q u v w : ℂ) :=
  P.γ*realPair q w +
    2*t*(P.aE*realPair u (Complex.I*(n+q)) + P.aQ*realPair v (Complex.I*(n+q)))

def interaction (P : Profile) (k : ℝ) (N : ℕ) (n q x y : ℕ → ℂ) (i : ℕ) :=
  link P (k/spectrum (i+1) k) (n i) (q i)
    (cosAction P.a N x i) (cosAction P.b N y i) (cosAction P.p N y i)

private lemma add_entry (P : Profile) (c : Params) (k r : ℝ) (n q a b f u v w : ℂ) :
    entry P c k r n q (a+u) (b+v) (f+w) =
      entry P c k r n q a b f + link P (k/r) n q u v w := by
  have h (x y z : ℂ) : realPair (x+y) z = realPair x z + realPair y z := by
    simp [realPair]
    ring
  rw [entry_exact,entry_exact,link,h,h,pair_sum q f w]
  ring

private lemma add_action (a : Harmonics) (N J i : ℕ) (n : ℕ → ℂ) :
    cosAction a N n i = cosAction a N (pad J n) i + cosAction a N (high J n) i := by
  simp only [cosAction,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j < J <;> simp [high,pad,h]

lemma zero_link (P : Profile) (t : ℝ) (u v w : ℂ) : link P t 0 0 u v w = 0 := by
  simp [link,realPair]

private lemma split_index (P : Profile) (c : Params) (k : ℝ) (N J : ℕ) (n q : ℕ → ℂ) (i : ℕ) :
    atIndex P c k N n q i = atIndex P c k N (pad J n) (pad J q) i +
      atIndex P c k N (high J n) (high J q) i +
      interaction P k N (pad J n) (pad J q) (high J n) (high J q) i +
      interaction P k N (high J n) (high J q) (pad J n) (pad J q) i := by
  unfold atIndex interaction
  rw [add_action P.a N J i n,add_action P.b N J i q,add_action P.p N J i q]
  by_cases hi : i < J
  · have hn : high J n i = 0 := ite_eq_left hi
    have hq : high J q i = 0 := ite_eq_left hi
    have pn : pad J n i = n i := ite_eq_left hi
    have pq : pad J q i = q i := ite_eq_left hi
    rw [hn,hq,pn,pq,zero_entry,zero_link,add_zero,add_zero,add_entry]
  · have hn : high J n i = n i := ite_eq_right hi
    have hq : high J q i = q i := ite_eq_right hi
    have pn : pad J n i = 0 := ite_eq_right hi
    have pq : pad J q i = 0 := ite_eq_right hi
    rw [hn,hq,pn,pq,zero_entry,zero_link,zero_add,add_zero,
      add_comm (cosAction P.a N (pad J n) i), add_comm (cosAction P.b N (pad J q) i),
      add_comm (cosAction P.p N (pad J q) i),add_entry]

lemma split_block (P : Profile) (c : Params) (k : ℝ) {N J : ℕ} (h : J ≤ N) (n q : ℕ → ℂ) :
    P.block c k N n q = P.block c k J n q + P.block c k N (high J n) (high J q) +
      (∑ i ∈ range N, interaction P k N (pad J n) (pad J q) (high J n) (high J q) i) +
      (∑ i ∈ range N, interaction P k N (high J n) (high J q) (pad J n) (pad J q) i) := by
  rw [← block_pad P c k h n q]
  simp only [block_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => split_index P c k N J n q i

lemma high_action_zero (a : Harmonics) {d J i : ℕ} (ha : ∀ e ∈ a, e.1 ≤ d)
    (hi : i < J-d) (N : ℕ) (x : ℕ → ℂ) :
    cosAction a N (high J x) i = 0 := by
  refine sum_eq_zero fun j _ => ?_
  by_cases hj : j < J
  · simp [high,hj]
  · rw [cosine_band a d i j ha (.inl (by omega)),Complex.ofReal_zero,zero_mul]

lemma early_left (P : Profile) (k : ℝ) {d J : ℕ} (hb : P.Band d)
    (N : ℕ) (n q : ℕ → ℂ) (i : ℕ) (hi : i < J-d) :
    interaction P k N (pad J n) (pad J q) (high J n) (high J q) i = 0 := by
  rw [interaction,high_action_zero _ hb.1 hi,high_action_zero _ hb.2.1 hi,
    high_action_zero _ hb.2.2 hi]
  simp [link,realPair]

lemma early_right (P : Profile) (k : ℝ) (d J N : ℕ) (n q : ℕ → ℂ) (i : ℕ) (hi : i < J-d) :
    interaction P k N (high J n) (high J q) (pad J n) (pad J q) i = 0 := by
  have hj : i < J := by omega
  rw [interaction,high,ite_eq_left hj,high,ite_eq_left hj,zero_link]

end Transport.Proofs.Tail
end
