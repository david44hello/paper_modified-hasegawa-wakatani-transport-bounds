/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Transport.Proofs.ClippedVariance
public import Transport.Proofs.SkewFlux
public import Transport.Proofs.OvershootLoss
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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


namespace Truncation
variable {c : Params} {u : Fields} {t : ℝ} {f g : Field} {F G : ℕ → Field}

/-- Bounded convergence on a closed cell. The limiting gradients can jump
at a level set even when all the approximating sections are continuous. -/
structure Approx (c : Params) (t : ℝ) (F : ℕ → Field) (f : Field) : Prop where
  time : 0 ≤ t
  reg : ∀ n, Regular (F n)
  bound : ∃ B : ℝ, ∀ n, ∀ z ∈ cell c, ‖sectionAt (F n) t z‖ ≤ B
  point : ∀ z ∈ cell c, Tendsto (fun n => sectionAt (F n) t z) atTop (𝓝 (sectionAt f t z))

lemma constant (c : Params) (ht : 0 ≤ t) (hf : Regular f) :
    Approx c t (fun _ => f) f := by
  have hc : ContinuousOn (sectionAt f t) (cell c) :=
    hf.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hp => ⟨ht,hp.1,mem_univ _⟩)
  obtain ⟨B,hB⟩ := (cell_compact c).exists_bound_of_continuousOn hc
  exact ⟨ht,fun _ => hf,⟨B,fun _ => hB⟩,fun _ _ => tendsto_const_nhds⟩

lemma Approx.replace (h : Approx c t F f) (hg : ∀ n, Regular (G n))
    (he : ∀ n, ∀ z ∈ cell c, sectionAt (G n) t z = sectionAt (F n) t z) :
    Approx c t G f := by
  obtain ⟨B,hB⟩ := h.bound
  exact ⟨h.time,hg,⟨B,fun n z hz => (he n z hz).symm ▸ hB n z hz⟩,
    fun z hz => (h.point z hz).congr' (Eventually.of_forall fun n => (he n z hz).symm)⟩

lemma Approx.sub (h : Approx c t F f) (k : Approx c t G g) :
    Approx c t (fun n => F n - G n) (f-g) := by
  obtain ⟨A,hA⟩ := h.bound
  obtain ⟨B,hB⟩ := k.bound
  exact ⟨h.time,fun n => (h.reg n).diff (k.reg n),
    ⟨A+B,fun n z hz => (norm_sub_le _ _).trans (add_le_add (hA n z hz) (hB n z hz))⟩,
    fun z hz => (h.point z hz).sub (k.point z hz)⟩

lemma Approx.mul (h : Approx c t F f) (k : Approx c t G g) :
    Approx c t (fun n => F n * G n) (f*g) := by
  obtain ⟨A,hA⟩ := h.bound
  obtain ⟨B,hB⟩ := k.bound
  refine ⟨h.time,fun n => (h.reg n).prod (k.reg n),⟨A*B,?_⟩,
    fun z hz => (h.point z hz).mul (k.point z hz)⟩
  intro n z hz
  exact (norm_mul_le _ _).trans (mul_le_mul (hA n z hz) (hB n z hz)
    (norm_nonneg _) ((norm_nonneg _).trans (hA n z hz)))

lemma Approx.physical (h : Approx c t F f) : Excursions.Converges c t F f := by
  obtain ⟨B,hB⟩ := h.bound
  let μ := volume.restrict (cell c)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (cell_compact c).measure_lt_top.ne
  have ha : ∀ᵐ z ∂μ, z ∈ cell c := ae_restrict_mem (cell_compact c).measurableSet
  have hm (n) : AEStronglyMeasurable (sectionAt (F n) t) μ :=
    (Layers.rect_int c (Subset.refl _) (h.reg n) h.time).aestronglyMeasurable
  have hl : AEStronglyMeasurable (sectionAt f t) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hm (ha.mono h.point)
  have hb (z) (hz : z ∈ cell c) : ‖sectionAt f t z‖ ≤ B :=
    le_of_tendsto (h.point z hz).norm (Eventually.of_forall fun n => hB n z hz)
  unfold Excursions.Converges
  rw [SpectralFlux.cell_closed]
  refine ⟨MemLp.of_bound (μ := μ) hl B (ha.mono hb),
    fun n => MemLp.of_bound (μ := μ) (hm n) B (ha.mono (hB n)),?_⟩
  have hh : Tendsto (fun n => ∫ z, (sectionAt (F n) t z-sectionAt f t z)^2 ∂μ) atTop
      (𝓝 (∫ _ : ℝ × ℝ, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (B+B)^2)
    · intro n
      simp only [sq]
      exact ((hm n).sub hl).mul ((hm n).sub hl)
    · exact integrable_const _
    · intro n
      filter_upwards [ha] with z hz
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add (hB n z hz) (hb z hz))) 2
    · filter_upwards [ha] with z hz
      simpa using ((h.point z hz).sub_const (sectionAt f t z)).pow 2
  rw [integral_zero] at hh
  exact hh

end Truncation

end Transport.Proofs
end
