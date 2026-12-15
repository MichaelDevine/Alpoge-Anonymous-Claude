module
public import Proofs.ConvexMeasure.TorusFourierNs14CardSumLe

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.TorusFourierNs14
open MeasureTheory Arithmetic2.V.EffectiveForm

namespace ConvexMeasureNs1972

theorem log_eq_lem_198 (G : ℕ → ℕ) (n : ℕ) :
    (28 / ((1 / ((n : ℝ) + 1)) * Real.log 2) + 3) ^ 7 *
        max ((G ⌈1 / ((1 / ((n : ℝ) + 1)) / 2)⌉₊ : ℕ) : ℝ) 0 =
      (28 * (n + 1) / Real.log 2 + 3) ^ 7 * (G (2 * n + 2) : ℝ) := by
  have h1 : 1 / ((1 / ((n : ℝ) + 1)) / 2) = ((2 * n + 2 : ℕ) : ℝ) := by
    push_cast; field_simp
  have h2 : 28 / ((1 / ((n : ℝ) + 1)) * Real.log 2) = 28 * (n + 1) / Real.log 2 := by
    field_simp
  rw [h1, Nat.ceil_natCast, h2, max_eq_left (Nat.cast_nonneg _)]

end ConvexMeasureNs1972

theorem convex_measure_prop_lem_794 (hK : CombinatoricsGraphNs582) (hR : CoreArithmeticNs1958) (hT : TorusFourierNs26)
    (hC : PolynomialRingsNs2136) : ConvexMeasureNs1972 := by
  intro G G' hG h_card_hyp_132 n N hN a
  have hbound := hK _ (hR G h_card_hyp_132)
  have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have h := hbound _ hε N hN a
  simp only at h
  rw [ConvexMeasureNs1972.log_eq_lem_198] at h
  rw [hT]
  refine h.trans ?_
  unfold normSumDef_12
  gcongr
  exact hC G G' hG n

end Arithmetic2.TorusFourierNs28.TorusFourierNs14
