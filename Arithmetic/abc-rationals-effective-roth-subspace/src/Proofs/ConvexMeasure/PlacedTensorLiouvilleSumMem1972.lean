module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleTendstoEq602
import Proofs.ConvexMeasure.PlacedTensorLiouvilleChainMeasurableMem

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
namespace ConvexMeasureNs168
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem sum_mem_lem_1972 {z : M.F} {R : ℕ} (h : ConvexMeasureNs836 z R) (S : M.Sub Unit) {n : ℕ} (hn : 2 * R ≤ n) :
    tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) z + (n - R) * ConvexMeasureNs826.matrixLinearDef_900 S = ∑ i ∈ Finset.range n, ConvexMeasureNs826.matrixLinearDef_900 (M := M) (S ⊓ z.step (R - i)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [← h.sum_mem_lem_1380]
    push_cast
    ring
  | succ n hn ih =>
    have hn' : (2 * R : ℝ) ≤ n := by exact_mod_cast hn
    have top : z.step (R - n) = ⊤ := top_unique (h.2.1.ge.trans (z.anti (by linarith)))
    rw [Finset.sum_range_succ, ← ih, top, inf_top_eq]
    push_cast
    ring

theorem sum_mem_lem_428 (a : ℕ → ℝ) (n : ℕ) :
    ∑ e ∈ Finset.range n, ∑ j ∈ Finset.range (e + 1), a j = ∑ j ∈ Finset.range n, (n - j : ℝ) * a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ fun j => ((n + 1 : ℕ) - j : ℝ) * a j,
      Finset.sum_range_succ a, ← add_assoc, ← Finset.sum_add_distrib]
    push_cast
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring

theorem convex_measure_le_lem_3814 (𝔟 : MatrixLinearNs1896 M) : 𝔟 ≤ MatrixLinearNs1896.const ⊤ := MatrixLinearNs1896.convex_measure_iff_lem.2 fun e => le_top.trans (MatrixLinearNs1896.convex_measure_eq_lem_7372 e).ge
theorem mono_eventually_lem_6 (𝔟 : MatrixLinearNs1896 M) : MatrixLinearNs1896.const ⊥ ≤ 𝔟 := MatrixLinearNs1896.convex_measure_iff_lem.2 fun e => (MatrixLinearNs1896.convex_measure_eq_lem_694 e).le.trans bot_le

private theorem integrable_ne_zero_lem (r : ℝ) : (fun a : ℝ => if a ≤ 0 then r else 0) =ᵐ[volume] fun a => if a < 0 then r else 0 := by
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  simp only [le_iff_lt_or_eq, show a ≠ 0 from ha, or_false]

theorem integrable_supp_integral_eq_lem (c : CoreArithmeticNs2430 M) (χ : MatrixLinearNs1896 M → ℝ) (h₀ : χ (MatrixLinearNs1896.const ⊥) = 0) {r : ℝ}
    (h₁ : χ (MatrixLinearNs1896.const ⊤) = r) : Integrable fun a => χ (c.step a) - if a < 0 then r else 0 := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have := integrable_le_lem c.anti c.fin (fun a ha => (convex_measure_le_lem_3814 _).antisymm (hlo ▸ c.anti ha))
    (fun a ha => (hhi ▸ c.anti ha : c.step a ≤ _).antisymm (mono_eventually_lem_6 _)) χ h₀
  exact this.congr (EventuallyEq.rfl.sub (h₁ ▸ integrable_ne_zero_lem _))

theorem integrable_integral_le_lem_6 {L : Type*} [CoreArithmeticExtendNs4 L] (x y : FilteredRingGrading L) :
    Integrable (fun a => tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (x.step a)) y - if a < 0 then y.integrable_integral_eq_of_tendsto_lem else 0) ∧
      tensorLiouvilleDef_126 x y = ∫ a, (tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (x.step a)) y - if a < 0 then y.integrable_integral_eq_of_tendsto_lem else 0) :=
  ⟨(x.integrable_le_lem_10 y).congr (EventuallyEq.rfl.sub (integrable_ne_zero_lem _)),
    (x.integrable_integral_le_lem_6 y).trans (integral_congr_ae (EventuallyEq.rfl.sub (integrable_ne_zero_lem _)))⟩

theorem convex_measure_eq_of_matrix_det_lem_30 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : ConvexMeasureNs836 z R)
    (S : M.Sub Unit) : (MatrixLinearNs1896.const S).matrixDef_630 g z R = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) z := by
  rw [← MatrixLinearNs1896.matrix_linear_eq_lem_8522 hg _ hz, MatrixLinearNs1896.matrix_linear_eq_lem_1028 hg]

theorem convex_measure_le_lem_1574 (c c' : CoreArithmeticNs2430 M) : c.convexMeasureDef_492 c' = c'.convexMeasureDef_492 c := by simp only [CoreArithmeticNs2430.convexMeasureDef_492, convex_measure_eq_lem_500]

theorem convex_measure_le_lem_214 {x C : ℝ} (hC : 0 ≤ C) (h : x ≤ C * √x) : √x ≤ C := by
  by_contra! lt
  have pos : 0 < √x := hC.trans_lt lt
  nlinarith [Real.mul_self_sqrt (Real.sqrt_pos.1 pos).le]

end ConvexMeasureNs168
end ConvexMeasureNs2026
end PlacedTensorLiouville
