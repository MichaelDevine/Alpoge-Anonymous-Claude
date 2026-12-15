module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart11
import Proofs.ConvexMeasure.PlacedTensorLiouvilleChainMeasurableMemPart2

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
  have top : ∀ i ∈ Finset.Ico (2 * R) n, ConvexMeasureNs826.matrixLinearDef_900 (M := M) (S ⊓ z.step (R - i)) = ConvexMeasureNs826.matrixLinearDef_900 S := fun i hi => by
    have hi : (2 * R : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Ico.1 hi).1
    have le := z.anti (show (R : ℝ) - i ≤ -R by linarith)
    rw [h.2.1] at le
    rw [top_unique le, inf_top_eq]
  rw [← Finset.sum_range_add_sum_Ico _ hn, Finset.sum_congr rfl top, Finset.sum_const, Nat.card_Ico,
    nsmul_eq_mul, ← h.sum_mem_lem_1380 S, Nat.cast_sub hn]
  push_cast; ring

theorem sum_mem_lem_428 (a : ℕ → ℝ) (n : ℕ) :
    ∑ e ∈ Finset.range n, ∑ j ∈ Finset.range (e + 1), a j = ∑ j ∈ Finset.range n, (n - j : ℝ) * a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Finset.sum_range_succ, Nat.cast_succ, add_sub_right_comm, add_mul, one_mul,
      Finset.sum_add_distrib]
    ring

theorem convex_measure_le_lem_3814 (𝔟 : MatrixLinearNs1896 M) : 𝔟 ≤ MatrixLinearNs1896.const ⊤ :=
  MatrixLinearNs1896.convex_measure_iff_lem.2 fun _ => by simp [MatrixLinearNs1896.convex_measure_eq_lem_7372]
theorem mono_eventually_lem_6 (𝔟 : MatrixLinearNs1896 M) : MatrixLinearNs1896.const ⊥ ≤ 𝔟 :=
  MatrixLinearNs1896.convex_measure_iff_lem.2 fun _ => by simp [MatrixLinearNs1896.convex_measure_eq_lem_694]
private theorem integrable_ne_zero_lem (r : ℝ) : (fun a : ℝ => if a ≤ 0 then r else 0) =ᵐ[volume] fun a => if a < 0 then r else 0 := by
  filter_upwards [show ∀ᵐ a : ℝ, a ≠ 0 by rw [ae_iff]; simp] with a ha
  simp only [le_iff_lt_or_eq, ha, or_false]

theorem integrable_supp_integral_eq_lem (c : CoreArithmeticNs2430 M) (χ : MatrixLinearNs1896 M → ℝ) (h₀ : χ (MatrixLinearNs1896.const ⊥) = 0) {r : ℝ}
    (h₁ : χ (MatrixLinearNs1896.const ⊤) = r) : Integrable fun a => χ (c.step a) - if a < 0 then r else 0 := by
  obtain ⟨⟨lo, hlo⟩, ⟨hi, hhi⟩⟩ := And.intro c.low c.high
  have int := integrable_le_lem c.anti c.fin (lo := lo) (hi := hi)
    (fun a ha => le_antisymm (convex_measure_le_lem_3814 _) (hlo ▸ c.anti ha))
    (fun a ha => le_antisymm (hhi ▸ c.anti ha) (mono_eventually_lem_6 _)) χ h₀
  exact h₁ ▸ int.congr (EventuallyEq.rfl.sub (integrable_ne_zero_lem _))

theorem integrable_integral_le_lem_6 {L : Type*} [CoreArithmeticExtendNs4 L] (x y : FilteredRingGrading L) :
    Integrable (fun a => tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (x.step a)) y - if a < 0 then y.integrable_integral_eq_of_tendsto_lem else 0) ∧
      tensorLiouvilleDef_126 x y = ∫ a, (tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (x.step a)) y - if a < 0 then y.integrable_integral_eq_of_tendsto_lem else 0) := by
  have e := EventuallyEq.rfl.sub (integrable_ne_zero_lem y.integrable_integral_eq_of_tendsto_lem) (f := fun a => tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (x.step a)) y)
  exact ⟨(FilteredRingGrading.integrable_le_lem_10 x y).congr e, (FilteredRingGrading.integrable_integral_le_lem_6 x y).trans (integral_congr_ae e)⟩

theorem convex_measure_eq_of_matrix_det_lem_30 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : ConvexMeasureNs836 z R)
    (S : M.Sub Unit) : (MatrixLinearNs1896.const S).matrixDef_630 g z R = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) z := by
  rw [MatrixLinearNs1896.matrixDef_630, MatrixLinearNs1896.convex_measure_eq_of_matrix_det_lem_18 S hg, matrixDef_52, convex_measure_le_lem_648, sum_eq_lem_2432, MatrixLinearNs1896.convex_measure_eq_zero_lem_842,
    Fin.sum_univ_eq_sum_range (fun i => ConvexMeasureNs826.matrixLinearDef_900 (M := M) (S ⊓ z.step (R - i)))]
  linarith [hz.sum_mem_lem_1380 S]

theorem convex_measure_le_lem_1574 (c c' : CoreArithmeticNs2430 M) : c.convexMeasureDef_492 c' = c'.convexMeasureDef_492 c := by
  simp only [CoreArithmeticNs2430.convexMeasureDef_492, convex_measure_eq_lem_500]

theorem convex_measure_le_lem_214 {x C : ℝ} (hC : 0 ≤ C) (h : x ≤ C * √x) : √x ≤ C := by
  by_contra! hlt
  nlinarith [Real.mul_self_sqrt (Real.sqrt_pos.1 (hC.trans_lt hlt)).le]

end ConvexMeasureNs168
end ConvexMeasureNs2026
end PlacedTensorLiouville
