module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardLePred66
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs2250
import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
import Proofs.ConvexMeasure.IndepFramesSurjective

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.CoreArithmeticNs2430
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {E₁ E₂ : towerBound → ZMod (p ^ n)} {a c a' c' : ℕ → ℝ → ℝ≥0}

def zmodZmodDef_206 (E₁ E₂ : towerBound → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : towerBound → Fin 2 → ZMod (p ^ n) :=
  fun ω α => ![absZmodDef_14 E₁ E₂ s, absZmodDef_26 E₁ E₂ s] α ω

theorem zmod_eq_lem_570 (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (s : OnePoint (ZMod p)) : MatrixLinearNs1134 (zmodZmodDef_206 E₁ E₂ s) :=
  prime_integral_eq_lem.2 (matrix_linear_prop_of_zmod_lem_22 hE s).1

theorem convex_measure_prop_of_zmod_lem_4 (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (s : OnePoint (ZMod p)) :
    IsConvexMeasureEqPred184 (zmodZmodDef_206 E₁ E₂ s) (mvpoly_poly_eq_lem_28 E₁ E₂) := by
  intro ω ω' h
  have h' := (matrix_linear_prop_of_zmod_lem_22 (p := p) hE s).2.1 ω ω' h
  simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h'
  funext α
  fin_cases α
  · exact h'.1
  · exact h'.2

theorem convex_measure_eq_of_zmod_lem_68 (a c : ℕ → ℝ → ℝ≥0) (s : OnePoint (ZMod p)) :
    zmodDef_164 S n a c E₁ E₂ s = ideal_mem_of_mvpoly_poly_lem S n ![a, c] (zmodZmodDef_206 E₁ E₂ s) := by
  rw [ideal_mem_of_mvpoly_poly_lem, ConvexMeasureNs878.convex_measure_eq_lem_4176]
  rfl

theorem zmod_eq_lem_640 (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) : ∀ α, ConvexMeasureNs1910 n (![a, c] α) := by
  intro α
  fin_cases α
  · exact ha
  · exact hc

theorem convex_measure_prop_of_zmod_lem_274 (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (s : OnePoint (ZMod p)) :
    ConvexMeasureConeNs14 (zmodDef_164 S n a c E₁ E₂ s) ∧ ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E₁ E₂) (zmodDef_164 S n a c E₁ E₂ s) := by
  rw [convex_measure_eq_of_zmod_lem_68]
  exact ⟨(convex_measure_eq_lem_2708 S (zmod_eq_lem_640 ha hc)).coreArithmeticDef_824 _ (zmod_eq_lem_570 hE s),
    (convex_measure_eq_lem_2588 S (zmod_eq_lem_640 ha hc) (zmod_eq_lem_570 hE s)).mono (convex_measure_prop_of_zmod_lem_4 hE s)⟩

omit [W.IsDense] in
theorem convex_measure_eq_lem_3072 {b : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hb : ConvexMeasureNs1910 n b) : ConvexMeasureNs1910 n (a + b) := by
  obtain ⟨am, ⟨A, hA⟩, matrix_linear_eq_lem_2192, az⟩ := ha
  obtain ⟨mvpoly_poly_le_lem_86, ⟨B, hB⟩, poly_prop_of_coeff_lem_4, combinatoricsGraphDef_40⟩ := hb
  refine ⟨fun m => (am m).add (mvpoly_poly_le_lem_86 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (matrix_linear_eq_lem_2192 m μ) (poly_prop_of_coeff_lem_4 m μ), fun m hm => ?_⟩
  simp [az m hm, combinatoricsGraphDef_40 m hm]

omit [W.IsDense] in
theorem zmod_eq_lem_516 (x : W.M.F) : tensorLiouvilleDef_126 x x = norm_integral_eq_of_measurable_lem x ^ 2 := by
  simp [tensorLiouvilleDef_126]

theorem convex_measure_eq_of_zmod_lem_358 (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (ha' : ConvexMeasureNs1910 n a') (hc' : ConvexMeasureNs1910 n c')
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (s : OnePoint (ZMod p)) :
    dist (zmodDef_164 S n a c E₁ E₂ s) (zmodDef_164 S n a' c' E₁ E₂ s) ^ 2 = finrankSubmoduleLogDef p n a a' + finrankSubmoduleLogDef p n c c' := by
  rw [convex_measure_eq_of_zmod_lem_68, convex_measure_eq_of_zmod_lem_68,
    sum_eq_lem_2412 S (zmod_eq_lem_640 ha hc) (zmod_eq_lem_640 ha' hc') (zmod_eq_lem_570 hE s), Fin.sum_univ_two]
  rfl

theorem convex_measure_eq_of_zmod_lem_310 (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (s : OnePoint (ZMod p)) :
    norm_integral_eq_of_measurable_lem (zmodDef_164 S n a c E₁ E₂ s) ^ 2 = matrixMatrixDef_4 p n a a + matrixMatrixDef_4 p n c c := by
  rw [← zmod_eq_lem_516, convex_measure_eq_of_zmod_lem_68, sum_eq_lem_664 S (zmod_eq_lem_640 ha hc) (zmod_eq_lem_640 ha hc) (zmod_eq_lem_570 hE s),
    Fin.sum_univ_two]
  rfl

theorem convex_measure_eq_of_zmod_lem_330 (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (t : ℝ≥0) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (s : OnePoint (ZMod p)) : zmodDef_164 S n (t • a) (t • c) E₁ E₂ s = t • zmodDef_164 S n a c E₁ E₂ s := by
  rw [convex_measure_eq_of_zmod_lem_68, convex_measure_eq_of_zmod_lem_68, ← convex_measure_eq_of_zmod_lem_190 S (zmod_eq_lem_640 ha hc) t (zmod_eq_lem_570 hE s)]
  congr 1
  funext α
  fin_cases α <;> rfl

omit [W.IsDense] in
theorem convex_measure_eq_of_zmod_lem_166 (ha : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, a i μ = a' i μ) (hc : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c i μ = c' i μ)
    (s : OnePoint (ZMod p)) : zmodDef_164 S n a c E₁ E₂ s = zmodDef_164 S n a' c' E₁ E₂ s := by
  unfold zmodDef_164
  rw [convex_measure_eq_lem_4094 S ha, convex_measure_eq_lem_4094 S hc]

end AnalyticZeroFree.Cone.CoreArithmeticNs2430
