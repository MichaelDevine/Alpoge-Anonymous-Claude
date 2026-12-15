module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs18Part2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
namespace ConvexMeasureNs948
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {k : ℕ} (D : Data2 M k) (Λ : ConvexMeasureNs412 K)
variable {nd : Fin k → OnePoint K}

theorem matrix_linear_exists_lem_158 {v : Fin k} {s : OnePoint K} (h : D.matrix_linear_prop_of_mvpoly_poly_lem_16 v (IsConvexMeasureExistsPred2 s) = 0) : ∃ c : K, D.g v 0 = c • matrixDef_26 s 0 :=
  by
  induction s using OnePoint.rec with
  | infty =>
    refine ⟨D.g v 0 1, funext fun i => ?_⟩
    simp [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, IsConvexMeasureExistsPred2] at h
    fin_cases i <;> simp [matrixDef_26, h]
  | coe a =>
    refine ⟨D.g v 0 0, funext fun i => ?_⟩
    simp [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, IsConvexMeasureExistsPred2] at h
    fin_cases i <;> simp [matrixDef_26]
    linear_combination h

theorem inj_eq_lem_304 (hg : ∀ v, D.matrix_linear_prop_of_mvpoly_poly_lem_16 v (IsConvexMeasureExistsPred2 (nd v)) = 0) : Function.Injective nd := by
  intro v w hvw
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨c, hc⟩ := matrix_linear_exists_lem_158 D (hg v)
  obtain ⟨c', hc'⟩ := matrix_linear_exists_lem_158 D (hg w)
  apply D.IsMatrixLePred24 coeff_ne_zero_of_val_lem
  rw [hc, hc', hvw]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem combinatorics_graph_lt_lem_378 (s : OnePoint K) (a : Fin 2) : matrixDef_26 (Λ.up 1 s) 0 a = Λ.φ (matrixDef_26 s 0 a) := by
  induction s using OnePoint.rec <;> fin_cases a <;> simp [ConvexMeasureNs412.up, matrixDef_26]

def IsInjInjEqZeroPred (inj : Function.Injective nd) (f : ℕ) : Data2 M k :=
  injDef_72 ((inj_eq_lem_326 Λ f).comp inj) (fun v => Λ.Q f • D.z v) (fun v => Λ.q ^ f * D.R v)
    fun v => (D.int v).smul (Λ.q ^ f)

variable [Infinite K] (inj : Function.Injective nd) (hg : ∀ v, D.matrix_linear_prop_of_mvpoly_poly_lem_16 v (IsConvexMeasureExistsPred2 (nd v)) = 0)

include hg in
theorem convex_measure_eq_lem_6314 (f : ℕ) (s : OnePoint K) :
    (IsInjInjEqZeroPred D Λ inj f).matrixLinearDef_38.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 (Λ.matrix_linear_exists_of_poly_lem f s)) = Λ.Q f • D.matrixLinearDef_38.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s) := by
  induction f generalizing s with
  | zero =>
    have e := sum_eq_lem_1406 (IsInjInjEqZeroPred D Λ inj 0) D (Function.Embedding.refl _) 0
      (fun v => by simpa [IsInjInjEqZeroPred, injDef_72] using matrix_linear_exists_lem_158 D (hg v))
      (fun v => by simp [IsInjInjEqZeroPred, injDef_72, convex_measure_eq_lem_4910]) (fun w hw => (hw ⟨w, rfl⟩).elim) (IsConvexMeasureExistsPred2 s) 1 one_ne_zero
    simp only [one_smul, Pi.zero_apply, Finset.sum_const_zero, Int.cast_zero, FilteredRingGrading.convex_measure_eq_lem_2798] at e
    simp [e, convex_measure_eq_lem_4910]
  | succ f ih =>
    rw [convex_measure_eq_lem_2036 Λ (IsInjInjEqZeroPred D Λ inj f) (IsInjInjEqZeroPred D Λ inj (f + 1))
      (fun v a => by simp [IsInjInjEqZeroPred, injDef_72, ← combinatorics_graph_lt_lem_378, ConvexMeasureNs412.abs_eq_lem_1388])
      (fun v => by simp [IsInjInjEqZeroPred, injDef_72, inj_eq_lem_522, mul_smul]) _ (convex_measure_ne_zero_lem_80 _),
      ← ConvexMeasureNs412.matrix_linear_lt_lem_428, ConvexMeasureNs412.abs_eq_lem_1388, ih, inj_eq_lem_522, mul_smul]

include hg in
theorem convex_measure_eq_lem_990 (f : ℕ) : (IsInjInjEqZeroPred D Λ inj f).matrixLinearDef_38.convexMeasureDef_74 Λ f = Λ.Q f • D.matrixLinearDef_38.convexMeasureDef_74 Λ 0 :=
  ConvexMeasureNs1422.convex_measure_eq_lem_374 _ _ fun s => by
  rw [CoreArithmeticNs2430.convex_measure_eq_lem_1782, convex_measure_eq_lem_6314 D Λ inj hg, ConvexMeasureNs1422.convex_measure_le_lem_1786, CoreArithmeticNs2430.convex_measure_eq_lem_1782, ConvexMeasureNs412.matrix_linear_lt_lem_8]

variable {N : Finset (OnePoint K)} {z : OnePoint K → M.F} (hN : ConvexMeasureNs44 N nd) (hz : ∀ v, D.z v = z (nd v))
include hN hz

theorem det_le_lem_14 (f : ℕ) (c : CoreArithmeticNs2430 M) : IsSumLePred16 Λ N z f c = (IsInjInjEqZeroPred D Λ hN.inj f).PolynomialRingsLemmasNs c / Λ.Q f := by
  rw [IsSumLePred16, Data2.PolynomialRingsLemmasNs, hN.sum_mem_lem_2, sub_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [CoreArithmeticNs2430.convex_measure_eq_lem_1866, ← hz]
  congr 1
  exact CoreArithmeticNs2430.matrix_linear_eq_lem_8522 ((IsInjInjEqZeroPred D Λ hN.inj f).det v) c ((IsInjInjEqZeroPred D Λ hN.inj f).int v)

include hg

theorem convex_measure_le_lem_2524 (f : ℕ) (c : CoreArithmeticNs2430 M) : IsSumLePred16 Λ N z f c ≤ tensorLiouvilleDef_126 (c.convexMeasureDef_74 Λ f) (D.matrixLinearDef_38.convexMeasureDef_74 Λ 0) := by
  have hQ : (0 : ℝ) < Λ.Q f := by exact_mod_cast Λ.core_arithmetic_le_lem_6550 f
  rw [det_le_lem_14 D Λ hN hz, div_le_iff₀ hQ]
  calc _ ≤ c.convexMeasureDef_492 (IsInjInjEqZeroPred D Λ hN.inj f).matrixLinearDef_38 := Data2.convex_measure_le_lem_1108 _ c
    _ = _ := by
      rw [← CoreArithmeticNs2430.convex_measure_eq_lem_408 c _ f (Λ := Λ), convex_measure_eq_lem_990 D Λ hN.inj hg, convex_measure_eq_lem_5064, mul_comm]

theorem convex_measure_le_lem_2920 {ξ : ConvexMeasureNs1422 Λ M} (h : ξ.ConvexMeasureNs310) : ConvexMeasureNs1422.PolynomialRingsLemmasNs N z ξ ≤ tensorLiouvilleDef_126 ξ (D.matrixLinearDef_38.convexMeasureDef_74 Λ 0) := by
  obtain ⟨f, c, low, hc, polynomial_rings_le_of_mvpoly_poly_lem_152, hle⟩ := tendsto_exists_lem_14 N z h
  have hcont : Continuous fun x : ConvexMeasureNs1422 Λ M => tensorLiouvilleDef_126 x (D.matrixLinearDef_38.convexMeasureDef_74 Λ 0) :=
    cont_eq_lem_206.comp (continuous_id.prodMk continuous_const)
  exact le_of_tendsto_of_tendsto' polynomial_rings_le_of_mvpoly_poly_lem_152 ((hcont.tendsto ξ).comp hc)
    fun n => (hle n).trans (convex_measure_le_lem_2524 D Λ hg hN hz _ _)

theorem convex_measure_le_lem_2172 : norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convexMeasureDef_74 Λ 0) ^ 2 ≤ ConvexMeasureNs1422.PolynomialRingsLemmasNs N z (D.matrixLinearDef_38.convexMeasureDef_74 Λ 0) := by
  have h0 := convex_measure_eq_lem_990 D Λ hN.inj hg 0
  rw [convex_measure_eq_lem_4910, one_smul] at h0
  have e := tendsto_exists_lem_10 N z 0 (IsInjInjEqZeroPred D Λ hN.inj 0).matrixLinearDef_38 (Λ := Λ)
  rw [det_le_lem_14 D Λ hN hz, convex_measure_eq_lem_4910, NNReal.coe_one, div_one, Data2.convex_measure_eq_lem_2138,
    ← CoreArithmeticNs2430.convex_measure_eq_lem_408 _ _ 0 (Λ := Λ), h0, convex_measure_eq_zero_lem_266] at e
  exact e

end ConvexMeasureNs948
end ConvexMeasureNs2026
end PlacedTensorLiouville
