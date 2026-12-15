module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs18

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

theorem matrix_linear_exists_lem_158 {v : Fin k} {s : OnePoint K} (h : D.matrix_linear_prop_of_mvpoly_poly_lem_16 v (IsConvexMeasureExistsPred2 s) = 0) : ∃ c : K, D.g v 0 = c • matrixDef_26 s 0 := by
  induction s using OnePoint.rec with
  | infty =>
    refine ⟨D.g v 0 1, funext fun j => ?_⟩
    fin_cases j
    · simpa [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, IsConvexMeasureExistsPred2, matrixDef_26] using h
    · simp [matrixDef_26]
  | coe a =>
    refine ⟨D.g v 0 0, funext fun j => ?_⟩
    fin_cases j
    · simp [matrixDef_26]
    · simpa [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, IsConvexMeasureExistsPred2, matrixDef_26, eq_neg_iff_add_eq_zero, add_comm] using h

theorem inj_eq_lem_304 (hg : ∀ v, D.matrix_linear_prop_of_mvpoly_poly_lem_16 v (IsConvexMeasureExistsPred2 (nd v)) = 0) : Function.Injective nd := fun v w e => by
  by_contra ne
  obtain ⟨c, hc⟩ := matrix_linear_exists_lem_158 D (hg v)
  obtain ⟨c', hc'⟩ := matrix_linear_exists_lem_158 D (hg w)
  refine D.IsMatrixLePred24 ne ?_
  rw [hc, hc', e]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem combinatorics_graph_lt_lem_378 (s : OnePoint K) (a : Fin 2) : matrixDef_26 (Λ.up 1 s) 0 a = Λ.φ (matrixDef_26 s 0 a) := by
  induction s using OnePoint.rec <;> fin_cases a <;> simp [matrixDef_26, ConvexMeasureNs412.up]

def IsInjInjEqZeroPred (inj : Function.Injective nd) (f : ℕ) : Data2 M k :=
  injDef_72 ((inj_eq_lem_326 Λ f).comp inj) (fun v => Λ.Q f • D.z v) (fun v => Λ.q ^ f * D.R v)
    fun v => (D.int v).smul (Λ.q ^ f)

variable [Infinite K] (inj : Function.Injective nd) (hg : ∀ v, D.matrix_linear_prop_of_mvpoly_poly_lem_16 v (IsConvexMeasureExistsPred2 (nd v)) = 0)

include hg in
theorem convex_measure_eq_lem_6314 (f : ℕ) (s : OnePoint K) :
    (IsInjInjEqZeroPred D Λ inj f).matrixLinearDef_38.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 (Λ.matrix_linear_exists_of_poly_lem f s)) = Λ.Q f • D.matrixLinearDef_38.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s) := by
  induction f with
  | zero =>
    have := sum_eq_lem_1406 (IsInjInjEqZeroPred D Λ inj 0) D (Function.Embedding.refl _) 0
      (fun v => by simpa [IsInjInjEqZeroPred, injDef_72] using matrix_linear_exists_lem_158 D (hg v))
      (fun v => by simp [IsInjInjEqZeroPred, injDef_72, convex_measure_eq_lem_4910]) (fun w hw => absurd ⟨w, rfl⟩ hw) (IsConvexMeasureExistsPred2 s) 1 one_ne_zero
    simpa [convex_measure_eq_lem_4910] using this.symm
  | succ f ih =>
    rw [convex_measure_eq_lem_2036 Λ (IsInjInjEqZeroPred D Λ inj f) (IsInjInjEqZeroPred D Λ inj (f + 1))
      (fun v a => (congrArg (matrixDef_26 · 0 a) (Λ.abs_eq_lem_1388 f (nd v)).symm).trans (combinatorics_graph_lt_lem_378 Λ _ a))
      (fun v => (congrArg (· • D.z v) (inj_eq_lem_522 Λ f)).trans (mul_smul _ _ _)) _ (convex_measure_ne_zero_lem_80 _),
      ← Λ.matrix_linear_lt_lem_428, Λ.abs_eq_lem_1388, ih, inj_eq_lem_522, mul_smul]

include hg in
theorem convex_measure_eq_lem_990 (f : ℕ) : (IsInjInjEqZeroPred D Λ inj f).matrixLinearDef_38.convexMeasureDef_74 Λ f = Λ.Q f • D.matrixLinearDef_38.convexMeasureDef_74 Λ 0 :=
  ConvexMeasureNs1422.convex_measure_eq_lem_374 _ _ fun s => by
    rw [CoreArithmeticNs2430.convex_measure_eq_lem_1782, convex_measure_eq_lem_6314 D Λ inj hg, ConvexMeasureNs1422.convex_measure_le_lem_1786, CoreArithmeticNs2430.convex_measure_eq_lem_1782, Λ.matrix_linear_lt_lem_8]

variable {N : Finset (OnePoint K)} {z : OnePoint K → M.F} (hN : ConvexMeasureNs44 N nd) (hz : ∀ v, D.z v = z (nd v))
include hN hz

theorem det_le_lem_14 (f : ℕ) (c : CoreArithmeticNs2430 M) : IsSumLePred16 Λ N z f c = (IsInjInjEqZeroPred D Λ hN.inj f).PolynomialRingsLemmasNs c / Λ.Q f := by
  rw [IsSumLePred16, hN.sum_mem_lem_2, Data2.PolynomialRingsLemmasNs, sub_div, Finset.sum_div]
  refine congrArg (· - _) (Finset.sum_congr rfl fun v _ => ?_)
  rw [CoreArithmeticNs2430.convex_measure_eq_lem_1866, ← hz, ← c.matrix_linear_eq_lem_8522 ((IsInjInjEqZeroPred D Λ hN.inj f).det v) ((IsInjInjEqZeroPred D Λ hN.inj f).int v)]
  rfl

include hg

theorem convex_measure_le_lem_2524 (f : ℕ) (c : CoreArithmeticNs2430 M) : IsSumLePred16 Λ N z f c ≤ tensorLiouvilleDef_126 (c.convexMeasureDef_74 Λ f) (D.matrixLinearDef_38.convexMeasureDef_74 Λ 0) := by
  rw [det_le_lem_14 D Λ hN hz, div_le_iff₀' (NNReal.coe_pos.2 (Λ.core_arithmetic_le_lem_6550 f)), ← convex_measure_eq_lem_5064,
    ← convex_measure_eq_lem_990 D Λ hN.inj hg, CoreArithmeticNs2430.convex_measure_eq_lem_408]
  exact Data2.convex_measure_le_lem_1108 _ c

theorem convex_measure_le_lem_2920 {ξ : ConvexMeasureNs1422 Λ M} (h : ξ.ConvexMeasureNs310) : ConvexMeasureNs1422.PolynomialRingsLemmasNs N z ξ ≤ tensorLiouvilleDef_126 ξ (D.matrixLinearDef_38.convexMeasureDef_74 Λ 0) := by
  obtain ⟨f, c, low, lim, polynomial_rings_le_of_mvpoly_poly_lem_152, le⟩ := tendsto_exists_lem_14 N z h
  exact le_of_tendsto_of_tendsto' polynomial_rings_le_of_mvpoly_poly_lem_152 ((cont_eq_lem_206.tendsto (ξ, _)).comp (lim.prodMk_nhds tendsto_const_nhds))
    fun n => (le n).trans (convex_measure_le_lem_2524 D Λ hg hN hz _ _)

theorem convex_measure_le_lem_2172 : norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convexMeasureDef_74 Λ 0) ^ 2 ≤ ConvexMeasureNs1422.PolynomialRingsLemmasNs N z (D.matrixLinearDef_38.convexMeasureDef_74 Λ 0) := by
  have e : D.matrixLinearDef_38.convexMeasureDef_74 Λ 0 = (IsInjInjEqZeroPred D Λ hN.inj 0).matrixLinearDef_38.convexMeasureDef_74 Λ 0 := by
    rw [convex_measure_eq_lem_990 D Λ hN.inj hg, convex_measure_eq_lem_4910, one_smul]
  rw [e, ← convex_measure_eq_zero_lem_266, CoreArithmeticNs2430.convex_measure_eq_lem_408, ← Data2.convex_measure_eq_lem_2138]
  simpa [det_le_lem_14 D Λ hN hz, convex_measure_eq_lem_4910] using tendsto_exists_lem_10 (Λ := Λ) N z 0 (IsInjInjEqZeroPred D Λ hN.inj 0).matrixLinearDef_38

end ConvexMeasureNs948
end ConvexMeasureNs2026
end PlacedTensorLiouville
