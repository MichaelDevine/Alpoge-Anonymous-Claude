module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart62
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart61
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogEventually42
public import Proofs.MatrixLinear.PlacedTensorLiouvilleRingPolynomialRingsEqPart2

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.ConvexMeasureNs2026

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

open Classical in
def zmodZmodDef_216 (g : Matrix (Fin 2) (Fin 2) K) : OnePoint K :=
  if g 0 0 = 0 then OnePoint.infty else OnePoint.some (-(g 0 1) / g 0 0)

theorem matrix_linear_eq_zero_of_matrix_lem_100 (g : Matrix (Fin 2) (Fin 2) K) :
    g 0 0 * (IsConvexMeasureExistsPred2 (zmodZmodDef_216 g)).1 + g 0 1 * (IsConvexMeasureExistsPred2 (zmodZmodDef_216 g)).2 = 0 := by
  unfold zmodZmodDef_216
  by_cases h : g 0 0 = 0
  · rw [if_pos h]
    simp [IsConvexMeasureExistsPred2, h]
  · rw [if_neg h]
    simp only [IsConvexMeasureExistsPred2, OnePoint.elim_some]
    field_simp
    ring

private theorem convex_measure_ne_zero_lem_80 (s : OnePoint K) : IsConvexMeasureExistsPred2 s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [IsConvexMeasureExistsPred2]
  | coe a => simp [IsConvexMeasureExistsPred2]

theorem matrix_linear_eq_of_matrix_det_lem_26 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) :
    ∃ a : K, matrixDef_26 (zmodZmodDef_216 g) 0 = a • g 0 := by
  unfold zmodZmodDef_216
  by_cases h : g 0 0 = 0
  · have matrix_linear_le_lem_662 : g 0 1 ≠ 0 := by
      intro h1
      apply hg
      rw [Matrix.det_fin_two, h, h1]
      ring
    refine ⟨(g 0 1)⁻¹, ?_⟩
    rw [if_pos h]
    ext j
    fin_cases j <;> simp [matrixDef_26, h, matrix_linear_le_lem_662]
  · refine ⟨(g 0 0)⁻¹, ?_⟩
    rw [if_neg h]
    ext j
    fin_cases j <;> simp [matrixDef_26, h] <;> field_simp

theorem inj_eq_lem_246 {k : ℕ} (D : Data2 M k) : Function.Injective fun v => zmodZmodDef_216 (D.g v) := by
  intro v w hvw
  by_contra coeff_ne_zero_of_val_lem
  apply D.IsMatrixLePred24 coeff_ne_zero_of_val_lem
  have h1 := matrix_linear_eq_zero_of_matrix_lem_100 (D.g v)
  have h2 := matrix_linear_eq_zero_of_matrix_lem_100 (D.g w)
  simp only at hvw
  rw [← hvw] at h2
  have matrix_linear_exists_lem_288 := convex_measure_ne_zero_lem_80 (zmodZmodDef_216 (D.g v))
  have e1 : (D.g v 0 0 * D.g w 0 1 - D.g v 0 1 * D.g w 0 0) * (IsConvexMeasureExistsPred2 (zmodZmodDef_216 (D.g v))).1 = 0 := by
    linear_combination D.g w 0 1 * h1 - D.g v 0 1 * h2
  have e2 : (D.g v 0 0 * D.g w 0 1 - D.g v 0 1 * D.g w 0 0) * (IsConvexMeasureExistsPred2 (zmodZmodDef_216 (D.g v))).2 = 0 := by
    linear_combination D.g v 0 0 * h2 - D.g w 0 0 * h1
  by_cases hp1 : (IsConvexMeasureExistsPred2 (zmodZmodDef_216 (D.g v))).1 = 0
  · have hp2 : (IsConvexMeasureExistsPred2 (zmodZmodDef_216 (D.g v))).2 ≠ 0 := fun h => matrix_linear_exists_lem_288 (Prod.ext hp1 h)
    have := (mul_eq_zero.1 e2).resolve_right hp2
    linear_combination this
  · have := (mul_eq_zero.1 e1).resolve_right hp1
    linear_combination this

theorem matrix_linear_eq_of_matrix_det_lem_14 (c : CoreArithmeticNs2430 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) :
    c.convex_measure_le_lem_46 (matrixDef_26 (zmodZmodDef_216 g)) z = c.convex_measure_le_lem_46 g z := by
  obtain ⟨a, ha⟩ := matrix_linear_eq_of_matrix_det_lem_26 hg
  have hg' : (matrixDef_26 (zmodZmodDef_216 g)).det ≠ 0 := by
    rw [det_ne_zero_lem_108]
    exact one_ne_zero
  have core_arithmetic_exists_lem_630 : ∀ t, (c.step t).convex_measure_le_lem_46 (matrixDef_26 (zmodZmodDef_216 g)) z = (c.step t).convex_measure_le_lem_46 g z := fun t =>
    MatrixLinearNs1896.matrix_linear_eq_of_matrix_det_lem_120 hg (c.step t) hg' ha z
  simp only [CoreArithmeticNs2430.convex_measure_le_lem_46, core_arithmetic_exists_lem_630]

theorem matrix_linear_lt_lem_8 (Λ : ConvexMeasureNs412 K) (s : OnePoint K) : Λ.matrix_linear_exists_of_poly_lem 0 s = s := by
  induction s using OnePoint.rec <;> rfl

theorem matrix_linear_eq_lem_2442 {c c' : CoreArithmeticNs2430 M} (h : c.step = c'.step) : c = c' := by
  cases c
  cases c'
  simp only at h
  subst h
  rfl

end AnalyticZeroFree
