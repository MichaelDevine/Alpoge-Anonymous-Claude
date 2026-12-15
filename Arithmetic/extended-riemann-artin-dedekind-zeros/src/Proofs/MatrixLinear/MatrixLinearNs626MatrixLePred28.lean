module
public import Proofs.MatrixLinear.MatrixLinearNs2756CoeffSumMem
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

open scoped BigOperators Matrix

noncomputable section

namespace ArtinDedekindLSeries.Filter.MatrixLinearNs626

def IsMatrixLePred28 (r : ℕ) (v : Fin 3) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := matrixAbsDef_2 (R := ℝ) r v * MatrixLinearNs298 r v

def matrix_linear_exists_lem (r : ℕ) (v : Fin 3) {i : ℕ} (h : i + 1 ≤ r + 1) : Matrix (Fin (i + 1)) (Fin (i + 1)) ℝ :=
  fun k l => (IsMatrixLePred28 r v)⁻¹ (Fin.castLE h k) (Fin.castLE h l)

theorem matrix_det_eq_lem_104 (r : ℕ) (v : Fin 3) : Matrix.BlockTriangular (IsMatrixLePred28 r v) OrderDual.toDual :=
  fun _ _ hij => matrix_linear_prop_lem_48 r v (OrderDual.toDual_lt_toDual.1 hij)

theorem matrix_det_eq_zero_lem (r : ℕ) (v : Fin 3) : IsUnit (IsMatrixLePred28 r v).det := by
  rw [Matrix.det_of_isLowerTriangular _ (matrix_det_eq_lem_104 r v)]
  refine IsUnit.mk0 _ (Finset.prod_ne_zero_iff.2 fun l _ => ?_)
  rw [show IsMatrixLePred28 r v l l = sd r v l from matrix_linear_prop_lem_2484 r v l]
  exact (lt_of_lt_of_le (by positivity) (matrix_linear_le_lem_732 r v l)).ne'

theorem matrix_linear_eq_zero_lem_188 (r : ℕ) (v : Fin 3) {i : ℕ} (h : i + 1 ≤ r + 1) {k l : Fin (i + 1)} (artin_galois_exists_lem_838 : k < l) :
    matrix_linear_exists_lem r v h k l = 0 := by
  have h_ne_zero_hyp_832 := matrix_det_eq_lem_104 r v
  haveI := (IsMatrixLePred28 r v).invertibleOfIsUnitDet (matrix_det_eq_zero_lem r v)
  have hinv := Matrix.blockTriangular_inv_of_blockTriangular h_ne_zero_hyp_832
  exact hinv (OrderDual.toDual_lt_toDual.2 ((Fin.castLE_lt_castLE_iff h).2 artin_galois_exists_lem_838))

theorem matrix_linear_eq_lem_11902 (r : ℕ) (v : Fin 3) {i : ℕ} (h : i + 1 ≤ r + 1) (l : Fin (i + 1)) :
    matrix_linear_exists_lem r v h l l = 1 / sd r v (Fin.castLE h l) := by
  have h_ne_zero_hyp_832 := matrix_det_eq_lem_104 r v
  haveI := (IsMatrixLePred28 r v).invertibleOfIsUnitDet (matrix_det_eq_zero_lem r v)
  have hinv := Matrix.blockTriangular_inv_of_blockTriangular h_ne_zero_hyp_832
  set j := Fin.castLE h l
  have hmul : (IsMatrixLePred28 r v)⁻¹ * IsMatrixLePred28 r v = 1 := Matrix.nonsing_inv_mul _ (matrix_det_eq_zero_lem r v)
  have h1 := congrFun (congrFun hmul j) j
  rw [Matrix.mul_apply, Finset.sum_eq_single j, Matrix.one_apply_eq] at h1
  · have h2 : IsMatrixLePred28 r v j j = sd r v j := matrix_linear_prop_lem_2484 r v j
    rw [h2] at h1
    exact eq_one_div_of_mul_eq_one_left h1
  · intro b _ hb
    rcases lt_or_gt_of_ne hb with hlt | hgt
    · rw [show IsMatrixLePred28 r v b j = 0 from matrix_linear_prop_lem_48 r v hlt, mul_zero]
    · rw [hinv (OrderDual.toDual_lt_toDual.2 hgt), zero_mul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

theorem matrix_linear_eq_lem_5244 (r : ℕ) (v : Fin 3) {i : ℕ} (h : i + 1 ≤ r + 1) (y : Fin (r + 1) → ℝ)
    (k : Fin (i + 1)) :
    (matrix_linear_exists_lem r v h *ᵥ fun l => wittSubspaceDef_30 v y (Fin.castLE h l)) k = ((MatrixLinearNs298 r v)⁻¹ *ᵥ y) (Fin.castLE h k) := by
  have h_ne_zero_hyp_832 := matrix_det_eq_lem_104 r v
  haveI := (IsMatrixLePred28 r v).invertibleOfIsUnitDet (matrix_det_eq_zero_lem r v)
  have hinv := Matrix.blockTriangular_inv_of_blockTriangular h_ne_zero_hyp_832
  have h_measurable_hyp_14 : MatrixLinearNs298 r v * (MatrixLinearNs298 r v)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (det_eq_lem_248 r v)
  have e : IsMatrixLePred28 r v *ᵥ ((MatrixLinearNs298 r v)⁻¹ *ᵥ y) = wittSubspaceDef_30 v y := by
    rw [Matrix.mulVec_mulVec, IsMatrixLePred28, mul_assoc, h_measurable_hyp_14, mul_one]
    rfl
  have e2 : (IsMatrixLePred28 r v)⁻¹ *ᵥ wittSubspaceDef_30 v y = (MatrixLinearNs298 r v)⁻¹ *ᵥ y := by
    rw [← e, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (matrix_det_eq_zero_lem r v), Matrix.one_mulVec]
  rw [← e2]
  simp only [Matrix.mulVec, dotProduct, matrix_linear_exists_lem]
  apply Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h)
  · intro j hj
    have hlt : Fin.castLE h k < j := by
      by_contra hc
      push_neg at hc
      have hj' : (j : ℕ) < i + 1 := by
        have := Fin.le_def.1 hc
        simp only [Fin.coe_castLE] at this
        omega
      exact hj ⟨⟨j, hj'⟩, Fin.ext rfl⟩
    rw [hinv (OrderDual.toDual_lt_toDual.2 hlt), zero_mul]
  · intro m
    rfl

theorem matrix_linear_eq_lem_3926 {r : ℕ} (v : Fin 3) (Z : Fin (r + 1) → ℤ) (l : Fin (r + 1)) :
    ((wittSubspaceDef_30 v Z l : ℤ) : ℝ) = wittSubspaceDef_30 v (fun j => (Z j : ℝ)) l := by
  simp only [wittSubspaceDef_30, Matrix.mulVec, dotProduct]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rcases hnd : polynomial_rings_dvd_of_mvpoly_poly_lem v with _ | t <;> simp [matrixAbsDef_2, hnd, matrixDef_98]

end ArtinDedekindLSeries.Filter.MatrixLinearNs626
