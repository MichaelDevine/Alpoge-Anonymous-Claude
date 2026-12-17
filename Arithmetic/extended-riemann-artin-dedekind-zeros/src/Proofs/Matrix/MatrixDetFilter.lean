module
public import Proofs.Polynomial.PolyMatrixDetMem5
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

open scoped BigOperators Matrix

noncomputable section

namespace aux_sym_10207.Filter.aux_sym_2191

def matrixDef_246 (r : ℕ) (v : Fin 3) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := matrixDef_64 (R := ℝ) r v * aux_sym_998 r v

def aux_sym_53 (r : ℕ) (v : Fin 3) {i : ℕ} (h : i + 1 ≤ r + 1) : Matrix (Fin (i + 1)) (Fin (i + 1)) ℝ :=
  fun k l => (matrixDef_246 r v)⁻¹ (Fin.castLE h k) (Fin.castLE h l)

theorem matrix_lem_50 (r : ℕ) (v : Fin 3) : Matrix.BlockTriangular (matrixDef_246 r v) OrderDual.toDual :=
  fun _ _ hij => aux_sym_414 r v (OrderDual.toDual_lt_toDual.1 hij)

theorem det_lem_6 (r : ℕ) (v : Fin 3) : IsUnit (matrixDef_246 r v).det := by
  rw [Matrix.det_of_isLowerTriangular _ (matrix_lem_50 r v)]
  refine IsUnit.mk0 _ (Finset.prod_ne_zero_iff.2 fun l _ => ?_)
  rw [show matrixDef_246 r v l l = sd r v l from aux_eq_lem_15974 r v l]
  exact (lt_of_lt_of_le (by positivity) (aux_le_lem_3129 r v l)).ne'

theorem aux_eq_zero_lem_279 (r : ℕ) (v : Fin 3) {i : ℕ} (h : i + 1 ≤ r + 1) {k l : Fin (i + 1)} (aux_sym_8910 : k < l) :
    aux_sym_53 r v h k l = 0 := by
  have h_step_23698 := matrix_lem_50 r v
  haveI := (matrixDef_246 r v).invertibleOfIsUnitDet (det_lem_6 r v)
  have hinv := Matrix.blockTriangular_inv_of_blockTriangular h_step_23698
  exact hinv (OrderDual.toDual_lt_toDual.2 ((Fin.castLE_lt_castLE_iff h).2 aux_sym_8910))

theorem aux_eq_lem_14057 (r : ℕ) (v : Fin 3) {i : ℕ} (h : i + 1 ≤ r + 1) (l : Fin (i + 1)) :
    aux_sym_53 r v h l l = 1 / sd r v (Fin.castLE h l) := by
  have h_step_23698 := matrix_lem_50 r v
  haveI := (matrixDef_246 r v).invertibleOfIsUnitDet (det_lem_6 r v)
  have hinv := Matrix.blockTriangular_inv_of_blockTriangular h_step_23698
  set j := Fin.castLE h l
  have hmul : (matrixDef_246 r v)⁻¹ * matrixDef_246 r v = 1 := Matrix.nonsing_inv_mul _ (det_lem_6 r v)
  have h1 := congrFun (congrFun hmul j) j
  rw [Matrix.mul_apply, Finset.sum_eq_single j, Matrix.one_apply_eq] at h1
  · have h2 : matrixDef_246 r v j j = sd r v j := aux_eq_lem_15974 r v j
    rw [h2] at h1
    exact eq_one_div_of_mul_eq_one_left h1
  · intro b _ hb
    rcases lt_or_gt_of_ne hb with hlt | hgt
    · rw [show matrixDef_246 r v b j = 0 from aux_sym_414 r v hlt, mul_zero]
    · rw [hinv (OrderDual.toDual_lt_toDual.2 hgt), zero_mul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

theorem aux_eq_lem_6210 (r : ℕ) (v : Fin 3) {i : ℕ} (h : i + 1 ≤ r + 1) (y : Fin (r + 1) → ℝ)
    (k : Fin (i + 1)) :
    (aux_sym_53 r v h *ᵥ fun l => aux_decl_460 v y (Fin.castLE h l)) k = ((aux_sym_998 r v)⁻¹ *ᵥ y) (Fin.castLE h k) := by
  have h_step_23698 := matrix_lem_50 r v
  haveI := (matrixDef_246 r v).invertibleOfIsUnitDet (det_lem_6 r v)
  have hinv := Matrix.blockTriangular_inv_of_blockTriangular h_step_23698
  have h_step_5902 : aux_sym_998 r v * (aux_sym_998 r v)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (det_lem_40 r v)
  have e : matrixDef_246 r v *ᵥ ((aux_sym_998 r v)⁻¹ *ᵥ y) = aux_decl_460 v y := by
    rw [Matrix.mulVec_mulVec, matrixDef_246, mul_assoc, h_step_5902, mul_one]
    rfl
  have e2 : (matrixDef_246 r v)⁻¹ *ᵥ aux_decl_460 v y = (aux_sym_998 r v)⁻¹ *ᵥ y := by
    rw [← e, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (det_lem_6 r v), Matrix.one_mulVec]
  rw [← e2]
  simp only [Matrix.mulVec, dotProduct, aux_sym_53]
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

theorem aux_eq_lem_4723 {r : ℕ} (v : Fin 3) (Z : Fin (r + 1) → ℤ) (l : Fin (r + 1)) :
    ((aux_decl_460 v Z l : ℤ) : ℝ) = aux_decl_460 v (fun j => (Z j : ℝ)) l := by
  simp only [aux_decl_460, Matrix.mulVec, dotProduct]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rcases hnd : aux_sym_115 v with _ | t <;> simp [matrixDef_64, hnd, matrixDef_35]

end aux_sym_10207.Filter.aux_sym_2191
