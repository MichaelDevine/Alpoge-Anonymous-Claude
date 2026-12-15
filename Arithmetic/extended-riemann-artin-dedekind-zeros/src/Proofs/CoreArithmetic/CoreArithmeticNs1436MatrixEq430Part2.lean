module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticNs760Part2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrix76

@[expose] public section

open Matrix Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1436
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

variable {M N : CoreArithmeticNs170.{0} ℚ} {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

theorem matrix_eq_lem_430 (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    (det_ne_zero_of_lin_indep_lem q U).map p = det_ne_zero_of_lin_indep_lem (p * q) U := by
  rw [det_ne_zero_of_lin_indep_lem, apply_sup_eq_sup_comp _ (core_arithmetic_prop_of_matrix_lem_2 p) (matrix_eq_lem_58 p)]
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [Function.comp_apply, Sub.matrix_linear_eq_of_matrix_lem_1176]
  congr 1

theorem core_arithmetic_eq_of_matrix_lem_666 (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit)
    (U' : ι' → M.Sub Unit) :
    det_ne_zero_of_lin_indep_lem (fromCols q q') (Sum.elim U U') = det_ne_zero_of_lin_indep_lem q U ⊔ det_ne_zero_of_lin_indep_lem q' U' := by
  rw [det_ne_zero_of_lin_indep_lem, ← univ_disjSum_univ, sup_disjSum]; rfl

theorem matrix_eq_lem_2734 [DecidableEq κ] (K : κ → M.Sub Unit) :
    det_ne_zero_of_lin_indep_lem (1 : Matrix κ κ ℚ) K = polynomial_rings_eq_lem_4394 (1 : Matrix κ κ ℚ) K := by
  apply le_antisymm
  · refine Finset.sup_le fun k _ => Finset.le_inf fun j _ => ?_
    refine Sub.submodule_matrix_iff_lem_4.1 ((Sub.matrix_linear_eq_of_matrix_lem_1176 _ _ _).le.trans ?_)
    rw [Sub.suppSumDef.eq_1]
    by_cases h : j = k
    · subst h
      convert (Sub.matrix_eq_lem (K j)).le using 2
      ext; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    · convert bot_le
      convert matrix_abs_lt_lem_54 (K k) using 2
      ext; simp [Matrix.mulVec, dotProduct, Matrix.one_apply, h]
  · refine core_arithmetic_le_of_matrix_sum_lem (fun j => of fun _ m => (1 : Matrix κ κ ℚ) j m)
      (fun j => of fun m _ => (1 : Matrix κ κ ℚ) m j) ?_ fun j => ?_
    · ext m n; simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply]
    · exact (Sub.suppSumDef.eq_1 _ _).symm.le.trans
        (Finset.le_sup (f := fun k => Sub.suppSumDef (fun m => (1 : Matrix κ κ ℚ) m k) (K k)) (mem_univ j))

theorem core_arithmetic_eq_of_matrix_lem_570 (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (K : κ → M.Sub Unit) :
    (polynomial_rings_eq_lem_4394 p K).tensorLiouvilleDef_10 q = polynomial_rings_eq_lem_4394 (p * q) K := by
  rw [polynomial_rings_eq_lem_4394, apply_inf_eq_inf_comp _ (matrix_eq_lem_32 q) (matrix_mem_lem q)]
  refine Finset.inf_congr rfl fun k _ => ?_
  exact (Sub.submodule_matrix_abs_lt_lem _ q (K k)).trans (by congr 1)

theorem core_arithmetic_eq_of_matrix_lem_492 (φ : M.Hom N) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    φ.app μ (det_ne_zero_of_lin_indep_lem q U) = det_ne_zero_of_lin_indep_lem q (φ.app Unit ∘ U) := by
  simp [det_ne_zero_of_lin_indep_lem, map_finset_sup, Hom.matrix_linear_mem_lem_858, Function.comp_def]

theorem matrix_linear_eq_lem_11956 (φ : M.Hom N) (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) :
    φ.app μ (polynomial_rings_eq_lem_4394 p K) = polynomial_rings_eq_lem_4394 p (φ.app Unit ∘ K) := by
  simp only [polynomial_rings_eq_lem_4394, map_finset_inf]
  exact Finset.inf_congr rfl fun k _ => φ.matrix_fld_26 _ _

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1436
