module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticNs760
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrix76

@[expose] public section

open Matrix Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1436
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

variable {M N : CoreArithmeticNs170.{0} ℚ} {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

theorem matrix_eq_lem_430 (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) : (det_ne_zero_of_lin_indep_lem q U).map p = det_ne_zero_of_lin_indep_lem (p * q) U := by
  unfold det_ne_zero_of_lin_indep_lem
  rw [Finset.apply_sup_eq_sup_comp (Sub.map p) (Sub.core_arithmetic_prop_of_matrix_lem_2 p) (Sub.matrix_eq_lem_58 p)]
  refine Finset.sup_congr rfl fun i _ => ?_
  exact Sub.matrix_eq_lem_46 p _ (U i)

theorem core_arithmetic_eq_of_matrix_lem_666 (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    det_ne_zero_of_lin_indep_lem (fromCols q q') (Sum.elim U U') = det_ne_zero_of_lin_indep_lem q U ⊔ det_ne_zero_of_lin_indep_lem q' U' := by
  unfold det_ne_zero_of_lin_indep_lem
  rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem matrix_eq_lem_2734 [DecidableEq κ] (K : κ → M.Sub Unit) :
    det_ne_zero_of_lin_indep_lem (1 : Matrix κ κ ℚ) K = polynomial_rings_eq_lem_4394 (1 : Matrix κ κ ℚ) K := by
  refine le_antisymm (Finset.sup_le fun i _ => Finset.le_inf fun k _ => ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    change (fun _ => ∑ m, (1 : Matrix κ κ ℚ) k m • ∑ u, (1 : Matrix κ κ ℚ) m i • x u) ∈ (K k).1
    by_cases h : k = i
    · subst h
      simpa [one_apply] using hx
    · convert (K k).1.zero_mem using 1
      funext
      simp [one_apply, h]
  · refine core_arithmetic_le_of_matrix_sum_lem (fun k => of fun _ m => (1 : Matrix κ κ ℚ) k m)
      (fun k => of fun m _ => (1 : Matrix κ κ ℚ) m k) ?_
      fun k => Finset.le_sup (f := fun i => Sub.suppSumDef (fun m => (1 : Matrix κ κ ℚ) m i) (K i)) (mem_univ k)
    ext k l
    simp [Matrix.sum_apply, mul_apply, one_apply]

theorem core_arithmetic_eq_of_matrix_lem_570 (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (K : κ → M.Sub Unit) :
    (polynomial_rings_eq_lem_4394 p K).tensorLiouvilleDef_10 q = polynomial_rings_eq_lem_4394 (p * q) K := by
  unfold polynomial_rings_eq_lem_4394
  rw [Finset.apply_inf_eq_inf_comp (Sub.tensorLiouvilleDef_10 q) (Sub.matrix_eq_lem_32 q) (Sub.matrix_mem_lem q)]
  refine Finset.inf_congr rfl fun i _ => ?_
  exact Sub.submodule_matrix_abs_lt_lem _ q (K i)

theorem core_arithmetic_eq_of_matrix_lem_492 (φ : M.Hom N) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    φ.app μ (det_ne_zero_of_lin_indep_lem q U) = det_ne_zero_of_lin_indep_lem q (φ.app Unit ∘ U) := by
  unfold det_ne_zero_of_lin_indep_lem
  rw [map_finset_sup]
  exact Finset.sup_congr rfl fun i _ => φ.core_arithmetic_eq_lem_4674 _ _

theorem matrix_linear_eq_lem_11956 (φ : M.Hom N) (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) :
    φ.app μ (polynomial_rings_eq_lem_4394 p K) = polynomial_rings_eq_lem_4394 p (φ.app Unit ∘ K) := by
  unfold polynomial_rings_eq_lem_4394
  rw [map_finset_inf]
  exact Finset.inf_congr rfl fun i _ => φ.matrix_fld_26 _ _

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1436
