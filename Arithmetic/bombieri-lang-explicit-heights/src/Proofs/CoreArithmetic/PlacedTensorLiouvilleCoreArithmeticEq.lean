module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleProdEq2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleRingCoeffLe176
public import Proofs.WittSubspace.PlacedTensorLiouvilleSumMem2178
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleMatrixLinearIff
import Proofs.MatrixLinear.PlacedTensorLiouvilleSubmoduleMatrixSumPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixEq2208

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticNs1568
open MatrixLinearNs110 CoreArithmeticNs170.Sub Matrix
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {ι ι' κ J : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype J]
  [DecidableEq J]

omit [Fintype ι] [Fintype κ] [Fintype J] in
theorem core_arithmetic_eq_of_matrix_lem_298 (t : J → Matrix κ ι ℤ) :
    matrixMatrixDef_262 ℚ (blockDiagonal t) = blockDiagonal fun j => matrixMatrixDef_262 ℚ (t j) := blockDiagonal_map t _ Int.cast_zero

theorem sum_eq_of_matrix_lem_302 {S : J → A.M.Sub ι} (hS : ∀ j, A.ConvexMeasureNs104 (S j)) (t : J → Matrix κ ι ℤ) :
    d.convex_measure_eq_lem_7024 (CoreArithmeticNs170.Sub.coreArithmeticDef_34 S) (blockDiagonal t) = ∑ j, d.convex_measure_eq_lem_7024 (S j) (t j) := by
  have h_step_hyp_6472 : IsAbsExistsPred156 (blockDiagonal t) (CoreArithmeticNs170.Sub.coreArithmeticDef_34 S) = CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j => IsAbsExistsPred156 (t j) (S j) := by
    rw [IsAbsExistsPred156, core_arithmetic_eq_of_matrix_lem_298, matrix_eq_lem_172]
  have det_exists_lem_30 : card_eq_lem_12 (blockDiagonal t) (CoreArithmeticNs170.Sub.coreArithmeticDef_34 S) = CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j => card_eq_lem_12 (t j) (S j) := by
    rw [card_eq_lem_12, core_arithmetic_eq_of_matrix_lem_298, ← matrix_linear_eq_zero_lem_1442, matrix_eq_lem_2900, ← submodule_eq_lem_58]
  have matrixMatrixPrimeDef_2 : ∀ ℓ, A.matrixMatrixPrimeDef_2 ℓ (blockDiagonal t) (CoreArithmeticNs170.Sub.coreArithmeticDef_34 S) = ∑ j, A.matrixMatrixPrimeDef_2 ℓ (t j) (S j) := fun ℓ => by
    rw [MatrixLinearNs110.matrixMatrixPrimeDef_2, show CoreArithmeticNs170.Sub.map _ _ = _ from h_step_hyp_6472, witt_subspace_eq_lem_1292, witt_subspace_eq_lem_1292, matrix_eq_lem_172, CoreArithmeticNs3730.sum_eq_lem_2270]
    exact ENNReal.toReal_sum fun j _ => log_ne_zero_of_matrix_lem ℓ (d.summable _ _ (hS j))
  have tau : A.tau_2 (blockDiagonal t) (CoreArithmeticNs170.Sub.coreArithmeticDef_34 S) = ∑ j, A.tau_2 (t j) (S j) := by
    simp only [MatrixLinearNs110.tau_2, matrixMatrixPrimeDef_2, Finset.mul_sum]
    exact Summable.tsum_finsetSum fun j _ => log_prime_eq_of_matrix_lem (d.summable _ _ (hS j))
  rw [ConvexMeasureNs62.convex_measure_eq_lem_7024, h_step_hyp_6472, det_exists_lem_30, tau, d.sum_eq_lem_538 hS, d.sum_eq_lem_538 fun j => convex_measure_eq_of_matrix_lem_150 _ (hS j),
    d.sum_eq_lem_538 fun j => matrix_eq_lem_2464 _ (hS j)]
  simp only [ConvexMeasureNs62.convex_measure_eq_lem_7024, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem sum_eq_of_matrix_lem_102 {S : J → A.M.Sub ι} (hS : ∀ j, A.ConvexMeasureNs104 (S j)) (t : J → Matrix κ ι ℚ) :
    d.matrixDef_868 (CoreArithmeticNs170.Sub.coreArithmeticDef_34 S) (blockDiagonal t) = ∑ j, d.matrixDef_868 (S j) (t j) := by
  let N : ℤ := matrixProdMatrixDef_6 (blockDiagonal t)
  have hN₀ : N ≠ 0 := Int.natCast_ne_zero.2 (matrix_lt_lem_60 _).ne'
  let t' : J → Matrix κ ι ℤ := fun j => of fun k i => matrixMatrixDef_140 (blockDiagonal t) (k, j) (i, j)
  have cast : ∀ j, matrixMatrixDef_262 ℚ (t' j) = (N : ℚ) • t j := fun j => by
    ext k i
    simpa [N, t'] using congrFun (congrFun (matrix_linear_eq_of_matrix_lem_1218 (blockDiagonal t)) (k, j)) (i, j)
  rw [d.matrix_linear_eq_of_matrix_lem_1124 (convex_measure_prop_lem_1702 hS) hN₀ (t' := blockDiagonal t')
    (by rw [core_arithmetic_eq_of_matrix_lem_298, ← blockDiagonal_smul]; exact congrArg _ (funext cast)), sum_eq_of_matrix_lem_302 d hS,
    matrix_eq_lem_172, ConvexMeasureNs826.card_sum_eq_lem_26, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => (d.matrix_linear_eq_of_matrix_lem_1124 (hS j) hN₀ (cast j)).symm

variable {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ}

theorem log_card_le_lem_16 (h₀ : A.ConvexMeasureNs104 S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {U : A.M.Sub Unit} (hU : A.ConvexMeasureNs104 U)
    {c q : ℚ} (hc : 0 < c) (hq : 0 < q) (hn : IsAbsMatrixLePred t (q / c : ℚ)) :
    d.matrixDef_868 (matrix_linear_prop_lem_1388 S₀ U) (fromCols (c • t) (q • 1)) ≤ (1 - ConvexMeasureNs826.matrixLinearDef_900 U) * Real.log c + ConvexMeasureNs826.matrixLinearDef_900 U * Real.log q +
      d.matrixDef_868 S₀ t - d.matrixDef_590 S₀ t U + 3 * coreArithmeticDef_2634 (2 * Fintype.card ι + 1) := by
  have e : fromCols (c • t) (q • (1 : Matrix Unit Unit ℚ)) = c • fromCols t ((q / c) • 1) := by
    ext k (i | i) <;> simp [mul_div_cancel₀ _ hc.ne']
  have top : (matrix_linear_prop_lem_1388 S₀ U).map (fromCols t ((q / c) • (1 : Matrix Unit Unit ℚ))) = ⊤ := by
    rw [matrix_eq_lem_624, ht, top_sup_eq]
  have h := (abs_le.1 (d.log_card_abs_le_lem_12 h₀ ht hU (div_pos hq hc) hn)).2
  have hc' : (0 : ℝ) < c := Rat.cast_pos.2 hc
  rw [Rat.cast_div, Real.log_div (Rat.cast_pos.2 hq).ne' hc'.ne'] at h
  rw [e, d.matrix_linear_eq_of_matrix_lem_562 (convex_measure_eq_lem_7706 h₀ hU) _ hc.ne', top, show ConvexMeasureNs826.matrixLinearDef_900 (⊤ : A.M.Sub Unit) = 1 from A.mass,
    abs_of_pos hc']
  linarith

theorem core_arithmetic_prop_of_matrix_lem_40 {Γ : A.M.Sub ι'} (hΓ : A.ConvexMeasureNs104 Γ) (h₀ : A.ConvexMeasureNs104 S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤)
    {U : J → A.M.Sub Unit} (hU : ∀ j, A.ConvexMeasureNs104 (U j)) {r : Matrix J ι' ℚ} {g : J → Matrix ι ι' ℚ} {c : J → ℚ} {q : ℚ}
    (hc : ∀ j, c j ≠ 0) (hg : ∀ j, IsAbsMatrixLePred (g j) 1) (mvpoly_poly_coeff_eq_lem_106 : ∀ j, (Γ.map (g j) : A.M.Sub ι) ≤ S₀)
    (hr : ∀ j i, r j i = c j * (t * g j) () i)
    (top : ((matrix_linear_prop_lem_1388 Γ (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U)).map (fromCols r (q • 1)) : A.M.Sub J) = ⊤) :
    d.matrixDef_868 (matrix_linear_prop_lem_1388 Γ (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U)) (fromCols r (q • 1)) ≤ ∑ j, d.matrixDef_868 (matrix_linear_prop_lem_1388 S₀ (U j)) (fromCols (c j • t) (q • 1)) +
      3 * coreArithmeticDef_2634 ((Fintype.card ι + 1) * Fintype.card J + (Fintype.card ι' + Fintype.card J)) := by
  have hS := convex_measure_eq_lem_7706 hΓ (matrix_linear_prop_lem_1896 hU)
  let B : J → Matrix (ι ⊕ Unit) (ι' ⊕ J) ℚ := fun j => fromBlocks (g j) 0 0 (matrixDef_76 ℚ fun _ => j)
  let G : Matrix ((ι ⊕ Unit) × J) (ι' ⊕ J) ℚ := of fun p => B p.2 p.1
  let T : J → Matrix Unit (ι ⊕ Unit) ℚ := fun j => fromCols (c j • t) (q • 1)
  have polynomial_rings_eq_lem_4394 : blockDiagonal T * G = matrixDef_76 ℚ (Prod.snd : Unit × J → J) * fromCols r (q • 1) := by
    ext ⟨k, j⟩ i
    have : (blockDiagonal T * G) (k, j) i = (T j * B j) k i := by
      simp [mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, G]
    rw [this, core_arithmetic_eq_of_matrix_lem_92, fromCols_mul_fromBlocks]
    cases i <;> simp [hr, matrixDef_76, one_apply, eq_comm]
  have norm : IsAbsMatrixLePred G 1 := fun p => CoreArithmeticNs2276.combinatorics_graph_prop_of_matrix_lem_32 (hg p.2) CoreArithmeticNs2276.matrix_eq_lem_1934 CoreArithmeticNs2276.matrix_eq_lem_1934
    (fun k i => by rw [matrixDef_76]; split_ifs <;> simp) p.1
  have le : (matrix_linear_prop_lem_1388 Γ (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U)).map G ≤ CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j => matrix_linear_prop_lem_1388 S₀ (U j) := by
    rintro _ ⟨x, hx, rfl⟩
    refine matrix_linear_iff_lem_6.2 fun j => ?_
    change arithmeticAction A.M.W (B j) x ∈ _
    rw [matrix_eq_lem_1444, matrix_eq_zero_lem_84, matrix_eq_zero_lem_84, add_zero, zero_add, core_arithmetic_iff_lem_188]
    exact ⟨mvpoly_poly_coeff_eq_lem_106 j ⟨_, hx.1, rfl⟩, CoreArithmeticNs2276.matrix_linear_iff_lem_502.1 hx.2 j⟩
  have top' : (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j => matrix_linear_prop_lem_1388 S₀ (U j)).map (blockDiagonal T) = ⊤ := by
    rw [matrix_eq_lem_172, ← matrix_linear_eq_lem_288]
    congr 1
    funext j
    rw [matrix_eq_lem_624, matrix_linear_eq_of_matrix_lem_842 (hc j).isUnit, ht, top_sup_eq]
  have snd : Function.Injective (Prod.snd : Unit × J → J) := Prod.snd_injective
  have mon := d.prod_eq_lem_2 (convex_measure_prop_lem_1702 fun j => convex_measure_eq_lem_7706 h₀ (hU j)) hS (t := blockDiagonal T) (t' := blockDiagonal T * G)
    one_pos norm le (by rw [sub_self, matrix_abs_lt_lem]; exact le_top)
    (by rw [top', polynomial_rings_eq_lem_4394, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46, top, CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_8 (core_arithmetic_eq_of_inj_lem_82 snd)])
  have perm := d.matrix_linear_eq_of_matrix_lem_244 (Equiv.refl _) (Equiv.uniqueProd J Unit).symm hS (fromCols r (q • 1))
  rw [MatrixLinearNs2678.matrix_linear_eq_lem_1576] at perm
  rw [sum_eq_of_matrix_lem_102 d fun j => convex_measure_eq_lem_7706 h₀ (hU j), polynomial_rings_eq_lem_4394, core_arithmetic_eq_of_matrix_lem_92, Real.log_one, mul_zero, add_zero, Fintype.card_prod,
    Fintype.card_sum, Fintype.card_sum, Fintype.card_unit] at mon
  exact perm.ge.trans mon

omit [DecidableEq J] in
theorem core_arithmetic_lt_of_matrix_lem (t : Matrix Unit ι ℚ) {c : J → ℚ} (hc : ∀ j, 0 < c j) :
    ∃ q : ℚ, 0 < q ∧ ∀ j, IsAbsMatrixLePred t (q / c j : ℚ) := by
  obtain ⟨q, hq⟩ := Finite.exists_le fun p : J × ι => |t () p.2| * c p.1
  refine ⟨max q 1, lt_max_of_lt_right one_pos, fun j k i => ?_⟩
  rw [← Rat.cast_abs, Rat.cast_le, le_div_iff₀ (hc j)]
  exact le_max_of_le_left (hq (j, i))

end CoreArithmeticNs1568
end PlacedTensorLiouville
