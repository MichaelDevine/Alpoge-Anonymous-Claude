module
public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634
public import Proofs.WittSubspace.PlacedTensorLiouvilleCastMatrixLt2Part2
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleMatrixLogCardPart2
import Proofs.CoreArithmetic.ConvexMeasureNs2026CoreArithmeticEqPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176

theorem combinatorics_graph_le_lem_294 (m : ℕ) : 0 ≤ coreArithmeticDef_2634 m := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simp [coreArithmeticDef_2634]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast h
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
theorem mono_abs_le_lem_30 : Monotone coreArithmeticDef_2634 := by
  intro a b hab
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa [coreArithmeticDef_2634] using combinatorics_graph_le_lem_294 b
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h2 : (a : ℝ) ≤ b := by exact_mod_cast hab
  exact mul_le_mul h2 (Real.log_le_log (by linarith) (by linarith)) (Real.log_nonneg (by linarith))
    (by linarith)
theorem matrix_lt_lem_60 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : 0 < matrixProdMatrixDef_6 t := CombinatoricsGraphNs838.matrix_lt_lem_60 t
theorem matrix_linear_eq_of_matrix_lem_1218 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    matrixMatrixDef_262 ℚ (matrixMatrixDef_140 t) = (matrixProdMatrixDef_6 t : ℚ) • t := CombinatoricsGraphNs838.matrix_linear_eq_of_matrix_lem_1218 t

namespace ConvexMeasureNs62
open MatrixLinearNs110 CombinatoricsGraphNs838
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
  {S S' : A.M.Sub ι}

theorem matrix_linear_eq_zero_lem_1686 : d.deg (⊥ : A.M.Sub ι) = 0 := CombinatoricsGraphNs838.matrix_linear_eq_zero_lem_1686 d
theorem matrix_log_prime_eq_zero_lem : d.deg (⊤ : A.M.Sub ι) = 0 := CombinatoricsGraphNs838.matrix_log_prime_eq_zero_lem d
theorem sum_eq_lem_778 {U : ι → A.M.Sub Unit} (h : ∀ j, A.ConvexMeasureNs104 (U j)) : d.deg (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) = ∑ j, d.deg (U j) :=
  CombinatoricsGraphNs838.sum_eq_lem_778 d h
theorem sum_eq_lem_538 {J : Type} [Fintype J] {S : J → A.M.Sub ι} (h : ∀ j, A.ConvexMeasureNs104 (S j)) :
    d.deg (CoreArithmeticNs170.Sub.coreArithmeticDef_34 S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j) := CombinatoricsGraphNs838.sum_eq_lem_538 d J S h

private theorem matrix_ne_zero_lem_24 {κ ι : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : (matrixProdMatrixDef_6 t : ℚ) ≠ 0 := by
  exact_mod_cast (CombinatoricsGraphNs838.matrix_lt_lem_60 t).ne'
private theorem matrix_ne_zero_lem_54 {κ ι : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : (matrixProdMatrixDef_6 t : ℤ) ≠ 0 := by
  exact_mod_cast (CombinatoricsGraphNs838.matrix_lt_lem_60 t).ne'

private theorem matrix_linear_eq_of_matrix_lem_300 {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℚ)
    (t : Matrix κ ι ℚ) : matrixMatrixDef_262 ℚ (matrixMatrixDef_140 s * matrixMatrixDef_140 t) = ((matrixProdMatrixDef_6 s * matrixProdMatrixDef_6 t : ℤ) : ℚ) • (s * t) := by
  rw [CombinatoricsGraphNs838.core_arithmetic_eq_of_matrix_lem, CombinatoricsGraphNs838.matrix_linear_eq_of_matrix_lem_1218, CombinatoricsGraphNs838.matrix_linear_eq_of_matrix_lem_1218, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  push_cast
  ring_nf

theorem matrix_linear_eq_of_matrix_lem_1124 (hS : A.ConvexMeasureNs104 S) {t : Matrix κ ι ℚ} {t' : Matrix κ ι ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : matrixMatrixDef_262 ℚ t' = (q : ℚ) • t) :
    d.matrixDef_868 S t = d.convex_measure_eq_lem_7024 S t' - ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (S.map t) * Real.log |(q : ℝ)| := by
  have key : q • matrixMatrixDef_140 t = (matrixProdMatrixDef_6 t : ℤ) • t' := CombinatoricsGraphNs838.matrix_inj_lt_lem <| by
    rw [CombinatoricsGraphNs838.matrix_eq_lem_968, CombinatoricsGraphNs838.matrix_eq_lem_968, CombinatoricsGraphNs838.matrix_linear_eq_of_matrix_lem_1218, h, smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  have v := congrArg (d.convex_measure_eq_lem_7024 S) key
  rw [CombinatoricsGraphNs838.witt_subspace_eq_lem_2598 d hS hq, CombinatoricsGraphNs838.witt_subspace_eq_lem_2598 d hS (matrix_ne_zero_lem_54 t), CombinatoricsGraphNs838.tensor_liouville_eq_lem_710 (matrix_ne_zero_lem_24 t) (CombinatoricsGraphNs838.matrix_linear_eq_of_matrix_lem_1218 t),
    CombinatoricsGraphNs838.tensor_liouville_eq_lem_710 (by exact_mod_cast hq) h] at v
  rw [show Real.log |((matrixProdMatrixDef_6 t : ℤ) : ℝ)| = Real.log (matrixProdMatrixDef_6 t) by simp] at v
  unfold matrixDef_868
  linarith
theorem matrix_linear_eq_of_matrix_lem_1194 (hS : A.ConvexMeasureNs104 S) (t : Matrix κ ι ℤ) : d.matrixDef_868 S (matrixMatrixDef_262 ℚ t) = d.convex_measure_eq_lem_7024 S t := by
  rw [d.matrix_linear_eq_of_matrix_lem_1124 hS one_ne_zero (t' := t) (by simp)]
  simp
theorem matrix_linear_eq_of_matrix_lem_562 (hS : A.ConvexMeasureNs104 S) (t : Matrix κ ι ℚ) {q : ℚ} (hq : q ≠ 0) :
    d.matrixDef_868 S (q • t) = d.matrixDef_868 S t + ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (S.map t) * Real.log |(q : ℝ)| := by
  obtain ⟨r, u, hr, hu⟩ := CombinatoricsGraphNs838.core_arithmetic_ne_zero_lem_692 t
  have hn : q.num ≠ 0 := Rat.num_ne_zero.2 hq
  have h1 : matrixMatrixDef_262 ℚ (q.num • u) = ((r * q.den : ℤ) : ℚ) • (q • t) := by
    rw [CombinatoricsGraphNs838.matrix_eq_lem_968, hu, smul_smul, smul_smul]
    congr 1
    rw [← Rat.mul_den_eq_num]
    push_cast
    ring
  rw [d.matrix_linear_eq_of_matrix_lem_1124 hS (mul_ne_zero hr (by exact_mod_cast q.den_nz)) h1, d.matrix_linear_eq_of_matrix_lem_1124 hS hr hu, CombinatoricsGraphNs838.witt_subspace_eq_lem_2598 d hS hn,
    CombinatoricsGraphNs838.tensor_liouville_eq_lem_710 (by exact_mod_cast hr) hu, CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_842 (Ne.isUnit hq)]
  have hq' : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
    rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
  have hd' : ((q.den : ℝ)) ≠ 0 := by exact_mod_cast q.den_nz
  rw [hq', abs_div, Real.log_div (abs_ne_zero.2 (by exact_mod_cast hn)) (abs_ne_zero.2 hd')]
  push_cast
  rw [abs_mul, Real.log_mul (abs_ne_zero.2 (by exact_mod_cast hr)) (abs_ne_zero.2 hd')]
  ring
theorem matrix_eq_zero_lem_36 [DecidableEq ι] (hS : A.ConvexMeasureNs104 S) : d.matrixDef_868 S (1 : Matrix ι ι ℚ) = 0 := by
  rw [← CombinatoricsGraphNs838.matrix_lt_lem_2, d.matrix_linear_eq_of_matrix_lem_1194 hS, CombinatoricsGraphNs838.convex_measure_eq_of_matrix_lem_136 d (s := 1) (Matrix.one_mul _)]
  simp only [MatrixLinearNs110.IsAbsExistsPred156, CombinatoricsGraphNs838.matrix_lt_lem_2, CoreArithmeticNs170.Sub.matrix_eq_lem, sub_self]
theorem matrix_linear_eq_zero_of_matrix_lem_46 (hS : A.ConvexMeasureNs104 S) {t : Matrix κ ι ℚ} (h : (S.map t : A.M.Sub κ) = ⊥) : d.matrixDef_868 S t = 0 := by
  unfold matrixDef_868
  rw [h, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, CombinatoricsGraphNs838.witt_subspace_eq_zero_of_matrix_lem d (by rw [CombinatoricsGraphNs838.tensor_liouville_eq_lem_710 (matrix_ne_zero_lem_24 t) (CombinatoricsGraphNs838.matrix_linear_eq_of_matrix_lem_1218 t)]; exact h)]; simp
theorem matrix_linear_eq_of_matrix_lem_1066 (hS : A.ConvexMeasureNs104 S) {t t' : Matrix κ ι ℚ} (h : S ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (t - t') ⊥) :
    d.matrixDef_868 S t = d.matrixDef_868 S t' := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := CombinatoricsGraphNs838.matrix_exists_lem_54 t t'
  rw [d.matrix_linear_eq_of_matrix_lem_1124 hS hq hu, d.matrix_linear_eq_of_matrix_lem_1124 hS hq hu', CombinatoricsGraphNs838.matrix_linear_eq_of_zmod_lem h, CombinatoricsGraphNs838.convex_measure_eq_of_matrix_lem_130 d (t := u) (t' := u')]
  rwa [hu, hu', ← smul_sub, CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1384 (Ne.isUnit (by exact_mod_cast hq))]
theorem matrix_eq_lem_2146 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {S' : A.M.Sub ι'} (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S')
    (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) :
    d.matrixDef_868 (matrix_linear_prop_lem_1388 S S') (Matrix.fromBlocks t 0 0 t') = d.matrixDef_868 S t + d.matrixDef_868 S' t' := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := CombinatoricsGraphNs838.matrix_exists_lem_54 t t'
  have hb : matrixMatrixDef_262 ℚ (Matrix.fromBlocks u 0 0 u') = (q : ℚ) • Matrix.fromBlocks t 0 0 t' := by
    rw [CombinatoricsGraphNs838.matrix_linear_eq_of_matrix_lem_1402, hu, hu', Matrix.fromBlocks_smul, _root_.smul_zero, _root_.smul_zero]
  rw [d.matrix_linear_eq_of_matrix_lem_1124 (MatrixLinearNs110.convex_measure_eq_lem_7706 hS hS') hq hb, d.matrix_linear_eq_of_matrix_lem_1124 hS hq hu, d.matrix_linear_eq_of_matrix_lem_1124 hS' hq hu',
    CombinatoricsGraphNs838.witt_subspace_eq_of_matrix_lem_2 d hS hS', MatrixLinearNs110.matrix_linear_prop_lem_1388, CoreArithmeticNs170.Sub.matrix_eq_lem_878, ConvexMeasureNs826.convex_measure_eq_lem_204]
  ring
theorem matrix_linear_eq_of_matrix_lem_244 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') (hS : A.ConvexMeasureNs104 S)
    (t : Matrix κ ι ℚ) : d.matrixDef_868 (combinatoricsGraphDef_24 e S) (t.submatrix f.symm e.symm) = d.matrixDef_868 S t := by
  obtain ⟨q, u, hq, hu⟩ := CombinatoricsGraphNs838.core_arithmetic_ne_zero_lem_692 t
  have hp : matrixMatrixDef_262 ℚ (u.submatrix f.symm e.symm) = (q : ℚ) • t.submatrix f.symm e.symm := by
    ext i j
    simpa using congrFun (congrFun hu (f.symm i)) (e.symm j)
  rw [d.matrix_linear_eq_of_matrix_lem_1124 (MatrixLinearNs110.matrix_eq_lem_2464 _ hS) hq hp, d.matrix_linear_eq_of_matrix_lem_1124 hS hq hu, CombinatoricsGraphNs838.witt_subspace_eq_of_matrix_lem_120 d e f hS, CombinatoricsGraphNs838.matrix_linear_eq_of_matrix_lem_608,
    CombinatoricsGraphNs838.convex_measure_le_lem_2204]
theorem matrix_linear_eq_of_matrix_lem_866 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (hS : A.ConvexMeasureNs104 S) (t : Matrix κ ι ℚ) :
    d.matrixDef_868 ((A.act.hom g).app ι S) t = d.matrixDef_868 S t := by
  have h2 := CombinatoricsGraphNs838.witt_subspace_eq_of_matrix_lem_92 d g hS ((2 : ℤ) • matrixMatrixDef_140 t)
  rw [CombinatoricsGraphNs838.witt_subspace_eq_lem_2598 d (MatrixLinearNs110.convex_measure_mem_lem_258 g hS) two_ne_zero, CombinatoricsGraphNs838.witt_subspace_eq_lem_2598 d hS two_ne_zero, CombinatoricsGraphNs838.witt_subspace_eq_of_matrix_lem_92 d g hS,
    CombinatoricsGraphNs838.tensor_liouville_eq_lem_710 (matrix_ne_zero_lem_24 t) (CombinatoricsGraphNs838.matrix_linear_eq_of_matrix_lem_1218 t), CombinatoricsGraphNs838.tensor_liouville_eq_lem_710 (matrix_ne_zero_lem_24 t) (CombinatoricsGraphNs838.matrix_linear_eq_of_matrix_lem_1218 t)] at h2
  have e := mul_right_cancel₀ (by norm_num : Real.log |((2 : ℤ) : ℝ)| ≠ 0) (add_left_cancel h2)
  unfold matrixDef_868
  rw [CombinatoricsGraphNs838.witt_subspace_eq_of_matrix_lem_92 d g hS, e]
theorem det_log_eq_of_matrix_lem_4 [DecidableEq κ] (hS : A.ConvexMeasureNs104 S) {t : Matrix κ ι ℚ} (ht : (S.map t : A.M.Sub κ) = ⊤)
    {p : Matrix κ κ ℚ} (hp : p.det ≠ 0) : d.matrixDef_868 S (p * t) = d.matrixDef_868 S t + Real.log |(p.det : ℝ)| := by
  have hc := matrix_linear_eq_of_matrix_lem_300 p t
  have diff_det_eq_of_matrix_lem_6 : ((matrixMatrixDef_140 p).det : ℚ) = (matrixProdMatrixDef_6 p : ℚ) ^ Fintype.card κ * p.det := by
    rw [Int.cast_det, ← Matrix.det_smul]
    exact congrArg Matrix.det (CombinatoricsGraphNs838.matrix_linear_eq_of_matrix_lem_1218 p)
  have hP : (matrixMatrixDef_140 p).det ≠ 0 := fun h0 => by
    rw [h0, Int.cast_zero] at diff_det_eq_of_matrix_lem_6
    exact (mul_ne_zero (pow_ne_zero _ (matrix_ne_zero_lem_24 p)) hp) diff_det_eq_of_matrix_lem_6.symm
  have htop : (S.map (p * t) : A.M.Sub κ) = ⊤ := by
    rw [← CoreArithmeticNs170.Sub.matrix_eq_lem_46, ht]
    exact CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_8 (Matrix.mul_nonsing_inv p (Ne.isUnit hp))
  rw [d.matrix_linear_eq_of_matrix_lem_1124 hS (mul_ne_zero (matrix_ne_zero_lem_54 p) (matrix_ne_zero_lem_54 t)) hc,
    CombinatoricsGraphNs838.det_log_eq_of_matrix_lem_2 d hS (by rw [CombinatoricsGraphNs838.tensor_liouville_eq_lem_710 (matrix_ne_zero_lem_24 t) (CombinatoricsGraphNs838.matrix_linear_eq_of_matrix_lem_1218 t)]; exact ht) hP,
    d.matrix_linear_eq_of_matrix_lem_1124 hS (matrix_ne_zero_lem_54 t) (CombinatoricsGraphNs838.matrix_linear_eq_of_matrix_lem_1218 t), htop, ht, ConvexMeasureNs826.card_eq_lem_38, A.mass, ← Rat.cast_intCast, diff_det_eq_of_matrix_lem_6]
  have h_exp_le_hyp_114 : (matrixProdMatrixDef_6 p : ℝ) ≠ 0 := by exact_mod_cast matrix_ne_zero_lem_24 p
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Int.cast_mul, Int.cast_natCast]
  rw [abs_mul, abs_mul, abs_pow]
  simp only [Nat.abs_cast]
  rw [Real.log_mul h_exp_le_hyp_114 (by exact_mod_cast matrix_ne_zero_lem_24 t),
    Real.log_mul (pow_ne_zero _ h_exp_le_hyp_114) (abs_ne_zero.2 (by exact_mod_cast hp)), Real.log_pow]
  ring
theorem matrix_linear_eq_of_matrix_lem_1330 (hS : A.ConvexMeasureNs104 S) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) :
    d.matrixDef_868 S (s * t) + d.matrixDef_868 (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (s * t) ⊥) t = d.matrixDef_868 S t + d.matrixDef_868 (S.map t : A.M.Sub κ) s := by
  have hc := matrix_linear_eq_of_matrix_lem_300 s t
  have h_le_hyp_2940 := mul_ne_zero (matrix_ne_zero_lem_54 s) (matrix_ne_zero_lem_54 t)
  have v := CombinatoricsGraphNs838.witt_subspace_eq_of_matrix_lem_110 d hS (matrixMatrixDef_140 s) (matrixMatrixDef_140 t)
  rw [CombinatoricsGraphNs838.mvpoly_poly_le_lem (by exact_mod_cast h_le_hyp_2940) hc S, CombinatoricsGraphNs838.tensor_liouville_eq_lem_710 (matrix_ne_zero_lem_24 t) (CombinatoricsGraphNs838.matrix_linear_eq_of_matrix_lem_1218 t)] at v
  rw [d.matrix_linear_eq_of_matrix_lem_1124 hS h_le_hyp_2940 hc, d.matrix_linear_eq_of_matrix_lem_1124 (MatrixLinearNs110.convex_measure_eq_lem_690 hS (MatrixLinearNs110.matrix_eq_lem_860 _ MatrixLinearNs110.convex_measure_eq_lem_6724)) (matrix_ne_zero_lem_54 t)
    (CombinatoricsGraphNs838.matrix_linear_eq_of_matrix_lem_1218 t), d.matrix_linear_eq_of_matrix_lem_1124 hS (matrix_ne_zero_lem_54 t) (CombinatoricsGraphNs838.matrix_linear_eq_of_matrix_lem_1218 t),
    d.matrix_linear_eq_of_matrix_lem_1124 (MatrixLinearNs110.matrix_eq_lem_2464 _ hS) (matrix_ne_zero_lem_54 s) (CombinatoricsGraphNs838.matrix_linear_eq_of_matrix_lem_1218 s)]
  have hl := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 s (S.map t : A.M.Sub κ)
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← CoreArithmeticNs170.Sub.submodule_matrix_eq_lem_14, CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem] at hl
  rw [← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
  rw [← CoreArithmeticNs170.Sub.matrix_eq_lem_46] at hl
  push_cast
  rw [abs_mul, Nat.abs_cast, Nat.abs_cast,
    Real.log_mul (by exact_mod_cast matrix_ne_zero_lem_24 s) (by exact_mod_cast matrix_ne_zero_lem_24 t)]
  linear_combination v + Real.log (matrixProdMatrixDef_6 t) * hl
theorem matrix_eq_lem_1176 [DecidableEq μ] {S' : A.M.Sub μ} (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') (t : Matrix κ ι ℚ)
    (t' : Matrix κ μ ℚ) (h : (S'.map t' : A.M.Sub κ) ≤ S.map t) :
    d.matrixDef_868 (matrix_linear_prop_lem_1388 S S') (Matrix.fromCols t t') = d.matrixDef_868 S t -
      d.matrixDef_868 (matrix_linear_prop_lem_1388 S S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (Matrix.fromCols t t') ⊥)
        (Matrix.fromCols (0 : Matrix μ ι ℚ) (1 : Matrix μ μ ℚ)) := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := CombinatoricsGraphNs838.matrix_exists_lem_54 t t'
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have hc : matrixMatrixDef_262 ℚ (Matrix.fromCols u u') = (q : ℚ) • Matrix.fromCols t t' := by
    rw [CombinatoricsGraphNs838.matrix_linear_eq_of_matrix_lem_660, hu, hu']
    ext i j
    cases j <;> simp
  have h_det_mem_hyp_6 := MatrixLinearNs110.convex_measure_eq_lem_7706 hS hS'
  have v := CombinatoricsGraphNs838.matrix_eq_lem_2106 d hS hS' (t := u) (t' := u')
    (by rw [CombinatoricsGraphNs838.tensor_liouville_eq_lem_710 hq' hu, CombinatoricsGraphNs838.tensor_liouville_eq_lem_710 hq' hu']; exact h)
  rw [CombinatoricsGraphNs838.mvpoly_poly_le_lem hq' hc] at v
  rw [show Matrix.fromCols (0 : Matrix μ ι ℚ) (1 : Matrix μ μ ℚ) = matrixMatrixDef_262 ℚ (Matrix.fromCols 0 1) by
      rw [CombinatoricsGraphNs838.matrix_linear_eq_of_matrix_lem_660, CombinatoricsGraphNs838.matrix_eq_zero_lem_2, CombinatoricsGraphNs838.matrix_lt_lem_2],
    d.matrix_linear_eq_of_matrix_lem_1194 (MatrixLinearNs110.convex_measure_eq_lem_690 h_det_mem_hyp_6 (MatrixLinearNs110.matrix_eq_lem_860 _ MatrixLinearNs110.convex_measure_eq_lem_6724)), d.matrix_linear_eq_of_matrix_lem_1124 h_det_mem_hyp_6 hq hc,
    d.matrix_linear_eq_of_matrix_lem_1124 hS hq hu, v, MatrixLinearNs110.matrix_linear_prop_lem_1388, CoreArithmeticNs170.Sub.matrix_eq_lem_624, sup_eq_left.2 h]
  ring

theorem matrix_linear_le_of_matrix_lem_64 (hS : A.ConvexMeasureNs104 S) {t : Matrix κ ι ℚ} {N : ℝ} (hN : 0 < N) (ht : IsAbsMatrixLePred t N) :
    d.matrixDef_868 S t ≤ ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (S.map t) * Real.log N + 2 * coreArithmeticDef_2634 (Fintype.card ι + Fintype.card κ) := by
  by_cases h0 : (S.map t : A.M.Sub κ) = ⊥
  · rw [d.matrix_linear_eq_zero_of_matrix_lem_46 hS h0, h0, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, zero_mul, zero_add]
    exact mul_nonneg zero_le_two (combinatorics_graph_le_lem_294 _)
  have hD : (0 : ℝ) < matrixProdMatrixDef_6 t := by exact_mod_cast CombinatoricsGraphNs838.matrix_lt_lem_60 t
  have h_step_hyp_1538 : ∀ k i, ((matrixMatrixDef_140 t k i).natAbs : ℝ) ≤ matrixProdMatrixDef_6 t * N := fun k i => by
    have e : ((matrixMatrixDef_140 t k i : ℚ) : ℝ) = (matrixProdMatrixDef_6 t : ℝ) * (t k i : ℝ) := by
      have := congrFun (congrFun (CombinatoricsGraphNs838.matrix_linear_eq_of_matrix_lem_1218 t) k) i
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this
      rw [this]
      push_cast
      ring
    rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.cast_intCast, e, abs_mul, abs_of_pos hD]
    exact mul_le_mul_of_nonneg_left (ht k i) hD.le
  have hq : ⌊(matrixProdMatrixDef_6 t : ℝ) * N⌋₊ ≠ 0 := fun polynomial_rings_eq_lem_1442 => h0 <| by
    have hz : matrixMatrixDef_140 t = 0 := by ext k i; simpa [polynomial_rings_eq_lem_1442] using Nat.le_floor (h_step_hyp_1538 k i)
    have := CombinatoricsGraphNs838.matrix_linear_eq_of_matrix_lem_1218 t
    rw [hz, CombinatoricsGraphNs838.matrix_eq_zero_lem_2] at this
    rw [(smul_eq_zero.1 this.symm).resolve_left (matrix_ne_zero_lem_24 t)]
    exact CoreArithmeticNs170.Sub.matrix_abs_lt_lem_54 S
  have hle := CombinatoricsGraphNs838.log_card_le_of_matrix_lem_8 d hS hq (t := matrixMatrixDef_140 t) fun k i => Nat.le_floor (h_step_hyp_1538 k i)
  rw [CombinatoricsGraphNs838.tensor_liouville_eq_lem_710 (matrix_ne_zero_lem_24 t) (CombinatoricsGraphNs838.matrix_linear_eq_of_matrix_lem_1218 t)] at hle
  have diff_on_diff_exists_lem_8 : Real.log ⌊(matrixProdMatrixDef_6 t : ℝ) * N⌋₊ ≤ Real.log (matrixProdMatrixDef_6 t) + Real.log N := by
    rw [← Real.log_mul hD.ne' hN.ne']
    exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hq) (Nat.floor_le (by positivity))
  unfold matrixDef_868
  nlinarith [mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (ConvexMeasureNs826.matrix_le_lem_220 (M := A.M) (S.map t : A.M.Sub κ))]
theorem matrix_card_le_lem_2 (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') :
    d.deg S + d.deg S' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.matrixPrimeDef_8 ℓ S S' - 4 * Fintype.card ι ≤
      d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
  classical
  have e : A.tau_2 (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (matrix_linear_prop_lem_1388 S S') =
      ∑' ℓ : Nat.Primes, Real.log ℓ * A.matrixPrimeDef_8 ℓ S S' := by simp only [MatrixLinearNs110.tau_2, MatrixLinearNs110.matrix_eq_lem_808]
  linarith [CombinatoricsGraphNs838.matrix_card_le_lem_2 d hS hS']

private theorem log_card_le_of_matrix_lem_14 [DecidableEq ι] (hS : A.ConvexMeasureNs104 S) {l : Matrix κ ι ℚ} {t : Matrix ι κ ℚ} {c : ℚ}
    (hc : c ≠ 0) {e : ℕ} (h : t * l = c ^ (e + 1) • 1) (ht : IsAbsMatrixLePred t (|(c : ℝ)| ^ e)) :
    ConvexMeasureNs826.matrixLinearDef_900 S * Real.log |(c : ℝ)| - 2 * coreArithmeticDef_2634 (Fintype.card κ + Fintype.card ι) ≤ d.matrixDef_868 S l := by
  have hce : c ^ (e + 1) ≠ 0 := pow_ne_zero _ hc
  have hm := d.matrix_linear_eq_of_matrix_lem_1330 hS t l
  rw [h, d.matrix_linear_eq_of_matrix_lem_562 hS _ hce, d.matrix_eq_zero_lem_36 hS, CoreArithmeticNs170.Sub.matrix_eq_lem, CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1384 (Ne.isUnit hce),
    CoreArithmeticNs170.Sub.matrix_eq_lem_2506, inf_bot_eq, d.matrix_linear_eq_zero_of_matrix_lem_46 MatrixLinearNs110.convex_measure_eq_lem_6724 (CoreArithmeticNs170.Sub.matrix_eq_lem_58 _), Rat.cast_pow, abs_pow,
    Real.log_pow] at hm
  have hle := d.matrix_linear_le_of_matrix_lem_64 (MatrixLinearNs110.matrix_eq_lem_2464 l hS) (pow_pos (abs_pos.2 (by exact_mod_cast hc)) e) ht
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, h, CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_842 (Ne.isUnit hce), CoreArithmeticNs170.Sub.matrix_eq_lem, Real.log_pow] at hle
  push_cast at hm hle
  nlinarith

private theorem abs_le_lem_2422 {α β : ℚ} (h : |β| ≤ |α|) {a b e : ℕ} (he : a + b = e) :
    |(((-β) ^ a * α ^ b : ℚ) : ℝ)| ≤ |(α : ℝ)| ^ e := by
  have h' : |(β : ℝ)| ≤ |(α : ℝ)| := by exact_mod_cast h
  push_cast
  rw [abs_mul, abs_pow, abs_pow, abs_neg, ← he, pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h' a) (by positivity)

private theorem finrank_lt_lem_86 {p : ℤ × ℤ} {a b : ℤ} (hab : |a| ≤ |b|) (h : (a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1)) :
    ht p = Real.log |(b : ℝ)| := by
  have : a.natAbs ≤ b.natAbs := by
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hab
    exact_mod_cast hab
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ht, max_eq_right this, Nat.cast_natAbs, Int.cast_abs]
  · rw [ht, max_eq_left this, Nat.cast_natAbs, Int.cast_abs]

theorem combinatorics_graph_le_lem_12 {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.ConvexMeasureNs104 S) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) :
    ConvexMeasureNs826.matrixLinearDef_900 S * ht p - 2 * coreArithmeticDef_2634 (2 * e + 1) ≤ d.matrixDef_868 S (ConvexMeasureNs2026.matrixDef_328 (p.2 : ℚ) (-p.1) e) := by
  have hcard : Fintype.card (Fin (e + 1)) + Fintype.card (Fin e) = 2 * e + 1 := by simp; ring
  rcases le_total |p.1| |p.2| with h | h
  ·
    have hc : p.2 ≠ 0 := fun h0 => not_isCoprime_zero_zero <| by
      rwa [(abs_nonpos_iff (a := p.1)).1 (by simpa [h0] using h), h0] at hp
    have key := d.log_card_le_of_matrix_lem_14 hS (l := ConvexMeasureNs2026.matrixDef_328 (p.2 : ℚ) (-p.1) e)
      (t := (p.2 : ℚ) • ConvexMeasureNs2026.IsMatrixLtPred16 (p.2 : ℚ) (-p.1) e) (c := p.2) (by exact_mod_cast hc) (e := e)
      (by rw [Matrix.smul_mul, ConvexMeasureNs2026.matrix_abs_exists_lem_28, smul_smul, ← pow_succ']) (by
        intro j m
        simp only [Matrix.smul_apply, ConvexMeasureNs2026.IsMatrixLtPred16, smul_eq_mul]
        split_ifs with hjm
        · rw [show (p.2 : ℚ) * ((-(-(p.1 : ℚ))) ^ ((m : ℕ) - j - 1) * (p.2 : ℚ) ^ (e - ((m : ℕ) - j))) =
              (-(-(p.1 : ℚ))) ^ ((m : ℕ) - j - 1) * (p.2 : ℚ) ^ (e - ((m : ℕ) - j) + 1) by ring]
          exact abs_le_lem_2422 (α := (p.2 : ℚ)) (β := -(p.1 : ℚ))
            (by rw [abs_neg]; exact_mod_cast h) (by omega)
        · simp)
    rwa [hcard, Rat.cast_intCast, ← finrank_lt_lem_86 h (Or.inl ⟨rfl, rfl⟩)] at key
  ·
    have hc : p.1 ≠ 0 := fun h0 => not_isCoprime_zero_zero <| by
      rwa [(abs_nonpos_iff (a := p.2)).1 (by simpa [h0] using h), h0] at hp
    have key := d.log_card_le_of_matrix_lem_14 hS (l := ConvexMeasureNs2026.matrixDef_328 (p.2 : ℚ) (-p.1) e)
      (t := (-(p.1 : ℚ)) • ConvexMeasureNs2026.IsMatrixLePred20 (p.2 : ℚ) (-p.1) e) (c := -(p.1 : ℚ)) (by simpa using hc) (e := e)
      (by rw [Matrix.smul_mul, ConvexMeasureNs2026.matrix_abs_exists_lem, smul_smul, ← pow_succ']) (by
        intro j m
        simp only [Matrix.smul_apply, ConvexMeasureNs2026.IsMatrixLePred20, smul_eq_mul]
        split_ifs with hjm
        · rw [show (-(p.1 : ℚ)) * ((-(p.2 : ℚ)) ^ ((j : ℕ) - m) * (-(p.1 : ℚ)) ^ (e - 1 - ((j : ℕ) - m))) =
              (-(p.2 : ℚ)) ^ ((j : ℕ) - m) * (-(p.1 : ℚ)) ^ (e - 1 - ((j : ℕ) - m) + 1) by ring]
          exact abs_le_lem_2422 (α := -(p.1 : ℚ)) (β := (p.2 : ℚ))
            (by rw [abs_neg]; exact_mod_cast h) (by omega)
        · simp)
    rwa [hcard, Rat.cast_neg, Rat.cast_intCast, abs_neg, ← finrank_lt_lem_86 h (Or.inr ⟨rfl, rfl⟩)] at key

end ConvexMeasureNs62
end PlacedTensorLiouville
