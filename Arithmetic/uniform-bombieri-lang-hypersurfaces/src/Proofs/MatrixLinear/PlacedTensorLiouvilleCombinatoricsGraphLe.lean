module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634
public import Proofs.WittSubspace.PlacedTensorLiouvilleCastMatrixLt2
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleMatrixLogCard
import Proofs.CoreArithmetic.ConvexMeasureNs2026CoreArithmeticEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176

theorem combinatorics_graph_le_lem_294 (m : ℕ) : 0 ≤ coreArithmeticDef_2634 m :=
  mul_nonneg m.cast_nonneg (by exact_mod_cast Real.log_natCast_nonneg (2 * m))
theorem mono_abs_le_lem_30 : Monotone coreArithmeticDef_2634 := fun m n h => by
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa [coreArithmeticDef_2634] using combinatorics_graph_le_lem_294 n
  · have h' : (m : ℝ) ≤ n := Nat.cast_le.2 h
    exact mul_le_mul h' (Real.log_le_log (by positivity) (by linarith))
      (by exact_mod_cast Real.log_natCast_nonneg (2 * m)) n.cast_nonneg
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

theorem matrix_linear_eq_of_matrix_lem_1124 (hS : A.ConvexMeasureNs104 S) {t : Matrix κ ι ℚ} {t' : Matrix κ ι ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : matrixMatrixDef_262 ℚ t' = (q : ℚ) • t) :
    d.matrixDef_868 S t = d.convex_measure_eq_lem_7024 S t' - ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (S.map t) * Real.log |(q : ℝ)| := by
  have hd : (matrixProdMatrixDef_6 t : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (matrix_lt_lem_60 t).ne'
  have common : (matrixProdMatrixDef_6 t : ℤ) • t' = q • matrixMatrixDef_140 t := matrix_inj_lt_lem <| by
    rw [matrix_eq_lem_968, matrix_eq_lem_968, h, matrix_linear_eq_of_matrix_lem_1218, smul_smul, smul_smul, Int.cast_natCast, mul_comm]
  have h₁ := witt_subspace_eq_lem_2598 d hS hd t'
  rw [common, witt_subspace_eq_lem_2598 d hS hq, tensor_liouville_eq_lem_710 (Int.cast_ne_zero.2 hq) h,
    tensor_liouville_eq_lem_710 (Nat.cast_ne_zero.2 (matrix_lt_lem_60 t).ne') (matrix_linear_eq_of_matrix_lem_1218 t), Int.cast_natCast, Nat.abs_cast] at h₁
  rw [matrixDef_868]
  linarith
theorem matrix_linear_eq_of_matrix_lem_1194 (hS : A.ConvexMeasureNs104 S) (t : Matrix κ ι ℤ) : d.matrixDef_868 S (matrixMatrixDef_262 ℚ t) = d.convex_measure_eq_lem_7024 S t := by
  simpa using d.matrix_linear_eq_of_matrix_lem_1124 hS (t := matrixMatrixDef_262 ℚ t) (t' := t) one_ne_zero (by simp)
theorem matrix_linear_eq_of_matrix_lem_562 (hS : A.ConvexMeasureNs104 S) (t : Matrix κ ι ℚ) {q : ℚ} (hq : q ≠ 0) :
    d.matrixDef_868 S (q • t) = d.matrixDef_868 S t + ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (S.map t) * Real.log |(q : ℝ)| := by
  obtain ⟨a, u, ha, hu⟩ := core_arithmetic_ne_zero_lem_692 t
  have hd : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.2 q.den_nz
  have hn : q.num ≠ 0 := Rat.num_ne_zero.2 hq
  have hu' : matrixMatrixDef_262 ℚ (q.num • u) = ((a * q.den : ℤ) : ℚ) • q • t := by
    rw [matrix_eq_lem_968, hu, smul_smul, smul_smul, ← q.mul_den_eq_num]
    push_cast
    ring_nf
  have diff_on_diff_exists_lem_8 : Real.log |(q : ℝ)| = Real.log |(q.num : ℝ)| - Real.log |((q.den : ℤ) : ℝ)| := by
    rw [Rat.cast_def, abs_div, Real.log_div (by simpa using hn) (by simp), Int.cast_natCast]
  rw [d.matrix_linear_eq_of_matrix_lem_1124 hS (mul_ne_zero ha hd) hu', d.matrix_linear_eq_of_matrix_lem_1124 hS ha hu, witt_subspace_eq_lem_2598 d hS hn,
    CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_842 hq.isUnit, tensor_liouville_eq_lem_710 (Int.cast_ne_zero.2 ha) hu, diff_on_diff_exists_lem_8, Int.cast_mul, abs_mul,
    Real.log_mul (by simpa using ha) (by simp)]
  ring
theorem matrix_eq_zero_lem_36 [DecidableEq ι] (hS : A.ConvexMeasureNs104 S) : d.matrixDef_868 S (1 : Matrix ι ι ℚ) = 0 := by
  rw [← matrix_lt_lem_2, d.matrix_linear_eq_of_matrix_lem_1194 hS, convex_measure_eq_of_matrix_lem_136 d (one_mul 1), MatrixLinearNs110.IsAbsExistsPred156, matrix_lt_lem_2, CoreArithmeticNs170.Sub.matrix_eq_lem, sub_self]
theorem matrix_linear_eq_zero_of_matrix_lem_46 (hS : A.ConvexMeasureNs104 S) {t : Matrix κ ι ℚ} (h : (S.map t : A.M.Sub κ) = ⊥) : d.matrixDef_868 S t = 0 := by
  obtain ⟨q, u, hq, hu⟩ := core_arithmetic_ne_zero_lem_692 t
  rw [d.matrix_linear_eq_of_matrix_lem_1124 hS hq hu, witt_subspace_eq_zero_of_matrix_lem d ((tensor_liouville_eq_lem_710 (Int.cast_ne_zero.2 hq) hu S).trans h), h, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, zero_mul,
    sub_zero]
theorem matrix_linear_eq_of_matrix_lem_1066 (hS : A.ConvexMeasureNs104 S) {t t' : Matrix κ ι ℚ} (h : S ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (t - t') ⊥) :
    d.matrixDef_868 S t = d.matrixDef_868 S t' := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := matrix_exists_lem_54 t t'
  have h' : S ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ u - matrixMatrixDef_262 ℚ u') ⊥ := by
    rwa [hu, hu', ← smul_sub, CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1384 (Int.cast_ne_zero.2 hq).isUnit]
  rw [d.matrix_linear_eq_of_matrix_lem_1124 hS hq hu, d.matrix_linear_eq_of_matrix_lem_1124 hS hq hu', convex_measure_eq_of_matrix_lem_130 d h', matrix_linear_eq_of_zmod_lem h]
theorem matrix_eq_lem_2146 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {S' : A.M.Sub ι'} (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S')
    (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) :
    d.matrixDef_868 (matrix_linear_prop_lem_1388 S S') (Matrix.fromBlocks t 0 0 t') = d.matrixDef_868 S t + d.matrixDef_868 S' t' := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := matrix_exists_lem_54 t t'
  have h : matrixMatrixDef_262 ℚ (Matrix.fromBlocks u 0 0 u') = (q : ℚ) • Matrix.fromBlocks t 0 0 t' := by
    rw [matrix_linear_eq_of_matrix_lem_1402, hu, hu', Matrix.fromBlocks_smul, _root_.smul_zero, _root_.smul_zero]
  rw [d.matrix_linear_eq_of_matrix_lem_1124 (convex_measure_eq_lem_7706 hS hS') hq h, d.matrix_linear_eq_of_matrix_lem_1124 hS hq hu, d.matrix_linear_eq_of_matrix_lem_1124 hS' hq hu', witt_subspace_eq_of_matrix_lem_2 d hS hS',
    CoreArithmeticNs170.Sub.matrix_eq_lem_878, ConvexMeasureNs826.convex_measure_eq_lem_204]
  ring
theorem matrix_linear_eq_of_matrix_lem_244 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') (hS : A.ConvexMeasureNs104 S)
    (t : Matrix κ ι ℚ) : d.matrixDef_868 (combinatoricsGraphDef_24 e S) (t.submatrix f.symm e.symm) = d.matrixDef_868 S t := by
  obtain ⟨q, u, hq, hu⟩ := core_arithmetic_ne_zero_lem_692 t
  have h : matrixMatrixDef_262 ℚ (u.submatrix f.symm e.symm) = (q : ℚ) • t.submatrix f.symm e.symm :=
    congrArg (Matrix.submatrix · f.symm e.symm) hu
  rw [d.matrix_linear_eq_of_matrix_lem_1124 (matrix_eq_lem_2464 _ hS) hq h, d.matrix_linear_eq_of_matrix_lem_1124 hS hq hu, witt_subspace_eq_of_matrix_lem_120 d e f hS, matrix_linear_eq_of_matrix_lem_608, convex_measure_le_lem_2204]
theorem matrix_linear_eq_of_matrix_lem_866 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (hS : A.ConvexMeasureNs104 S) (t : Matrix κ ι ℚ) :
    d.matrixDef_868 ((A.act.hom g).app ι S) t = d.matrixDef_868 S t := by
  rw [matrixDef_868, matrixDef_868, witt_subspace_eq_of_matrix_lem_92 d g hS, ← (A.act.hom g).core_arithmetic_eq_lem_4674, A.prop_fld_1460]
theorem det_log_eq_of_matrix_lem_4 [DecidableEq κ] (hS : A.ConvexMeasureNs104 S) {t : Matrix κ ι ℚ} (ht : (S.map t : A.M.Sub κ) = ⊤)
    {p : Matrix κ κ ℚ} (hp : p.det ≠ 0) : d.matrixDef_868 S (p * t) = d.matrixDef_868 S t + Real.log |(p.det : ℝ)| := by
  obtain ⟨q, u, v, hq, hu, core_arithmetic_eq_lem_15176⟩ := matrix_exists_lem_54 t p
  have hq' : (q : ℝ) ≠ 0 := Int.cast_ne_zero.2 hq
  have h : matrixMatrixDef_262 ℚ (v * u) = ((q * q : ℤ) : ℚ) • (p * t) := by
    rw [core_arithmetic_eq_of_matrix_lem, hu, core_arithmetic_eq_lem_15176, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Int.cast_mul]
  have diff_det_eq_of_matrix_lem_6 : (v.det : ℚ) = q ^ Fintype.card κ * p.det := by rw [Int.cast_det, ← matrixMatrixDef_262, core_arithmetic_eq_lem_15176, Matrix.det_smul]
  have hv₀ : v.det ≠ 0 := Int.cast_ne_zero.1 (diff_det_eq_of_matrix_lem_6 ▸ mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.2 hq)) hp)
  have hdet' : (v.det : ℝ) = q ^ Fintype.card κ * p.det := by
    simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow] using congrArg (Rat.cast : ℚ → ℝ) diff_det_eq_of_matrix_lem_6
  have htop : (S.map (p * t) : A.M.Sub κ) = ⊤ := by
    rw [← CoreArithmeticNs170.Sub.matrix_eq_lem_46, ht]
    exact CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_8 (Matrix.mul_nonsing_inv _ hp.isUnit)
  rw [d.matrix_linear_eq_of_matrix_lem_1124 hS (mul_ne_zero hq hq) h, d.matrix_linear_eq_of_matrix_lem_1124 hS hq hu,
    det_log_eq_of_matrix_lem_2 d hS ((tensor_liouville_eq_lem_710 (Int.cast_ne_zero.2 hq) hu S).trans ht) hv₀, htop, ht, ConvexMeasureNs826.card_eq_lem_38, A.mass, hdet',
    Int.cast_mul]
  simp only [Real.log_abs]
  rw [Real.log_mul hq' hq', Real.log_mul (pow_ne_zero _ hq') (Rat.cast_ne_zero.2 hp), Real.log_pow]
  ring
theorem matrix_linear_eq_of_matrix_lem_1330 (hS : A.ConvexMeasureNs104 S) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) :
    d.matrixDef_868 S (s * t) + d.matrixDef_868 (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (s * t) ⊥) t = d.matrixDef_868 S t + d.matrixDef_868 (S.map t : A.M.Sub κ) s := by
  obtain ⟨q, u, v, hq, hu, core_arithmetic_eq_lem_15176⟩ := matrix_exists_lem_54 t s
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  have h : matrixMatrixDef_262 ℚ (v * u) = ((q * q : ℤ) : ℚ) • (s * t) := by
    rw [core_arithmetic_eq_of_matrix_lem, hu, core_arithmetic_eq_lem_15176, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Int.cast_mul]
  have hmul := witt_subspace_eq_of_matrix_lem_110 d hS v u
  rw [mvpoly_poly_le_lem (Int.cast_ne_zero.2 (mul_ne_zero hq hq)) h, tensor_liouville_eq_lem_710 hq' hu] at hmul
  have hlg := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 s (S.map t : A.M.Sub κ)
  rw [← CoreArithmeticNs170.Sub.submodule_matrix_eq_lem_14, CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_46] at hlg
  rw [d.matrix_linear_eq_of_matrix_lem_1124 hS (mul_ne_zero hq hq) h, d.matrix_linear_eq_of_matrix_lem_1124 hS hq hu, d.matrix_linear_eq_of_matrix_lem_1124 (matrix_eq_lem_2464 t hS) hq core_arithmetic_eq_lem_15176,
    d.matrix_linear_eq_of_matrix_lem_1124 (convex_measure_eq_lem_690 hS (matrix_eq_lem_860 _ convex_measure_eq_lem_6724)) hq hu, CoreArithmeticNs170.Sub.matrix_eq_lem_46, hlg, Int.cast_mul, abs_mul,
    Real.log_mul (by simpa using hq) (by simpa using hq)]
  linarith
theorem matrix_eq_lem_1176 [DecidableEq μ] {S' : A.M.Sub μ} (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') (t : Matrix κ ι ℚ)
    (t' : Matrix κ μ ℚ) (h : (S'.map t' : A.M.Sub κ) ≤ S.map t) :
    d.matrixDef_868 (matrix_linear_prop_lem_1388 S S') (Matrix.fromCols t t') = d.matrixDef_868 S t -
      d.matrixDef_868 (matrix_linear_prop_lem_1388 S S' ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (Matrix.fromCols t t') ⊥)
        (Matrix.fromCols (0 : Matrix μ ι ℚ) (1 : Matrix μ μ ℚ)) := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := matrix_exists_lem_54 t t'
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  have hX := convex_measure_eq_lem_7706 hS hS'
  have hcols : matrixMatrixDef_262 ℚ (Matrix.fromCols u u') = (q : ℚ) • Matrix.fromCols t t' := by
    rw [matrix_linear_eq_of_matrix_lem_660, hu, hu']
    ext k (i | i) <;> rfl
  rw [d.matrix_linear_eq_of_matrix_lem_1124 hX hq hcols, d.matrix_linear_eq_of_matrix_lem_1124 hS hq hu, matrix_eq_lem_2106 d hS hS' (by rwa [tensor_liouville_eq_lem_710 hq' hu, tensor_liouville_eq_lem_710 hq' hu']),
    mvpoly_poly_le_lem hq' hcols, CoreArithmeticNs170.Sub.matrix_eq_lem_624, sup_eq_left.2 h, ← matrix_eq_zero_lem_2, ← matrix_lt_lem_2, ← matrix_linear_eq_of_matrix_lem_660,
    d.matrix_linear_eq_of_matrix_lem_1194 (convex_measure_eq_lem_690 hX (matrix_eq_lem_860 _ convex_measure_eq_lem_6724))]
  ring

theorem matrix_linear_le_of_matrix_lem_64 (hS : A.ConvexMeasureNs104 S) {t : Matrix κ ι ℚ} {N : ℝ} (hN : 0 < N) (ht : IsAbsMatrixLePred t N) :
    d.matrixDef_868 S t ≤ ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (S.map t) * Real.log N + 2 * coreArithmeticDef_2634 (Fintype.card ι + Fintype.card κ) := by
  obtain ⟨q, u, hq, hu⟩ := core_arithmetic_ne_zero_lem_692 t
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  have entry : ∀ k i, (u k i).natAbs ≤ matrixMatrixDef_2 u := fun k i =>
    Finset.le_sup (f := fun p : κ × ι => (u p.1 p.2).natAbs) (Finset.mem_univ (k, i))
  by_cases h₀ : matrixMatrixDef_2 u = 0
  · have h_ne_zero_hyp_810 : u = 0 := by
      ext k i
      exact Int.natAbs_eq_zero.1 (Nat.le_zero.1 (h₀ ▸ entry k i))
    have hbot : (S.map t : A.M.Sub κ) = ⊥ := by
      rw [← tensor_liouville_eq_lem_710 hq' hu, h_ne_zero_hyp_810, MatrixLinearNs110.IsAbsExistsPred156, matrix_eq_zero_lem_2, CoreArithmeticNs170.Sub.matrix_abs_lt_lem_54]
    rw [d.matrix_linear_eq_zero_of_matrix_lem_46 hS hbot, hbot, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, zero_mul, zero_add]
    exact mul_nonneg two_pos.le (combinatorics_graph_le_lem_294 _)
  have h_mem_hyp_2086 : 0 < |(q : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hq)
  have norm : (matrixMatrixDef_2 u : ℝ) ≤ |(q : ℝ)| * N := by
    rw [← Nat.le_floor_iff (by positivity)]
    refine Finset.sup_le fun p _ => Nat.le_floor ?_
    have e : (u p.1 p.2 : ℝ) = q * t p.1 p.2 := by exact_mod_cast congrFun (congrFun hu p.1) p.2
    rw [Nat.cast_natAbs, Int.cast_abs, e, abs_mul]
    exact mul_le_mul_of_nonneg_left (ht _ _) h_mem_hyp_2086.le
  have diff_on_diff_exists_lem_8 := Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero h₀)) norm
  rw [Real.log_mul h_mem_hyp_2086.ne' hN.ne'] at diff_on_diff_exists_lem_8
  have hK := log_card_le_of_matrix_lem_8 d hS h₀ entry
  rw [tensor_liouville_eq_lem_710 hq' hu] at hK
  have := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (ConvexMeasureNs826.matrix_le_lem_220 (M := A.M) (S.map t))
  rw [d.matrix_linear_eq_of_matrix_lem_1124 hS hq hu]
  linarith
theorem matrix_card_le_lem_2 (hS : A.ConvexMeasureNs104 S) (hS' : A.ConvexMeasureNs104 S') :
    d.deg S + d.deg S' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.matrixPrimeDef_8 ℓ S S' - 4 * Fintype.card ι ≤
      d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
  classical
  simp only [matrix_eq_lem_808]
  exact CombinatoricsGraphNs838.matrix_card_le_lem_2 d hS hS'
private theorem log_card_le_of_matrix_lem_14 [DecidableEq ι] (hS : A.ConvexMeasureNs104 S) {l : Matrix κ ι ℚ} {t : Matrix ι κ ℚ} {c : ℚ}
    (hc : c ≠ 0) {e : ℕ} (h : t * l = c ^ (e + 1) • 1) (ht : IsAbsMatrixLePred t (|(c : ℝ)| ^ e)) :
    ConvexMeasureNs826.matrixLinearDef_900 S * Real.log |(c : ℝ)| - 2 * coreArithmeticDef_2634 (Fintype.card κ + Fintype.card ι) ≤ d.matrixDef_868 S l := by
  have hu : IsUnit (c ^ (e + 1)) := (pow_ne_zero _ hc).isUnit
  have hmul := d.matrix_linear_eq_of_matrix_lem_1330 hS t l
  rw [h, CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1384 hu, CoreArithmeticNs170.Sub.matrix_eq_lem_2506, inf_bot_eq, d.matrix_linear_eq_zero_of_matrix_lem_46 convex_measure_eq_lem_6724 (CoreArithmeticNs170.Sub.matrix_eq_lem_58 l),
    d.matrix_linear_eq_of_matrix_lem_562 hS _ (pow_ne_zero _ hc), d.matrix_eq_zero_lem_36 hS, CoreArithmeticNs170.Sub.matrix_eq_lem, Rat.cast_pow, abs_pow, Real.log_pow] at hmul
  have hK := d.matrix_linear_le_of_matrix_lem_64 (matrix_eq_lem_2464 l hS) (pow_pos (abs_pos.2 (Rat.cast_ne_zero.2 hc)) e) ht
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, h, CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_842 hu, CoreArithmeticNs170.Sub.matrix_eq_lem, Real.log_pow] at hK
  push_cast at hmul
  linarith
private theorem abs_le_lem_2422 {α β : ℚ} (h : |β| ≤ |α|) {a b e : ℕ} (he : a + b = e) :
    |(((-β) ^ a * α ^ b : ℚ) : ℝ)| ≤ |(α : ℝ)| ^ e := by
  have h' : |(β : ℝ)| ≤ |(α : ℝ)| := by exact_mod_cast h
  push_cast
  rw [abs_mul, abs_pow, abs_pow, abs_neg, ← he, pow_add]
  gcongr
theorem combinatorics_graph_le_lem_12 {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.ConvexMeasureNs104 S) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) :
    ConvexMeasureNs826.matrixLinearDef_900 S * ht p - 2 * coreArithmeticDef_2634 (2 * e + 1) ≤ d.matrixDef_868 S (ConvexMeasureNs2026.matrixDef_328 (p.2 : ℚ) (-p.1) e) := by
  rcases e with _ | e
  · rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11300 S ⊥, d.matrix_linear_eq_zero_of_matrix_lem_46 convex_measure_eq_lem_6724 (CoreArithmeticNs170.Sub.matrix_eq_lem_58 _), ConvexMeasureNs826.convex_measure_eq_zero_lem_754, zero_mul, zero_sub]
    exact neg_nonpos.2 (mul_nonneg two_pos.le (combinatorics_graph_le_lem_294 _))
  have card : Fintype.card (Fin (e + 1 + 1)) + Fintype.card (Fin (e + 1)) = 2 * (e + 1) + 1 := by
    simp only [Fintype.card_fin]
    omega
  have abs : ∀ n : ℤ, ((n.natAbs : ℕ) : ℝ) = |((n : ℚ) : ℝ)| := fun n => by simp
  rcases le_total p.1.natAbs p.2.natAbs with h | h
  · have h₂ : p.2 ≠ 0 := fun h₀ => hp.ne_zero_or_ne_zero.elim (fun h₁ => h₁ (by omega)) fun h₁ => h₁ h₀
    have hle : |(-p.1 : ℚ)| ≤ |(p.2 : ℚ)| := by
      rw [abs_neg, ← Int.cast_abs, ← Int.cast_abs, Int.cast_le, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
      exact Int.ofNat_le.2 h
    rw [ht, max_eq_right h, abs, ← card]
    refine log_card_le_of_matrix_lem_14 d hS (Int.cast_ne_zero.2 h₂) (ConvexMeasureNs2026.matrix_abs_exists_lem_28 _ _ _) fun j m => ?_
    rw [ConvexMeasureNs2026.IsMatrixLtPred16]
    split_ifs with hjm
    · exact abs_le_lem_2422 hle (by omega)
    · simp
  · have h₁ : p.1 ≠ 0 := fun h₀ => hp.ne_zero_or_ne_zero.elim (fun h₁ => h₁ h₀) fun h₂ => h₂ (by omega)
    have hle : |(p.2 : ℚ)| ≤ |(-p.1 : ℚ)| := by
      rw [abs_neg, ← Int.cast_abs, ← Int.cast_abs, Int.cast_le, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
      exact Int.ofNat_le.2 h
    rw [ht, max_eq_left h, abs, ← card, ← abs_neg, ← Rat.cast_neg]
    refine log_card_le_of_matrix_lem_14 d hS (neg_ne_zero.2 (Int.cast_ne_zero.2 h₁)) (ConvexMeasureNs2026.matrix_abs_exists_lem _ _ _) fun j m => ?_
    rw [ConvexMeasureNs2026.IsMatrixLePred20]
    split_ifs with hjm
    · exact abs_le_lem_2422 hle (by omega)
    · simp

end ConvexMeasureNs62
end PlacedTensorLiouville
