module
public import Proofs.MatrixLinear.CorollariesSumCoeffEqPart2
public import Proofs.MatrixLinear.CorollariesComplexAnalyticEqPart2
public import Proofs.MatrixLinear.CorollariesMatrixLinearNePart2
public import Proofs.CombinatoricsGraph.CorollariesCombinatoricsGraphNs458Part2
public import Proofs.CoreArithmetic.CorollariesDiscrExists8Part2
public import Proofs.CoreArithmetic.CorollariesSumSumStructPart2

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

section Classes

variable {p : ℕ} [Fact p.Prime] {h_mem_hyp_434 h_eq_zero_hyp_44 : ℕ → ℝ} {q : ℚ}

private lemma matrix_linear_iff_of_matrix_zmod_lem_2 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : CoreArithmeticNs2188 ψ i (-X) ↔ CoreArithmeticNs2188 ψ i X := by
  have diff_det_eq_of_matrix_lem_6 : (-X).det = X.det := by simp [Matrix.det_neg]
  have h_step_hyp_18170 : matrixZmodMatrixDef_16 (-X) ψ = -matrixZmodMatrixDef_16 X ψ := by simp [matrixZmodMatrixDef_16, Matrix.trace_neg]
  have h_step_hyp_45128 : (∃ k : ZMod p, -X = k • ψ) ↔ ∃ k : ZMod p, X = k • ψ := by
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨-k, by rw [_root_.neg_smul, ← hk, neg_neg]⟩
    · rintro ⟨k, hk⟩
      exact ⟨-k, by rw [_root_.neg_smul, hk]⟩
  simp only [CoreArithmeticNs2188, diff_det_eq_of_matrix_lem_6, h_step_hyp_18170, neg_eq_zero, ne_eq, h_step_hyp_45128]

open Classical in
private lemma matrix_linear_eq_of_matrix_zmod_lem_34 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixSumZmodDef_6 ψ i (m, X) = if matrixZmodDef_18 i = m ∧ CoreArithmeticNs2188 ψ i X then 1 else 0 := by
  simp [matrixSumZmodDef_6, Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq, ite_and]

open Classical in
private lemma matrix_det_zmod_eq_zero_lem_6 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixDetSumDef q ψ (m, X) = (if 0 = m ∧ X.det = 0 ∧ matrixZmodMatrixDef_16 X ψ = 0 then 1 else 0) +
      (if 0 = m ∧ (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) = X then q else 0) := by
  simp [matrixDetSumDef, Finsupp.single_apply, Prod.mk.injEq, ite_and]

open Classical in
private lemma matrix_linear_eq_of_matrix_zmod_lem_58 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : matrixDetSumDef q ψ (m, -X) = matrixDetSumDef q ψ (m, X) := by
  have hd : (-X).det = X.det := by simp [Matrix.det_neg]
  have hq : matrixZmodMatrixDef_16 (-X) ψ = 0 ↔ matrixZmodMatrixDef_16 X ψ = 0 := by simp [matrixZmodMatrixDef_16, Matrix.trace_neg]
  rw [matrix_det_zmod_eq_zero_lem_6, matrix_det_zmod_eq_zero_lem_6, hd]
  simp only [hq, zero_eq_neg, @eq_comm _ (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) X]

private lemma matrix_linear_eq_of_matrix_zmod_lem_44 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : matrixSumZmodDef_6 ψ i (m, -X) = matrixSumZmodDef_6 ψ i (m, X) := by
  classical
  simp only [matrix_linear_eq_of_matrix_zmod_lem_34, matrix_linear_iff_of_matrix_zmod_lem_2]

theorem matrix_linear_prop_of_zmod_lem_24
    (hL : IsMatrixPrimeSumExistsPred) (hW : IsPrimeZmodEqPred4) (hE : IsPrimeZmodExistsPred2) (hG : IsPrimeZmodNeZeroPred2)
    (hS : IsPrimeZmodExistsPred22) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) (hR : IsPrimeZmodEqPred12) (h_mem_hyp_3164 : IsAbelianHeightsIffPred10) (hO : IsAnalyticOrderEqZeroPred)
    (hT : HasSumSumStruct) {t : ZMod p} (hp : 37 ≤ p) (ht : t ≠ 0)
    (hw : IsMvpolyPolySuppEqZeroPred (absDef_250 t) h_mem_hyp_434 h_eq_zero_hyp_44) (h1 : h_mem_hyp_434 0 = 1) (hq : h_eq_zero_hyp_44 0 = q)
    (h_ideal_mem_hyp_32 : ∀ n : ℕ, 0 < n → exp (-2 * π * n / √p) / 1000 ≤ h_mem_hyp_434 n ∧ h_mem_hyp_434 n ≤ 39 * exp (-(n : ℝ) / √p))
    (h_finrank_le_hyp_36 : ∀ n : ℕ, 0 < n →
      exp (-2 * π * n / (p * √p)) / 1000 ≤ h_eq_zero_hyp_44 n ∧ h_eq_zero_hyp_44 n ≤ 39 * exp (-(n : ℝ) / (p * √p))) :
    ∃ N₀ m₀ c F, CoreArithmeticNs3226 t N₀ m₀ c F ∧ IsMatrixZmodPropPred h_mem_hyp_434 h_eq_zero_hyp_44 t N₀ m₀ c := by
  have hpos : ∀ i, 0 < matrixZmodDef_12 h_mem_hyp_434 h_eq_zero_hyp_44 i := fun i => by
    have h2 : 0 < h_mem_hyp_434 (matrixZmodDef_18 i) := lt_of_lt_of_le (by positivity) (h_ideal_mem_hyp_32 _ (Nat.succ_pos _)).1
    have h3 : 0 < h_eq_zero_hyp_44 (matrixZmodDef_18 i) := lt_of_lt_of_le (by positivity) (h_finrank_le_hyp_36 _ (Nat.succ_pos _)).1
    unfold matrixZmodDef_12
    split_ifs <;> first | omega | linarith
  obtain ⟨a, ha0, ha⟩ := core_arithmetic_eq_lem_18926
  have : FiniteDimensional ℚ (MatrixZmodStruct8 p) :=
    matrix_linear_finite_lem_14 hW hE hG hS matrix_eq_zero_lem_168 h_mem_hyp_3164 ha ha0
  have hp2 : p ≠ 2 := by omega
  have hsum := submodule_has_sum_eq_of_matrix_zmod_lem hp2
    (fun lam val_fld_4140 => matrix_linear_exists_of_matrix_zmod_lem_10 hL hW hE hG hS matrix_eq_zero_lem_168 hR h_mem_hyp_3164 hO hp ha ha0 lam val_fld_4140) ht hw h1 hq
  obtain ⟨m₀, hm₀, hk, w', hw', hrel⟩ := hT (MatrixZmodStruct8 p)
    (Submodule.Quotient.mk (matrixDetSumDef q (absDef_250 t)))
    (fun i => Submodule.Quotient.mk (matrixSumZmodDef_6 (absDef_250 t) i)) (matrixZmodDef_12 h_mem_hyp_434 h_eq_zero_hyp_44)
    hpos hsum (3 * p ^ 2) 3 (by norm_num)
  obtain ⟨M₀, h_step_hyp_8892⟩ := hk
  have hM : p ^ 2 ≤ M₀ := by
    generalize p ^ 2 = x at hm₀ ⊢
    omega
  have hw'' : ∀ i < 3 * M₀, 9999 / 10000 * matrixZmodDef_12 h_mem_hyp_434 h_eq_zero_hyp_44 i ≤ (w' i : ℝ) ∧
      (w' i : ℝ) ≤ 10001 / 10000 * matrixZmodDef_12 h_mem_hyp_434 h_eq_zero_hyp_44 i := fun i hi => hw' i (by omega)
  have hmem : matrixSumZmodDef_4 q (absDef_250 t) (3 * M₀) w' ∈ IsSubmoduleMatrixAbsExistsPred4 p ⊔ IsSubmoduleMatrixDetExistsPred p := by
    rw [← Submodule.Quotient.mk_eq_zero, ← h_step_hyp_8892, ← hrel, matrixSumZmodDef_4, Submodule.Quotient.mk_add]
    congr 1
    exact (map_sum (IsSubmoduleMatrixAbsExistsPred4 p ⊔ IsSubmoduleMatrixDetExistsPred p).mkQ _ _).trans (by simp)
  have heven : ∀ m X, matrixSumZmodDef_4 q (absDef_250 t) (3 * M₀) w' (m, -X) = matrixSumZmodDef_4 q (absDef_250 t) (3 * M₀) w' (m, X) := by
    intro m X
    classical
    simp only [matrixSumZmodDef_4, Finsupp.coe_add, Pi.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      matrix_linear_eq_of_matrix_zmod_lem_44, matrix_linear_eq_of_matrix_zmod_lem_58]
  have h_integral_hyp_50 : ∀ m X, matrixSumZmodDef_4 q (absDef_250 t) (3 * M₀) w' (m, X) ≠ 0 → (m : ZMod p) = X.det := by
    intro m X coeff_ne_zero_of_val_lem
    by_contra hc
    apply coeff_ne_zero_of_val_lem
    classical
    simp only [matrixSumZmodDef_4, Finsupp.coe_add, Pi.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      matrix_linear_eq_of_matrix_zmod_lem_34, matrix_det_zmod_eq_zero_lem_6]
    have hz : ∀ i, ¬(matrixZmodDef_18 i = m ∧ CoreArithmeticNs2188 (absDef_250 t) i X) := by
      rintro i ⟨rfl, h, -⟩
      exact hc h.symm
    have h1 : ¬(0 = m ∧ X.det = 0 ∧ matrixZmodMatrixDef_16 X (absDef_250 t) = 0) := by
      rintro ⟨rfl, h, -⟩
      exact hc (by simp [h])
    have h2 : ¬(0 = m ∧ (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) = X) := by
      rintro ⟨rfl, rfl⟩
      exact hc (by simp)
    simp only [hz, h1, h2, ↓reduceIte, smul_zero, Finset.sum_const_zero, add_zero]
  obtain ⟨F, hF, hP⟩ := matrix_linear_exists_of_matrix_det_lem_8 hL heven h_integral_hyp_50 hmem
  obtain ⟨N₀, c, F', h⟩ := combinatorics_graph_exists_of_matrix_zmod_lem_2 ht hp hM hw'' h_ideal_mem_hyp_32 h_finrank_le_hyp_36 hF hP
  exact ⟨N₀, M₀, c, F', h⟩

end Classes

theorem matrix_linear_le_lem_1348 {b : ℝ} (hb : 0 ≤ b) (n : ℕ) : exp (-2 * π * n / b) / 1000 ≤ exp (-2 * π * n / b) ∧
    exp (-2 * π * n / b) ≤ 39 * exp (-(n : ℝ) / b) := by
  have h : exp (-2 * π * n / b) ≤ exp (-(n : ℝ) / b) := exp_le_exp.2
    (div_le_div_of_nonneg_right (by nlinarith [pi_gt_three, n.cast_nonneg (α := ℝ)]) hb)
  exact ⟨by linarith [exp_pos (-2 * π * n / b)], by linarith [exp_pos (-(n : ℝ) / b)]⟩

theorem matrix_linear_prop_lem_806 (hL : IsMatrixPrimeSumExistsPred) (hW : IsPrimeZmodEqPred4) (hE : IsPrimeZmodExistsPred2) (hG : IsPrimeZmodNeZeroPred2)
    (hS : IsPrimeZmodExistsPred22) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) (hR : IsPrimeZmodEqPred12) (h_mem_hyp_3164 : IsAbelianHeightsIffPred10) (hO : IsAnalyticOrderEqZeroPred)
    (hT : HasSumSumStruct) : ArtinGaloisHomogenizeNs := fun p _ t hp ht => by
  obtain ⟨N₀, m₀, c, F, h, -⟩ := matrix_linear_prop_of_zmod_lem_24 (q := 1)
    (h_mem_hyp_434 := fun n => exp (-2 * π * n / √p)) (h_eq_zero_hyp_44 := fun n => exp (-2 * π * n / (p * √p)))
    hL hW hE hG hS matrix_eq_zero_lem_168 hR h_mem_hyp_3164 hO hT hp ht
    (fun _ _ hG => (hG.matrix_has_sum_eq_of_zmod_lem hL (matrix_linear_ne_zero_of_zmod_lem_8 t)).2) (by simp) (by simp)
    (fun n _ => matrix_linear_le_lem_1348 (by positivity) n) (fun n _ => matrix_linear_le_lem_1348 (by positivity) n)
  exact ⟨N₀, m₀, c, F, h⟩

end Corollaries
