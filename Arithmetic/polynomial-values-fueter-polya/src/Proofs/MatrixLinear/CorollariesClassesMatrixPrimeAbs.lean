module
public import Proofs.MatrixLinear.CorollariesSumCoeffEqPart2
public import Proofs.MatrixLinear.CorollariesComplexAnalyticEqPart3
public import Proofs.MatrixLinear.CorollariesMatrixLinearNePart3
public import Proofs.CombinatoricsGraph.CorollariesCombinatoricsGraphNs458
public import Proofs.CoreArithmetic.CorollariesDiscrExists8Part2
public import Proofs.CoreArithmetic.CorollariesSumSumStruct

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

private lemma matrix_prime_abs_iff_lem (p i : ℕ) : 0 < matrixZmodDef_12 p i := by
  unfold matrixZmodDef_12
  split_ifs with h1 h0 <;> first | omega | positivity

section Classes

variable {p : ℕ} [Fact p.Prime]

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
    matrixDetSumDef ψ (m, X) = (if 0 = m ∧ X.det = 0 ∧ matrixZmodMatrixDef_16 X ψ = 0 then 1 else 0) +
      (if 0 = m ∧ (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) = X then 1 else 0) := by
  simp [matrixDetSumDef, Finsupp.single_apply, Prod.mk.injEq, ite_and]

open Classical in
private lemma matrix_linear_eq_of_matrix_zmod_lem_58 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : matrixDetSumDef ψ (m, -X) = matrixDetSumDef ψ (m, X) := by
  have hd : (-X).det = X.det := by simp [Matrix.det_neg]
  have hq : matrixZmodMatrixDef_16 (-X) ψ = 0 ↔ matrixZmodMatrixDef_16 X ψ = 0 := by simp [matrixZmodMatrixDef_16, Matrix.trace_neg]
  rw [matrix_det_zmod_eq_zero_lem_6, matrix_det_zmod_eq_zero_lem_6, hd]
  simp only [hq, zero_eq_neg, @eq_comm _ (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) X]

private lemma matrix_linear_eq_of_matrix_zmod_lem_44 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : matrixSumZmodDef_6 ψ i (m, -X) = matrixSumZmodDef_6 ψ i (m, X) := by
  classical
  simp only [matrix_linear_eq_of_matrix_zmod_lem_34, matrix_linear_iff_of_matrix_zmod_lem_2]

end Classes

theorem matrix_linear_prop_lem_806 (hL : IsMatrixPrimeSumExistsPred) (hW : IsPrimeZmodEqPred4) (hE : IsPrimeZmodExistsPred2) (hG : IsPrimeZmodNeZeroPred2)
    (hS : IsPrimeZmodExistsPred22) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) (hR : IsPrimeZmodEqPred12) (h_mem_hyp_3164 : IsAbelianHeightsIffPred10) (hO : IsAnalyticOrderEqZeroPred)
    (hT : HasSumSumStruct) : ArtinGaloisHomogenizeNs := by
  intro p _ t hp ht
  obtain ⟨a, ha0, ha⟩ := core_arithmetic_eq_lem_18926
  have : FiniteDimensional ℚ (MatrixZmodStruct8 p) :=
    matrix_linear_finite_lem_14 hW hE hG hS matrix_eq_zero_lem_168 h_mem_hyp_3164 ha ha0
  have hp2 : p ≠ 2 := by omega
  have hsum := submodule_has_sum_eq_of_matrix_zmod_lem hL hp2
    (fun lam val_fld_4140 => matrix_linear_exists_of_matrix_zmod_lem_10 hL hW hE hG hS matrix_eq_zero_lem_168 hR h_mem_hyp_3164 hO hp ha ha0 lam val_fld_4140) ht
  obtain ⟨m₀, hm₀, hk, w', hw', hrel⟩ := hT (MatrixZmodStruct8 p)
    (Submodule.Quotient.mk (matrixDetSumDef (absDef_250 t)))
    (fun i => Submodule.Quotient.mk (matrixSumZmodDef_6 (absDef_250 t) i)) (matrixZmodDef_12 p)
    (matrix_prime_abs_iff_lem p) hsum (3 * p ^ 2) 3 (by norm_num)
  obtain ⟨M₀, h_step_hyp_8892⟩ := hk
  have hM : p ^ 2 ≤ M₀ := by
    generalize p ^ 2 = x at hm₀ ⊢
    omega
  have hw'' : ∀ i < 3 * M₀, matrixZmodDef_12 p i / 2 ≤ (w' i : ℝ) ∧ (w' i : ℝ) ≤ 2 * matrixZmodDef_12 p i :=
    fun i hi => hw' i (by omega)
  have hmem : matrixSumZmodDef_4 (absDef_250 t) (3 * M₀) w' ∈ IsSubmoduleMatrixAbsExistsPred4 p ⊔ IsSubmoduleMatrixDetExistsPred p := by
    rw [← Submodule.Quotient.mk_eq_zero, ← h_step_hyp_8892, ← hrel, matrixSumZmodDef_4, Submodule.Quotient.mk_add]
    congr 1
    exact (map_sum (IsSubmoduleMatrixAbsExistsPred4 p ⊔ IsSubmoduleMatrixDetExistsPred p).mkQ _ _).trans (by simp)
  have heven : ∀ m X, matrixSumZmodDef_4 (absDef_250 t) (3 * M₀) w' (m, -X) = matrixSumZmodDef_4 (absDef_250 t) (3 * M₀) w' (m, X) := by
    intro m X
    classical
    simp only [matrixSumZmodDef_4, Finsupp.coe_add, Pi.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      matrix_linear_eq_of_matrix_zmod_lem_44, matrix_linear_eq_of_matrix_zmod_lem_58]
  have h_integral_hyp_50 : ∀ m X, matrixSumZmodDef_4 (absDef_250 t) (3 * M₀) w' (m, X) ≠ 0 → (m : ZMod p) = X.det := by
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
  obtain ⟨N₀, c, F', h⟩ := combinatorics_graph_exists_of_matrix_zmod_lem_2 ht hp hM hw'' hF hP
  exact ⟨N₀, M₀, c, F', h⟩

end Corollaries
