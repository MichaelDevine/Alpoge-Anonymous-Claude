module
public import Proofs.Polynomial.PolyLaurentMatrix6
public import Proofs.Matrix.MatrixDetSubmoduleEq18
public import Proofs.Matrix.MatrixDetSubmoduleNeZero15
public import Proofs.Matrix.MatrixDetZmodDefs2
public import Proofs.Matrix.MatrixComplex17
public import Proofs.NumberField.NumberFieldMatrixLinearMap14

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

section Classes

variable {p : ℕ} [Fact p.Prime] {h_step_5050 h_step_17928 : ℕ → ℝ} {q : ℚ}

private lemma iff_of_matrix_zmod_lem_4 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : AuxNs3722 ψ i (-X) ↔ AuxNs3722 ψ i X := by
  have aux_sym_6395 : (-X).det = X.det := by simp [Matrix.det_neg]
  have h_step_16059 : matrixTraceZmodDef_2 (-X) ψ = -matrixTraceZmodDef_2 X ψ := by simp [matrixTraceZmodDef_2, Matrix.trace_neg]
  have h_step_39849 : (∃ k : ZMod p, -X = k • ψ) ↔ ∃ k : ZMod p, X = k • ψ := by
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨-k, by rw [_root_.neg_smul, ← hk, neg_neg]⟩
    · rintro ⟨k, hk⟩
      exact ⟨-k, by rw [_root_.neg_smul, hk]⟩
  simp only [AuxNs3722, aux_sym_6395, h_step_16059, neg_eq_zero, ne_eq, h_step_39849]

open Classical in
private lemma eq_of_matrix_zmod_lem_50 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixZmodFinsetDef_6 ψ i (m, X) = if auxDef_11728 i = m ∧ AuxNs3722 ψ i X then 1 else 0 := by
  simp [matrixZmodFinsetDef_6, Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq, ite_and]

open Classical in
private lemma det_eq_zero_of_matrix_zmod_lem (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixDetZmodDef_4 q ψ (m, X) = (if 0 = m ∧ X.det = 0 ∧ matrixTraceZmodDef_2 X ψ = 0 then 1 else 0) +
      (if 0 = m ∧ (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) = X then q else 0) := by
  simp [matrixDetZmodDef_4, Finsupp.single_apply, Prod.mk.injEq, ite_and]

open Classical in
private lemma eq_of_matrix_zmod_lem_87 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : matrixDetZmodDef_4 q ψ (m, -X) = matrixDetZmodDef_4 q ψ (m, X) := by
  have hd : (-X).det = X.det := by simp [Matrix.det_neg]
  have hq : matrixTraceZmodDef_2 (-X) ψ = 0 ↔ matrixTraceZmodDef_2 X ψ = 0 := by simp [matrixTraceZmodDef_2, Matrix.trace_neg]
  rw [det_eq_zero_of_matrix_zmod_lem, det_eq_zero_of_matrix_zmod_lem, hd]
  simp only [hq, zero_eq_neg, @eq_comm _ (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) X]

private lemma eq_of_matrix_zmod_lem_58 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : matrixZmodFinsetDef_6 ψ i (m, -X) = matrixZmodFinsetDef_6 ψ i (m, X) := by
  classical
  simp only [eq_of_matrix_zmod_lem_50, iff_of_matrix_zmod_lem_4]

theorem exists_of_zmod_exp_lem
    (hL : matrixZmodPrimeDef_12) (hW : matrixZmodDef_19) (hE : zmodComplexDef_3) (hG : ringHomZmodComplexDef)
    (hS : zmodComplexDef_18) (aux_sym_5952 : auxDef_3268) (hR : zmodDef_293) (h_step_40867 : complexDef_569) (hO : complexDef_539)
    (hT : finsetSumDef_134) {t : ZMod p} (hp : 37 ≤ p) (ht : t ≠ 0)
    (hw : auxDef_10224 (aux_decl_666 t) h_step_5050 h_step_17928) (h1 : h_step_5050 0 = 1) (hq : h_step_17928 0 = q)
    (h_step_18087 : ∀ n : ℕ, 0 < n → exp (-2 * π * n / √p) / 1000 ≤ h_step_5050 n ∧ h_step_5050 n ≤ 39 * exp (-(n : ℝ) / √p))
    (h_step_10583 : ∀ n : ℕ, 0 < n →
      exp (-2 * π * n / (p * √p)) / 1000 ≤ h_step_17928 n ∧ h_step_17928 n ≤ 39 * exp (-(n : ℝ) / (p * √p))) :
    ∃ N₀ m₀ c F, AuxNs5506 t N₀ m₀ c F ∧ matrixDetZmodDef_2 h_step_5050 h_step_17928 t N₀ m₀ c := by
  have hpos : ∀ i, 0 < auxDef_8802 h_step_5050 h_step_17928 i := fun i => by
    have h2 : 0 < h_step_5050 (auxDef_11728 i) := lt_of_lt_of_le (by positivity) (h_step_18087 _ (Nat.succ_pos _)).1
    have h3 : 0 < h_step_17928 (auxDef_11728 i) := lt_of_lt_of_le (by positivity) (h_step_10583 _ (Nat.succ_pos _)).1
    unfold auxDef_8802
    split_ifs <;> first | omega | linarith
  obtain ⟨a, ha0, ha⟩ := complex_eq_lem_551
  have : FiniteDimensional ℚ (matrixZmodDef_30 p) :=
    of_complex_lem_531 hW hE hG hS aux_sym_5952 h_step_40867 ha ha0
  have hp2 : p ≠ 2 := by omega
  have hsum := submodule_of_matrix_linear_map_lem hp2
    (fun lam aux_sym_6910 => exists_of_matrix_linear_map_lem_2 hL hW hE hG hS aux_sym_5952 hR h_step_40867 hO hp ha ha0 lam aux_sym_6910) ht hw h1 hq
  obtain ⟨m₀, hm₀, hk, w', hw', hrel⟩ := hT (matrixZmodDef_30 p)
    (Submodule.Quotient.mk (matrixDetZmodDef_4 q (aux_decl_666 t)))
    (fun i => Submodule.Quotient.mk (matrixZmodFinsetDef_6 (aux_decl_666 t) i)) (auxDef_8802 h_step_5050 h_step_17928)
    hpos hsum (3 * p ^ 2) 3 (by norm_num)
  obtain ⟨M₀, h_step_7816⟩ := hk
  have hM : p ^ 2 ≤ M₀ := by
    generalize p ^ 2 = x at hm₀ ⊢
    omega
  have hw'' : ∀ i < 3 * M₀, 9999 / 10000 * auxDef_8802 h_step_5050 h_step_17928 i ≤ (w' i : ℝ) ∧
      (w' i : ℝ) ≤ 10001 / 10000 * auxDef_8802 h_step_5050 h_step_17928 i := fun i hi => hw' i (by omega)
  have hmem : auxDef_10545 q (aux_decl_666 t) (3 * M₀) w' ∈ matrixSubmoduleZmodDef_2 p ⊔ matrixDetSubmoduleDef_3 p := by
    rw [← Submodule.Quotient.mk_eq_zero, ← h_step_7816, ← hrel, auxDef_10545, Submodule.Quotient.mk_add]
    congr 1
    exact (map_sum (matrixSubmoduleZmodDef_2 p ⊔ matrixDetSubmoduleDef_3 p).mkQ _ _).trans (by simp)
  have heven : ∀ m X, auxDef_10545 q (aux_decl_666 t) (3 * M₀) w' (m, -X) = auxDef_10545 q (aux_decl_666 t) (3 * M₀) w' (m, X) := by
    intro m X
    classical
    simp only [auxDef_10545, Finsupp.coe_add, Pi.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      eq_of_matrix_zmod_lem_58, eq_of_matrix_zmod_lem_87]
  have h_step_54194 : ∀ m X, auxDef_10545 q (aux_decl_666 t) (3 * M₀) w' (m, X) ≠ 0 → (m : ZMod p) = X.det := by
    intro m X aux_sym_8036
    by_contra hc
    apply aux_sym_8036
    classical
    simp only [auxDef_10545, Finsupp.coe_add, Pi.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      eq_of_matrix_zmod_lem_50, det_eq_zero_of_matrix_zmod_lem]
    have hz : ∀ i, ¬(auxDef_11728 i = m ∧ AuxNs3722 (aux_decl_666 t) i X) := by
      rintro i ⟨rfl, h, -⟩
      exact hc h.symm
    have h1 : ¬(0 = m ∧ X.det = 0 ∧ matrixTraceZmodDef_2 X (aux_decl_666 t) = 0) := by
      rintro ⟨rfl, h, -⟩
      exact hc (by simp [h])
    have h2 : ¬(0 = m ∧ (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) = X) := by
      rintro ⟨rfl, rfl⟩
      exact hc (by simp)
    simp only [hz, h1, h2, ↓reduceIte, smul_zero, Finset.sum_const_zero, add_zero]
  obtain ⟨F, hF, hP⟩ := exists_of_matrix_det_lem_3 hL heven h_step_54194 hmem
  obtain ⟨N₀, c, F', h⟩ := exists_of_matrix_zmod_lem_6 ht hp hM hw'' h_step_18087 h_step_10583 hF hP
  exact ⟨N₀, M₀, c, F', h⟩

end Classes

theorem exp_le_lem_195 {b : ℝ} (hb : 0 ≤ b) (n : ℕ) : exp (-2 * π * n / b) / 1000 ≤ exp (-2 * π * n / b) ∧
    exp (-2 * π * n / b) ≤ 39 * exp (-(n : ℝ) / b) := by
  have h : exp (-2 * π * n / b) ≤ exp (-(n : ℝ) / b) := exp_le_exp.2
    (div_le_div_of_nonneg_right (by nlinarith [pi_gt_three, n.cast_nonneg (α := ℝ)]) hb)
  exact ⟨by linarith [exp_pos (-2 * π * n / b)], by linarith [exp_pos (-(n : ℝ) / b)]⟩

theorem aux_lem_11104 (hL : matrixZmodPrimeDef_12) (hW : matrixZmodDef_19) (hE : zmodComplexDef_3) (hG : ringHomZmodComplexDef)
    (hS : zmodComplexDef_18) (aux_sym_5952 : auxDef_3268) (hR : zmodDef_293) (h_step_40867 : complexDef_569) (hO : complexDef_539)
    (hT : finsetSumDef_134) : AuxNs6365 := fun p _ t hp ht => by
  obtain ⟨N₀, m₀, c, F, h, -⟩ := exists_of_zmod_exp_lem (q := 1)
    (h_step_5050 := fun n => exp (-2 * π * n / √p)) (h_step_17928 := fun n => exp (-2 * π * n / (p * √p)))
    hL hW hE hG hS aux_sym_5952 hR h_step_40867 hO hT hp ht
    (fun _ _ hG => (hG.matrix_zmod_lem hL (ne_zero_of_zmod_lem_12 t)).2) (by simp) (by simp)
    (fun n _ => exp_le_lem_195 (by positivity) n) (fun n _ => exp_le_lem_195 (by positivity) n)
  exact ⟨N₀, m₀, c, F, h⟩

end AuxNs3019
