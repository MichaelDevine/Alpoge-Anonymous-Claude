module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace85

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420.aux_sym_5258.DerivationMatrixNs7
open AuxNs3019.AuxNs6255

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : AuxNs143 k K} {M : Type} [DecidableEq M]
  (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M)) (j : 𝓑.AuxNs73 ↪ M)

theorem aux_eq_lem_9527 (i : M) (u : K) : P.pd (.inr i) (P.x (.inr i) u) = P.x (.inr i) (𝓑.D u) := by
  rw [P.fld_2950, if_pos rfl]

theorem aux_eq_zero_lem_708 {i l : M} (h : l ≠ i) (u : K) : P.pd (.inr i) (P.x (.inr l) u) = 0 := by
  rw [P.fld_2950, if_neg (by simpa [eq_comm] using h)]

theorem aux_eq_lem_7738 {i l : M} (h : l ≠ i) : P.pd (.inr i) (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) = 1 := by
  rw [map_sub, aux_eq_lem_9527, aux_eq_zero_lem_708 P h, 𝓑.fld_969, map_one, sub_zero]

theorem aux_eq_zero_lem_1556 {i : M} (hi : i ∉ Set.range j) (a b : 𝓑.AuxNs73) : P.pd (.inr i) (matrixDef_7 P j a b) = 0 := by
  classical
  set A : Matrix 𝓑.AuxNs73 𝓑.AuxNs73 P.L := Matrix.of fun b' c => aux_sym_317 P (.inr (j c)) b' with h_step_53407
  have hA : ∀ b' c, P.pd (.inr i) (A b' c) = 0 := fun b' c =>
    aux_eq_zero_lem_708 P (fun h => hi ⟨c, h⟩) _
  show P.pd (.inr i) (A⁻¹ a b) = 0
  by_cases aux_sym_6395 : IsUnit A.det
  · set aux_sym_9049 : Matrix 𝓑.AuxNs73 𝓑.AuxNs73 P.L := Matrix.of fun a b => P.pd (.inr i) (A⁻¹ a b)
    have hDA : aux_sym_9049 * A = 0 := by
      ext a c
      have h1 := congrArg (P.pd (.inr i)) (congrFun (congrFun (Matrix.nonsing_inv_mul A aux_sym_6395) a) c)
      rw [Matrix.mul_apply, map_sum] at h1
      have h2 : P.pd (.inr i) ((1 : Matrix 𝓑.AuxNs73 𝓑.AuxNs73 P.L) a c) = 0 := by
        rw [Matrix.one_apply]
        split_ifs <;> simp
      rw [h2] at h1
      simp only [Derivation.leibniz, hA, smul_eq_mul, mul_zero, zero_add] at h1
      rw [Matrix.mul_apply, Matrix.zero_apply, ← h1]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have hD : aux_sym_9049 = 0 := by
      rw [← Matrix.mul_one aux_sym_9049, ← Matrix.mul_nonsing_inv A aux_sym_6395, ← Matrix.mul_assoc, hDA, Matrix.zero_mul]
    exact congrFun (congrFun hD a) b
  · rw [Matrix.nonsing_inv_apply_not_isUnit A aux_sym_6395]
    simp

theorem aux_eq_zero_lem_1937 {i l : M} (hi : i ∉ Set.range j) (h : l ≠ i) (a : 𝓑.AuxNs73) :
    P.pd (.inr i) (aux_sym_5765 P j a l) = 0 := by
  simp only [aux_sym_5765, map_sum, Derivation.leibniz, aux_eq_zero_lem_1556 P j hi, aux_sym_317, aux_eq_zero_lem_708 P h, smul_zero, add_zero,
    Finset.sum_const_zero]

theorem sum_eq_lem_284 {i : M} (hi : i ∉ Set.range j) (a : 𝓑.AuxNs73) :
    P.pd (.inr i) (aux_sym_5765 P j a i) = ∑ b, matrixDef_7 P j a b * P.x (.inr i) (𝓑.D (𝓑.s b)) := by
  simp only [aux_sym_5765, map_sum, Derivation.leibniz, aux_eq_zero_lem_1556 P j hi, aux_sym_317, aux_eq_lem_9527, smul_eq_mul, mul_zero,
    add_zero]

theorem aux_eq_lem_14296 {o i : M} (a₀ a₁ : 𝓑.AuxNs73) (hi : i ∉ Set.range j) (h_step_8510 : o ≠ i)
    (h_step_45449 : aux_sym_5765 P j a₀ i ≠ 0) (h_step_24527 : aux_sym_5765 P j a₀ o ≠ 0) (h_step_9548 : aux_sym_5765 P j a₁ o ≠ 0) :
    AuxNs3019.AuxNs6255.AuxNs336 P j o a₀ a₁ i = aux_sym_5765 P j a₀ o / aux_sym_5765 P j a₁ o *
      (aux_sym_5765 P j a₀ i * P.pd (.inr i) (aux_sym_5765 P j a₁ i) -
        aux_sym_5765 P j a₁ i * P.pd (.inr i) (aux_sym_5765 P j a₀ i)) / aux_sym_5765 P j a₀ i ^ 3 := by
  have hr : aux_sym_177 P j o a₀ a₁ i =
      aux_sym_5765 P j a₀ o / aux_sym_5765 P j a₁ o * (aux_sym_5765 P j a₁ i / aux_sym_5765 P j a₀ i) := by
    unfold aux_sym_177
    field_simp
  have hc : P.pd (.inr i) (aux_sym_5765 P j a₀ o / aux_sym_5765 P j a₁ o) = 0 := by
    rw [Derivation.leibniz_div, aux_eq_zero_lem_1937 P j hi h_step_8510, aux_eq_zero_lem_1937 P j hi h_step_8510]
    simp
  unfold AuxNs3019.AuxNs6255.AuxNs336
  rw [hr, Derivation.leibniz, hc, smul_zero, add_zero, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul]
  field_simp

end aux_sym_5167.aux_sym_9420.aux_sym_5258.DerivationMatrixNs7
