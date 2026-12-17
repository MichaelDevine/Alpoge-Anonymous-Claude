module
public import Proofs.Polynomial.PolyMatrix4
import Proofs.Measure.MeasureMatrixTendsto17
import Proofs.Measure.MeasureMatrixSubmoduleIff2
import Proofs.Measure.MeasureFilterDist26
import Proofs.Measure.MeasureMatrixSubmodule12
import Proofs.Matrix.MatrixDetFinsetIff
import Proofs.Measure.MeasureIntegrableIntegralEq46
import Proofs.Polynomial.PolyMatrixDetIff10

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs359.AuxNs1675

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

namespace AuxNs4660

theorem aux_eq_lem_4902 {ι : Type} [Fintype ι] (X Y : M.Sub ι) :
    aux_sym_3844.aux_sym_6360 (X ⊔ Y) + aux_sym_3844.aux_sym_6360 (X ⊓ Y) = aux_sym_3844.aux_sym_6360 X + aux_sym_3844.aux_sym_6360 Y := by
  have e := AuxStruct315.aux_sym_4634 X Y
  rw [aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150] at e
  exact e

theorem poly_eq_lem_53 {aux_sym_7579 k q : ℕ} (x : Fin (2 * aux_sym_7579) → M.W) (i : Fin (2 * aux_sym_7579)) (hi : (i : ℕ) + k < q) :
    aux_sym_47 M.W (polyMatrixCoeffDef_3 ((X : K[X]) ^ k) (2 * aux_sym_7579) q) x ⟨(i : ℕ) + k, hi⟩ = x i := by
  rw [aux_sym_9294]
  simp only [polyMatrixCoeffDef_3, ← pow_add, coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · rw [if_pos (by omega), one_smul]
  · intro b _ hb
    have : (i : ℕ) + k ≠ k + (b : ℕ) := fun e => hb (Fin.ext (by omega))
    rw [if_neg this, zero_smul]
  · simp

theorem poly_eq_zero_lem_6 {aux_sym_7579 k q : ℕ} (x : Fin (2 * aux_sym_7579) → M.W) (j : Fin q) (hj : k + 2 * aux_sym_7579 ≤ (j : ℕ)) :
    aux_sym_47 M.W (polyMatrixCoeffDef_3 ((X : K[X]) ^ k) (2 * aux_sym_7579) q) x j = 0 := by
  rw [aux_sym_9294]
  simp only [polyMatrixCoeffDef_3, ← pow_add, coeff_X_pow]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : (j : ℕ) ≠ k + (i : ℕ) := by have := i.isLt; omega
  rw [if_neg this, zero_smul]

theorem poly_eq_lem_49 {aux_sym_7579 k q : ℕ} (h_step_36560 : k + 2 * aux_sym_7579 ≤ q) :
    AuxStruct26.Sub.aux_sym_254 (polyMatrixCoeffDef_3 ((X : K[X]) ^ k) (2 * aux_sym_7579) q) (⊥ : M.Sub (Fin q)) = ⊥ := by
  ext x
  rw [AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.aux_eq_lem_65, AuxStruct26.Sub.aux_eq_lem_65, Submodule.mem_bot, Submodule.mem_bot]
  constructor
  · intro h
    funext i
    have hi : (i : ℕ) + k < q := by have := i.isLt; omega
    rw [← poly_eq_lem_53 x i hi, h]
    rfl
  · intro h
    rw [h]
    funext j
    rw [aux_sym_9294]
    simp

theorem poly_eq_lem_199 {aux_sym_7579 k q : ℕ} :
    (⊤ : M.Sub (Fin (2 * aux_sym_7579))).map (polyMatrixCoeffDef_3 ((X : K[X]) ^ k) (2 * aux_sym_7579) q) ⊓
      (auxDef_6773 (0 : M.F) q).step ((k + 2 * aux_sym_7579 : ℕ) : ℝ) = ⊥ := by
  ext y
  rw [AuxStruct26.Sub.aux_eq_lem_33, Submodule.mem_inf, AuxStruct26.Sub.aux_sym_206, AuxStruct26.Sub.aux_eq_lem_65, Submodule.mem_bot, aux_eq_lem_14953,
    aux_sym_9833.aux_iff_lem_826]
  constructor
  · rintro ⟨⟨x, -, rfl⟩, hT⟩
    funext j
    by_cases hj : k + 2 * aux_sym_7579 ≤ (j : ℕ)
    · exact poly_eq_zero_lem_6 x j hj
    · have hpos : ¬ (((k + 2 * aux_sym_7579 : ℕ) : ℝ) - ((j : ℕ) : ℝ) ≤ 0) := by
        have : ((j : ℕ) : ℝ) < ((k + 2 * aux_sym_7579 : ℕ) : ℝ) := by exact_mod_cast (show (j : ℕ) < k + 2 * aux_sym_7579 by omega)
        linarith
      have h := hT j
      rw [aux_sym_6440.aux_sym_8603, if_neg hpos, AuxStruct26.Sub.aux_eq_lem_65, Submodule.mem_bot] at h
      exact congrFun h ()
  · intro h
    subst h
    refine ⟨⟨0, Submodule.zero_mem _, ?_⟩, fun j => ?_⟩
    · funext j
      rw [aux_sym_9294]
      simp
    · exact Submodule.zero_mem _

theorem of_poly_lem_101 {aux_sym_7579 k q : ℕ} {Y : M.Sub (Fin q)}
    (hY : Y ≤ (⊤ : M.Sub (Fin (2 * aux_sym_7579))).map (polyMatrixCoeffDef_3 ((X : K[X]) ^ k) (2 * aux_sym_7579) q)) :
    aux_sym_3844.aux_sym_6360 (Y ⊔ (auxDef_6773 (0 : M.F) q).step ((k + 2 * aux_sym_7579 : ℕ) : ℝ)) =
      aux_sym_3844.aux_sym_6360 Y + aux_sym_3844.aux_sym_6360 ((auxDef_6773 (0 : M.F) q).step ((k + 2 * aux_sym_7579 : ℕ) : ℝ)) := by
  have e := aux_eq_lem_4902 Y ((auxDef_6773 (0 : M.F) q).step ((k + 2 * aux_sym_7579 : ℕ) : ℝ))
  have hb : Y ⊓ (auxDef_6773 (0 : M.F) q).step ((k + 2 * aux_sym_7579 : ℕ) : ℝ) = ⊥ :=
    eq_bot_iff.2 ((inf_le_inf_right _ hY).trans (poly_eq_lem_199 (aux_sym_7579 := aux_sym_7579) (k := k) (q := q)).le)
  rw [hb, aux_sym_3844.aux_eq_zero_lem_1398] at e
  linarith

end AuxNs4660

theorem aux_lem_13778 {aux_sym_7579 k q : ℕ} (h_step_36560 : k + 2 * aux_sym_7579 ≤ q) (A B : M.Sub (Fin (2 * aux_sym_7579))) :
    aux_sym_3844.aux_sym_6360 (polyDef_51 q aux_sym_7579 k A) - aux_sym_3844.aux_sym_6360 (polyDef_51 q aux_sym_7579 k A ⊓ polyDef_51 q aux_sym_7579 k B) =
      aux_sym_3844.aux_sym_6360 A - aux_sym_3844.aux_sym_6360 (A ⊓ B) := by
  set φ := polyMatrixCoeffDef_3 ((X : K[X]) ^ k) (2 * aux_sym_7579) q
  set T := (auxDef_6773 (0 : M.F) q).step ((k + 2 * aux_sym_7579 : ℕ) : ℝ)
  have hU : ∀ C : M.Sub (Fin (2 * aux_sym_7579)), C.map φ ≤ (⊤ : M.Sub (Fin (2 * aux_sym_7579))).map φ :=
    fun C => AuxStruct26.Sub.aux_lem_91 φ le_top
  have aux_sym_5181 := AuxNs4660.poly_eq_lem_49 (M := M) h_step_36560
  have e1 := AuxNs4660.aux_eq_lem_4902 (polyDef_51 q aux_sym_7579 k A) (polyDef_51 q aux_sym_7579 k B)
  have hsup : polyDef_51 q aux_sym_7579 k A ⊔ polyDef_51 q aux_sym_7579 k B = (A ⊔ B).map φ ⊔ T := by
    simp only [polyDef_51]
    rw [AuxStruct26.Sub.of_matrix_lem_4]
    rw [sup_sup_sup_comm, sup_idem]
  rw [hsup] at e1
  have e2 := AuxNs4660.of_poly_lem_101 (hU (A ⊔ B))
  have aux_sym_7858 : aux_sym_3844.aux_sym_6360 (polyDef_51 q aux_sym_7579 k B) = aux_sym_3844.aux_sym_6360 (B.map φ) + aux_sym_3844.aux_sym_6360 T := AuxNs4660.of_poly_lem_101 (hU B)
  have aux_sym_755 := AuxNs4660.aux_eq_lem_4902 A B
  rw [AuxNs777.eq_of_matrix_lem_640 aux_sym_5181] at e2 aux_sym_7858
  linarith

end aux_sym_10207.aux_sym_4778.AuxNs359.AuxNs1675
