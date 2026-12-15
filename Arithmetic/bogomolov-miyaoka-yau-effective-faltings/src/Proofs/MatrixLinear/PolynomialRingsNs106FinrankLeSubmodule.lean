import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

private theorem finrank_le_of_submodule_lem_36 {k M N : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (W : Submodule k M) [FiniteDimensional k W] (f : M →ₗ[k] N) (T : Submodule k N)
    [FiniteDimensional k T] (h : W.map f ≤ T) :
    finrank k W ≤ finrank k ↥(W ⊓ LinearMap.ker f) + finrank k T := by
  have h1 := (f.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h1
  have h2 : finrank k ↥(W ⊓ LinearMap.ker f) = finrank k ↥((LinearMap.ker f).comap W.subtype) := by
    rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  have h3 := Submodule.finrank_mono h
  omega

theorem matrix_linear_le_lem_1594 : IsMatrixLinearEqPred1262 := by
  intro cl hI h_step_hyp_26490 k F _ _ _ _ X j E hj hE
  have hg : 2 ≤ genus k F := by nlinarith [hj, Nat.zero_le (j ^ 2)]
  have h_lt_hyp_1028 : (2 : ℤ) ≤ genus k F := by exact_mod_cast hg
  have : FiniteDimensional k (matrixDef_200 k E) := cl.val_fld_3990 k F E
  have hLE := cl.val_fld_3828 k F E (by omega)
  obtain ⟨h_eq_hyp_522, h_eq_hyp_2454⟩ := (hI k F F (matrixDef_200 k E)).2 (matrixDef_200 k E)
  have : FiniteDimensional k (box (matrixDef_200 k E) (matrixDef_200 k E)) := h_eq_hyp_2454 inferInstance inferInstance
  have hT : ∀ m : ℕ, (finrank k (matrixDef_200 k (E + E + (m : ℤ) • X.K)) : ℤ) =
      7 * (genus k F : ℤ) - 7 + m * (2 * genus k F - 2) := by
    intro m
    have hd : (E + E + (m : ℤ) • X.K).deg_ne_lem = 8 * (genus k F : ℤ) - 8 + m * (2 * genus k F - 2) := by
      rw [witt_subspace_le_lem_1044, witt_subspace_le_lem_1044, matrix_linear_eq_lem_10116, cl.val_fld_2456 k F X, hE]
      ring
    rw [cl.val_fld_3828 k F _ (by
      rw [hd]
      nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℤ) ≤ m) (by linarith : (0 : ℤ) ≤ 2 * genus k F - 2)]), hd]
    ring
  have key : ∀ m : ℕ, ((genus k F : ℤ) - 1) * (9 * genus k F - 9 - (m : ℤ) ^ 2 - 6 * m) ≤
      finrank k ↥(box (matrixDef_200 k E) (matrixDef_200 k E) ⊓ matrix_det_eq_lem_252 X.D m) := by
    intro m
    induction m with
    | zero =>
      rw [polynomial_rings_le_of_mvpoly_poly_lem_182, inf_top_eq, h_eq_hyp_522]
      push_cast
      rw [hLE, hE]
      exact le_of_eq (by ring)
    | succ m ih =>
      have hsucc : box (matrixDef_200 k E) (matrixDef_200 k E) ⊓ matrix_det_eq_lem_252 X.D (m + 1) =
          (box (matrixDef_200 k E) (matrixDef_200 k E) ⊓ matrix_det_eq_lem_252 X.D m) ⊓ LinearMap.ker (artinGaloisDef_1108 X.D m) := by
        rw [submodule_le_lem_148, inf_assoc]
      have mvpoly_poly_coeff_eq_lem_106 : (box (matrixDef_200 k E) (matrixDef_200 k E) ⊓ matrix_det_eq_lem_252 X.D m).map (artinGaloisDef_1108 X.D m) ≤ matrixDef_200 k (E + E + (m : ℤ) • X.K) := by
        rintro _ ⟨s, hs, rfl⟩
        exact (h_step_hyp_26490 k F X m s hs.2).2 E E hs.1
      have : FiniteDimensional k (matrixDef_200 k (E + E + (m : ℤ) • X.K)) := cl.val_fld_3990 k F _
      have hst := finrank_le_of_submodule_lem_36 (box (matrixDef_200 k E) (matrixDef_200 k E) ⊓ matrix_det_eq_lem_252 X.D m) (artinGaloisDef_1108 X.D m) _ mvpoly_poly_coeff_eq_lem_106
      rw [← hsucc] at hst
      have hst' : (finrank k ↥(box (matrixDef_200 k E) (matrixDef_200 k E) ⊓ matrix_det_eq_lem_252 X.D m) : ℤ) ≤
          finrank k ↥(box (matrixDef_200 k E) (matrixDef_200 k E) ⊓ matrix_det_eq_lem_252 X.D (m + 1)) + finrank k (matrixDef_200 k (E + E + (m : ℤ) • X.K)) := by
        exact_mod_cast hst
      have hTm := hT m
      have e : ((genus k F : ℤ) - 1) * (9 * genus k F - 9 - ((m : ℤ) + 1) ^ 2 - 6 * ((m : ℤ) + 1)) =
          ((genus k F : ℤ) - 1) * (9 * genus k F - 9 - (m : ℤ) ^ 2 - 6 * m) -
            (7 * (genus k F : ℤ) - 7 + m * (2 * genus k F - 2)) := by ring
      push_cast
      linarith
  have hpos := key j
  have hj' : (j : ℤ) ^ 2 + 6 * j + 9 < 9 * genus k F := by exact_mod_cast hj
  have h1 : (0 : ℤ) < ((genus k F : ℤ) - 1) * (9 * genus k F - 9 - (j : ℤ) ^ 2 - 6 * j) :=
    mul_pos (by linarith) (by linarith)
  have hlt : 0 < finrank k ↥(box (matrixDef_200 k E) (matrixDef_200 k E) ⊓ matrix_det_eq_lem_252 X.D j) := by exact_mod_cast h1.trans_le hpos
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := box (matrixDef_200 k E) (matrixDef_200 k E) ⊓ matrix_det_eq_lem_252 X.D j) (fun h => by
    rw [h, finrank_bot] at hlt
    exact lt_irrefl 0 hlt)
  exact ⟨s, hs, hs0⟩

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
