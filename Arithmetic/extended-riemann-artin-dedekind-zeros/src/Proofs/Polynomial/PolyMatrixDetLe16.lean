module
public import Proofs.Polynomial.PolyMatrix4
public import Proofs.Polynomial.PolyMatrixDetIff7
public import Proofs.Measure.MeasureIntegrableIntegralEq46
public import Proofs.Measure.MeasureFilterDist26

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs359.AuxNs1675.PolyMatrixNs7

open aux_sym_4249 aux_sym_4249.aux_sym_10033 Matrix Polynomial

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem aux_le_lem_2296 (n q : ℕ) :
    (⊥ : M.Sub (Fin n)).aux_sym_254 (trunc K n q) ≤ (auxDef_6773 (0 : M.F) q).step (n : ℝ) := by
  rw [AuxStruct26.Sub.aux_iff_lem_16]
  intro x hx
  rw [AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.aux_eq_lem_65, Submodule.mem_bot] at hx
  rw [aux_eq_lem_14953, aux_iff_lem_857]
  intro j
  rw [aux_sym_6440.aux_sym_8603]
  by_cases hj : (n : ℝ) - ((j : ℕ) : ℝ) ≤ 0
  · rw [if_pos hj, AuxStruct26.Sub.aux_eq_lem_252]
    exact Submodule.mem_top
  · rw [if_neg hj, AuxStruct26.Sub.aux_eq_lem_65, Submodule.mem_bot]
    have hjn : (j : ℕ) < n := by
      push_neg at hj
      exact_mod_cast (by linarith : ((j : ℕ) : ℝ) < n)
    have h := congrFun hx ⟨j, hjn⟩
    rw [aux_sym_9294] at h
    simp only [trunc, Fin.val_mk, Fin.val_inj, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Pi.zero_apply] at h
    funext u
    simp [h]

theorem poly_le_of_matrix_det_lem (𝔟 : AuxNs4727 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {i n q : ℕ}
    (aux_sym_7472 : i ≤ n) (hnq : n ≤ q) :
    (𝔟.aux_sym_3864 g i).map (polyMatrixCoeffDef_3 ((X : K[X]) ^ (n - i)) i q) ≤ 𝔟.aux_sym_3864 g q ⊔ (auxDef_6773 (0 : M.F) q).step (n : ℝ) := by
  rw [AuxNs777.aux_sym_2515 𝔟 hg, AuxNs777.aux_sym_2515 𝔟 hg]
  have h1 : (AuxNs777.aux_decl_631 (AuxNs777.aux_sym_7565 𝔟 hg) i).map (polyMatrixCoeffDef_3 ((X : K[X]) ^ (n - i)) i n) ≤
      AuxNs777.aux_decl_631 (AuxNs777.aux_sym_7565 𝔟 hg) n := by
    have h := AuxNs777.le_of_poly_lem_25 (AuxNs777.aux_sym_7565 𝔟 hg) (1 : K[X]) (i := n - i) (q := i) (n := n)
      (by omega)
    rwa [one_mul] at h
  have h2 : trunc K n q * polyMatrixCoeffDef_3 ((X : K[X]) ^ (n - i)) i q = polyMatrixCoeffDef_3 ((X : K[X]) ^ (n - i)) i n :=
    AuxNs777.eq_of_poly_lem_50 (by rw [natDegree_X_pow]; omega) n
  have h3 : ((AuxNs777.aux_decl_631 (AuxNs777.aux_sym_7565 𝔟 hg) i).map (polyMatrixCoeffDef_3 ((X : K[X]) ^ (n - i)) i q)).map
      (trunc K n q) ≤ (AuxNs777.aux_decl_631 (AuxNs777.aux_sym_7565 𝔟 hg) q).map (trunc K n q) := by
    rw [AuxStruct26.Sub.aux_eq_lem_195, h2, AuxNs777.aux_eq_lem_16079 _ hnq]
    exact h1
  rw [AuxStruct26.Sub.iff_of_matrix_lem_7, AuxStruct26.Sub.aux_eq_lem_126] at h3
  exact h3.trans (sup_le_sup_left (aux_le_lem_2296 n q) _)

end aux_sym_10207.aux_sym_4778.AuxNs359.AuxNs1675.PolyMatrixNs7
