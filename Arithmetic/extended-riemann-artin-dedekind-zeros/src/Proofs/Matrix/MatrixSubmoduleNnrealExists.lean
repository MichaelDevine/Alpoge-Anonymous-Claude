module

public import Proofs.Polynomial.PolyMatrixDet50
public import Proofs.Polynomial.PolySubmoduleFinsetIff3

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_1256 AuxNs4795

theorem matrix_sum_exists_lem {A : aux_sym_279} {k : ℕ} (hk : 1 ≤ k) (E : aux_sym_279.AuxNs3693 A k) (h₀ : E.aux_sym_10349 (0, 1)) {s : Fin k → ℕ}
    {W : ℤ → A.M.Sub Unit} (hW : AuxNs5809 E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    ∃ aux_sym_1905 : Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) ℤ, Function.Injective aux_sym_1905.mulVec ∧
      matrixDef_16 (aux_sym_9362 ℚ aux_sym_1905) ((2 * E.H) ^ (e + ∑ v, s v - 1)) ∧
      aux_sym_279.aux_sym_4418 aux_sym_1905 (aux_sym_279.aux_decl_764 (iInfDef_7 E s n e)
        (aux_sym_10033.aux_sym_3244 fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2))) =
        iInfDef_7 E s (n + 1) (e + ∑ v, s v) := by
  exact ⟨matrixCoeffSumDef E s e, matrix_injective_of_sum_lem E h₀ he, sum_lem_38 E hk he, sum_lem_258 E h₀ hW n he⟩

theorem sum_lem_49 {A : aux_sym_279} {k : ℕ} (E : aux_sym_279.AuxNs3693 A k) (h₀ : E.aux_sym_10349 (0, 1)) {s : Fin k → ℕ}
    {W : ℤ → A.M.Sub Unit} (hW : AuxNs5809 E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    AuxStruct26.Sub.map (aux_sym_10033.aux_sym_8762 ((0 : ℚ), (1 : ℚ)) (e + ∑ v, s v)) (iInfDef_7 E s (n + 1) (e + ∑ v, s v)) =
      AuxStruct26.Sub.map (aux_sym_10033.aux_sym_8762 ((0 : ℚ), (1 : ℚ)) e) (iInfDef_7 E s n e) := by
  have he0 : 0 < e := by omega
  have aux_sym_6804 : 0 < e + ∑ v, s v := by omega
  have hc := coeff_ne_zero_lem_3 E h₀ (s := s)
  apply le_antisymm
  · rw [← sum_lem_258 E h₀ hW n he, aux_sym_279.aux_sym_4418, AuxStruct26.Sub.aux_eq_lem_195, AuxStruct26.Sub.iff_of_matrix_lem_7, AuxStruct26.Sub.aux_iff_lem_16]
    intro z hz
    rw [AuxStruct26.Sub.aux_iff_lem_1132] at hz
    rw [AuxStruct26.Sub.iff_of_matrix_lem, aux_sym_10662, sum_lem_245, map_add, map_sum]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun p _ => ?_)
    · rw [aux_eq_lem_3071 aux_sym_6804, coeff_eq_of_poly_lem_72 _ he0 aux_sym_6804]
      refine AuxStruct26.Sub.aux_sym_206.2 ⟨(polyProdDef_13 E s).coeff 0 • (fun j => z (Sum.inl j)),
        Submodule.smul_mem _ _ hz.1, ?_⟩
      rw [map_smul, aux_eq_lem_3071 he0]
      funext u
      simp
    · have hy := aux_mem_lem_1798 E hW n p ((aux_sym_10033.aux_iff_lem_857 _ _).1 hz.2 p)
      have hm := Submodule.smul_mem _ ((auxDef_6335 s e (auxDef_5831 E) p).coeff 0) (AuxStruct26.Sub.aux_iff_lem_16.1 (le_of_sum_lem_15 E h₀ hW n he) hy)
      rw [aux_eq_lem_3071 aux_sym_6804]
      convert hm using 1
      funext u
      simp [polyCoeffDef_4]
  · rw [AuxStruct26.Sub.iff_of_matrix_lem_7, AuxStruct26.Sub.aux_iff_lem_16]
    intro x hx
    rw [AuxStruct26.Sub.iff_of_matrix_lem]
    have h1 := hx
    rw [← sum_lem_180 E s n e] at h1
    refine AuxStruct26.Sub.aux_sym_206.2 ⟨((polyProdDef_13 E s).coeff 0)⁻¹ • aux_sym_47 A.M.W (aux_sym_10033.polyMatrixCoeffDef_3 (polyProdDef_13 E s) e (e + ∑ v, s v)) x,
      Submodule.smul_mem _ _ (AuxStruct26.Sub.iff_of_matrix_lem.1 h1), ?_⟩
    rw [map_smul, aux_eq_lem_3071 aux_sym_6804, aux_eq_lem_3071 he0, coeff_eq_of_poly_lem_72 _ he0 aux_sym_6804]
    funext u
    simp [smul_smul, inv_mul_cancel₀ hc]

end aux_sym_9833
