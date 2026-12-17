module
public import Proofs.Galois.GaloisNumberFieldAlgHomEq29
public import Proofs.Galois.GaloisNumberFieldMatrixEq19
public import Proofs.Galois.GaloisNumberFieldMatrixEq23
public import Proofs.Matrix.MatrixSubmoduleAlgHom5

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs2043
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem alg_hom_card_lem (S T : h.W.M.Sub Unit) :
    aux_sym_3844.aux_sym_6360 ((h.e Unit S).aux_decl_828 (h.e Unit T)) =
      Fintype.card h.D * ∑ᶠ σ : L ≃ₐ[ℚ] L, aux_sym_3844.aux_sym_6360 (S ⊓ h.aux_sym_7594 σ Unit T) := by
  classical
  have aux_sym_5060 : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ)
      (A : h.A.M.Sub ι), (A.map t).map s = A.map (s * t) := by
    intro ι κ μ _ _ _ s t A
    apply Subtype.ext
    simp only [AuxStruct26.Sub.map, aux_eq_lem_2185, Submodule.map_comp]
  have aux_sym_3753 : ∀ {ι : Type} [Fintype ι] {_ : DecidableEq ι} (A : h.A.M.Sub ι),
      A.map (1 : Matrix ι ι ℚ) = A := by
    intro ι _ _ A
    apply Subtype.ext
    simp [AuxStruct26.Sub.map]
  have hmono : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) {A B : h.A.M.Sub ι}, A ≤ B →
      A.map t ≤ B.map t := fun _ _ _ hAB => Submodule.map_mono hAB
  have heq : ((h.e Unit S).aux_decl_828 (h.e Unit T)).map (AuxNs1786.aux_sym_153 h.b) =
      AuxStruct26.Sub.aux_decl_151 fun σ : L ≃ₐ[ℚ] L => h.e Unit (S ⊓ h.aux_sym_7594 σ Unit T) := by
    refine le_antisymm (AuxNs1786.alg_hom_le_lem_16 h S T) ?_
    calc (AuxStruct26.Sub.aux_decl_151 fun σ : L ≃ₐ[ℚ] L => h.e Unit (S ⊓ h.aux_sym_7594 σ Unit T))
        = ((AuxStruct26.Sub.aux_decl_151 fun σ : L ≃ₐ[ℚ] L => h.e Unit (S ⊓ h.aux_sym_7594 σ Unit T)).map
            (AuxNs1786.matrixAlgHomDef h.b)).map (AuxNs1786.aux_sym_153 h.b) := by
          rw [aux_sym_5060, AuxNs1786.aux_eq_lem_14864, aux_sym_3753]
      _ ≤ _ := hmono _ (AuxNs1786.alg_hom_le_lem_25 h S T)
  rw [← AuxNs6263.eq_of_matrix_lem_642 (AuxNs1786.aux_eq_lem_8327 h.b) ((h.e Unit S).aux_decl_828 (h.e Unit T)), heq,
    aux_sym_3844.sum_eq_lem_443, finsum_eq_sum_of_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => h.card_fld_10 _

end aux_sym_9833.Field.AuxNs2043
