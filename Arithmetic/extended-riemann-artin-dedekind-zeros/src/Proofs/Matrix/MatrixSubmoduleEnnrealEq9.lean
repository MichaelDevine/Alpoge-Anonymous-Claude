module

public import Proofs.Measure.MeasureMatrixTendsto17
public import Proofs.Matrix.MatrixSubmoduleRingHom6

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u
open AuxStruct26 AuxStruct26.Sub

namespace aux_sym_3844
variable {R : Type} [CommRing R] {M : aux_sym_3844.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem aux_eq_lem_7229 (e : κ ≃ ι) (X : M.Sub κ) : aux_sym_6360 (M := M) (X.aux_sym_254 (aux_sym_10991 R e)) = aux_sym_6360 X := by
  have hbot : AuxStruct26.Sub.aux_sym_254 (M := M.toAuxStruct26) (aux_sym_10991 R e) (⊥ : M.Sub κ) = ⊥ := by
    ext x
    simp only [aux_iff_lem_777, aux_eq_lem_65, Submodule.mem_bot]
    refine ⟨fun hx => funext fun i => ?_, fun hx => by subst hx; rfl⟩
    simpa using congrFun hx (e.symm i)
  have htop : AuxStruct26.Sub.map (M := M.toAuxStruct26) (aux_sym_10991 R e) (⊤ : M.Sub ι) = ⊤ := by
    ext y
    simp only [aux_iff_lem_1537, aux_eq_lem_252, Submodule.mem_top, true_and, iff_true]
    exact ⟨y ∘ e.symm, by ext; simp⟩
  rw [eq_of_matrix_lem_354 (aux_sym_10991 R e), aux_eq_lem_36, htop, top_inf_eq, hbot, inf_bot_eq, aux_eq_zero_lem_1398, add_zero]

omit [Fintype κ] in
theorem i_inf_iff_lem_3 [Finite κ] {S : κ → M.Sub ι} {y} :
    y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  have := Fintype.ofFinite κ
  rw [← Finset.inf_univ_eq_iInf]
  exact iff_of_finset_lem_65.trans (by simp)

theorem eq_of_matrix_lem_640 {t : Matrix κ ι R} (h : AuxStruct26.Sub.aux_sym_254 (M := M.toAuxStruct26) t ⊥ = ⊥)
    (A : M.Sub ι) : aux_sym_6360 (M := M) (A.map t) = aux_sym_6360 A := by
  rw [eq_of_matrix_lem_354 t A, h, inf_bot_eq, aux_eq_zero_lem_1398, add_zero]

end aux_sym_3844
end aux_sym_4249
