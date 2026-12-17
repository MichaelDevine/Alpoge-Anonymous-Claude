module

public import Proofs.Measure.MeasureMatrixTendsto9
public import Proofs.Matrix.MatrixLinearMapRingHom11

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u
open AuxStruct26 AuxStruct26.Sub

namespace aux_sym_3844
variable {R : Type} [CommRing R] {M : aux_sym_3844.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem aux_eq_lem_7229 (e : κ ≃ ι) (X : M.Sub κ) : aux_sym_6360 (M := M) (X.aux_sym_254 (aux_sym_10991 R e)) = aux_sym_6360 X := by
  rw [eq_of_matrix_lem_354 (aux_sym_10991 R e)]
  have h₁ : (X.aux_sym_254 (aux_sym_10991 R e)).map (aux_sym_10991 R e) = X := aux_eq_lem_16641 fun y => by
    simp only [aux_iff_lem_1537, aux_iff_lem_777]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hy => ⟨y ∘ e.symm, by simpa [Function.comp_assoc] using hy,
      by simp [Function.comp_assoc]⟩⟩
  have h₂ : X.aux_sym_254 (aux_sym_10991 R e) ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_10991 R e) ⊥ = ⊥ := bot_unique fun x hx => aux_sym_334.2 <| by
    have : x ∘ e = 0 := aux_sym_334.1 (aux_iff_lem_777.1 hx.2)
    funext i
    simpa using congrFun this (e.symm i)
  rw [h₁, h₂, aux_eq_zero_lem_1398, add_zero]

omit [Fintype κ] in
theorem i_inf_iff_lem_3 [Finite κ] {S : κ → M.Sub ι} {y} : y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  refine ⟨fun h j => (iInf_le S j : (⨅ j, S j) ≤ S j) h, fun h => ?_⟩
  have := Fintype.ofFinite κ
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (p := fun T : M.Sub ι => y ∈ T.1) trivial (fun _ h _ h' => ⟨h, h'⟩) fun j _ => h j

theorem eq_of_matrix_lem_640 {t : Matrix κ ι R} (h : AuxStruct26.Sub.aux_sym_254 (M := M.toAuxStruct26) t ⊥ = ⊥) (A : M.Sub ι) :
    aux_sym_6360 (M := M) (A.map t) = aux_sym_6360 A := by
  rw [eq_of_matrix_lem_354 t A, h, inf_bot_eq, aux_eq_zero_lem_1398, add_zero]

end aux_sym_3844
end aux_sym_4249
