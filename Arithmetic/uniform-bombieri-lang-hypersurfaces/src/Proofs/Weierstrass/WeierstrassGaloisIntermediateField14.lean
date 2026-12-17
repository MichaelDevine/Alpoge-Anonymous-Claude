module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixEqZero

@[expose] public section

namespace AuxNs3019.AuxNs273

open AuxNs3019 aux_sym_4157 NumberField Module Matrix
open scoped MatrixGroups Classical

private noncomputable def aux_sym_6969 {F : Type} [Field F] {W : WeierstrassCurve F} :
    auxDef_4766 W → AlgebraicClosure F
  | .zero => 0
  | .some x _ _ => x

private noncomputable def auxDef_3203 {F : Type} [Field F] {W : WeierstrassCurve F} :
    auxDef_4766 W → AlgebraicClosure F
  | .zero => 0
  | .some _ y _ => y

private theorem eq_of_weierstrass_alg_hom_lem_5 {F : Type} [Field F] {W : WeierstrassCurve F}
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : auxDef_4766 W)
    (hx : σ (aux_sym_6969 P) = aux_sym_6969 P) (hy : σ (auxDef_3203 P) = auxDef_3203 P) : aux_sym_5431 W σ P = P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · simp only [aux_sym_6969, auxDef_3203] at hx hy
    simp only [aux_sym_5431, WeierstrassCurve.Affine.Point.map_some]
    exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨hx, hy⟩

theorem galois_intermediate_field_le_of_weierstrass_lem {F : Type} [Field F] {p : ℕ} [Fact p.Prime]
    {W : WeierstrassCurve F} {e : (Fin 2 → ZMod p) →+ auxDef_4766 W} (he : weierstrassZmodDef_3 W p e) :
    ∃ E : IntermediateField F (AlgebraicClosure F), FiniteDimensional F E ∧
      E.fixingSubgroup ≤ (aux_sym_10531 he).ker := by
  set S : Set (AlgebraicClosure F) :=
    Set.range (fun v => aux_sym_6969 (e v)) ∪ Set.range (fun v => auxDef_3203 (e v))
  have hS : Finite S := ((Set.finite_range _).union (Set.finite_range _)).to_subtype
  refine ⟨IntermediateField.adjoin F S,
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, ?_⟩
  intro σ hσ
  have hfix : ∀ x ∈ S, σ x = x := fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ x (IntermediateField.subset_adjoin F S hx)
  have aux_sym_2202 : ∀ v, aux_sym_5431 W σ (e v) = e v := fun v =>
    eq_of_weierstrass_alg_hom_lem_5 σ (e v) (hfix _ (Or.inl ⟨v, rfl⟩)) (hfix _ (Or.inr ⟨v, rfl⟩))
  have h1 : aux_sym_10531 he σ = 1 := eq_of_matrix_alg_hom_lem_6 he fun v => by simpa using aux_sym_2202 v
  exact h1

end AuxNs3019.AuxNs273
