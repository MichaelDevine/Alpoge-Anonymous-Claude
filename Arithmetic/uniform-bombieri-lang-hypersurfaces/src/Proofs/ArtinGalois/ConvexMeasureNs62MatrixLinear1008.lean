module
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsEqPart4

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open Corollaries AbcStatement NumberField Module Matrix
open scoped MatrixGroups Classical

private noncomputable def matrixLinearDef_1008 {F : Type} [Field F] {W : WeierstrassCurve F} :
    SchemesCurvesStruct92 W → AlgebraicClosure F
  | .zero => 0
  | .some x _ _ => x

private noncomputable def matrixLinearDef_378 {F : Type} [Field F] {W : WeierstrassCurve F} :
    SchemesCurvesStruct92 W → AlgebraicClosure F
  | .zero => 0
  | .some _ y _ => y

private theorem artin_galois_eq_lem_2030 {F : Type} [Field F] {W : WeierstrassCurve F}
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : SchemesCurvesStruct92 W)
    (hx : σ (matrixLinearDef_1008 P) = matrixLinearDef_1008 P) (hy : σ (matrixLinearDef_378 P) = matrixLinearDef_378 P) : schemesCurvesDef_452 W σ P = P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · simp only [matrixLinearDef_1008, matrixLinearDef_378] at hx hy
    simp only [schemesCurvesDef_452, WeierstrassCurve.Affine.Point.map_some]
    exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨hx, hy⟩

theorem artin_galois_le_of_prime_zmod_lem_4 {F : Type} [Field F] {p : ℕ} [Fact p.Prime]
    {W : WeierstrassCurve F} {e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W} (he : IsInjZmodEqZeroPred W p e) :
    ∃ E : IntermediateField F (AlgebraicClosure F), FiniteDimensional F E ∧
      E.fixingSubgroup ≤ (matrixZmodDef_40 he).ker := by
  set S : Set (AlgebraicClosure F) :=
    Set.range (fun v => matrixLinearDef_1008 (e v)) ∪ Set.range (fun v => matrixLinearDef_378 (e v))
  have hS : Finite S := ((Set.finite_range _).union (Set.finite_range _)).to_subtype
  refine ⟨IntermediateField.adjoin F S,
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, ?_⟩
  intro σ hσ
  have hfix : ∀ x ∈ S, σ x = x := fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ x (IntermediateField.subset_adjoin F S hx)
  have matrix_linear_exists_lem_288 : ∀ v, schemesCurvesDef_452 W σ (e v) = e v := fun v =>
    artin_galois_eq_lem_2030 σ (e v) (hfix _ (Or.inl ⟨v, rfl⟩)) (hfix _ (Or.inr ⟨v, rfl⟩))
  have h1 : matrixZmodDef_40 he σ = 1 := abelian_heights_eq_of_matrix_zmod_lem_16 he fun v => by simpa using matrix_linear_exists_lem_288 v
  exact h1

end Corollaries.ConvexMeasureNs62
