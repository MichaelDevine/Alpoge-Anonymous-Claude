module
public import Proofs.AbelianHeights.MvpolyPoly1234

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

private lemma polynomial_rings_ne_zero_of_mvpoly_poly_lem_30 (hθ : IsMatrixExistsPred62) {g M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) {L : Type} [Field L] {i : L →+* ℂ}
    {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F}
    (hρ : IsMvpolyPolyPropPred40 L i τ M F ρ) (d : CoreArithmeticNs3768 g M) : ρ (X d) ≠ 0 := by
  intro h
  have hmem : X d ∈ mvpolyPolyIdealDef_176 L i τ M := hρ ▸ RingHom.mem_ker.mpr h
  obtain ⟨z, hz⟩ := hθ g M τ hτ d
  have witt_subspace_eq_zero_lem_174 := RingHom.mem_ker.mp hmem
  rw [eval₂Hom_X'] at witt_subspace_eq_zero_lem_174
  exact hz (congrFun witt_subspace_eq_zero_lem_174 z)

theorem polynomial_rings_eq_lem_3950 : IsAbelianHeightsEqPred82 := by
  intro hθ g M hM τ hτ L _ i F _ _ ρ hρ c h
  have zmodDef_48 := congrArg Subtype.val h
  change ρ (X c) / ρ (X (IsMatrixLinearLtPred38 hM)) = 0 at zmodDef_48
  rcases div_eq_zero_iff.mp zmodDef_48 with hc | h0
  · exact polynomial_rings_ne_zero_of_mvpoly_poly_lem_30 hθ hτ hρ c hc
  · exact polynomial_rings_ne_zero_of_mvpoly_poly_lem_30 hθ hτ hρ _ h0

end Arithmetic2.AbelianHeights
