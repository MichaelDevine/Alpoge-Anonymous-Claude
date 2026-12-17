module
public import Proofs.NumberField.NumberFieldKaehlerMvpoly

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

private lemma ne_zero_of_mvpoly_matrix_lem_4 (hθ : matrixComplexDef_61) {g M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) {L : Type} [Field L] {i : L →+* ℂ}
    {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F}
    (hρ : mvpolyMatrixRingHomDef_8 L i τ M F ρ) (d : aux_sym_10374 g M) : ρ (X d) ≠ 0 := by
  intro h
  have hmem : X d ∈ mvpolyMatrixIdealDef_10 L i τ M := hρ ▸ RingHom.mem_ker.mpr h
  obtain ⟨z, hz⟩ := hθ g M τ hτ d
  have aux_sym_6647 := RingHom.mem_ker.mp hmem
  rw [eval₂Hom_X'] at aux_sym_6647
  exact hz (congrFun aux_sym_6647 z)

theorem aux_lem_17800 : auxDef_1127 := by
  intro hθ g M hM τ hτ L _ i F _ _ ρ hρ c h
  have aux_sym_1515 := congrArg Subtype.val h
  change ρ (X c) / ρ (X (aux_sym_5276 hM)) = 0 at aux_sym_1515
  rcases div_eq_zero_iff.mp aux_sym_1515 with hc | h0
  · exact ne_zero_of_mvpoly_matrix_lem_4 hθ hτ hρ c hc
  · exact ne_zero_of_mvpoly_matrix_lem_4 hθ hτ hρ _ h0

end aux_sym_5167.aux_sym_6953
