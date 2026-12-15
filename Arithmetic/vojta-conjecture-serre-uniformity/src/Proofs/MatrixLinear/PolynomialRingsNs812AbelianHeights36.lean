module
public import Proofs.PolynomialRings.MatrixLinearNs2526DefsPolynomialRingsMem
public import Proofs.ArtinGalois.PolynomialRingsNs812MatrixLinearIff

@[expose] public section
namespace Arithmetic2.CompleteVarieties.PolynomialRingsNs812

private def abelianHeightsDef_36 {K : Type} [Field K] [CharZero K] (y : K) : Derivation ℚ K K →ₗ[K] K where
  toFun d := d y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem lin_indep_prop_lem_96 {K : Type} [Field K] [CharZero K] {ι : Type} [DecidableEq ι]
    {D : ι → Derivation ℚ K K} {x : ι → K} (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) :
    LinearIndependent K D := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h := congrArg (abelianHeightsDef_36 (x i)) hg
  rw [map_sum, map_zero, Finset.sum_eq_single i] at h
  · simpa [abelianHeightsDef_36, hD] using h
  · intro j _ hji
    simp [abelianHeightsDef_36, hD, hji]
  · intro h'
    exact absurd hi h'

theorem matrix_linear_eq_lem_10608 {K : Type} [Field K] [CharZero K] {n : ℕ} (b : Module.Basis (Fin n) K (Derivation ℚ K K))
    (hD : Arithmetic2.V.MatrixLinearNs2526.PolynomialRingsStruct130) (τ : Fin n → K) (hτ : AlgebraicIndependent ℚ τ) :
    IsTranscendenceBasis ℚ τ ∧
      ∃ deriv_sum_eq_of_coeff_lem : Module.Basis (Fin n) K (Derivation ℚ K K), ∀ a c, deriv_sum_eq_of_coeff_lem c (τ a) = if a = c then 1 else 0 := by
  classical
  have : Module.Finite K (Derivation ℚ K K) := Module.Finite.of_basis b
  have hrank : Module.finrank K (Derivation ℚ K K) = n := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  obtain ⟨T, hsub, hT⟩ := exists_isTranscendenceBasis_superset hτ.to_subtype_range
  obtain ⟨D, -, h_step_hyp_27566⟩ := hD K ⊥ T (↑) ((matrix_linear_iff_lem_1084 _).mpr hT)
  have matrixLinearDef_1242 : LinearIndependent K D := lin_indep_prop_lem_96 (x := (↑)) h_step_hyp_27566
  have hrange : Set.range τ = T := by
    refine hsub.antisymm fun t ht => ?_
    by_contra hnot
    let f : Option (Fin n) → T := fun o => o.elim ⟨t, ht⟩ fun i => ⟨τ i, hsub ⟨i, rfl⟩⟩
    have hf : Function.Injective f := by
      rintro (_ | i) (_ | j) hij <;> simp only [f, Option.elim, Subtype.mk.injEq] at hij
      · rfl
      · exact absurd ⟨j, hij.symm⟩ hnot
      · exact absurd ⟨i, hij⟩ hnot
      · rw [hτ.injective hij]
    have hle := (matrixLinearDef_1242.comp f hf).fintype_card_le_finrank
    rw [hrank, Fintype.card_option, Fintype.card_fin] at hle
    omega
  have h_step_hyp_60502 : IsTranscendenceBasis ℚ τ := by
    refine ⟨hτ, fun s hs h_mem_hyp_4058 => ?_⟩
    rw [hrange] at h_mem_hyp_4058 ⊢
    simpa using hT.2 s hs (by simpa using h_mem_hyp_4058)
  obtain ⟨E, -, hE⟩ := hD K ⊥ (Fin n) τ ((matrix_linear_iff_lem_1084 _).mpr h_step_hyp_60502)
  refine ⟨h_step_hyp_60502, basisOfLinearIndependentOfCardEqFinrank' E (lin_indep_prop_lem_96 hE)
    (by rw [Fintype.card_fin, hrank]), fun a c => ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank', hE]
  exact if_congr eq_comm rfl rfl

end Arithmetic2.CompleteVarieties.PolynomialRingsNs812
