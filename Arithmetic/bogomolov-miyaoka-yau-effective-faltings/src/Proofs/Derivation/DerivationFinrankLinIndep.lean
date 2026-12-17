module
public import Proofs.IntermediateField.IntermediateFieldValuationDerivation21
public import Proofs.IntermediateField.IntermediateFieldRingHomIff

@[expose] public section
namespace aux_sym_5167.AuxNs416.AuxNs2554

private def aux_sym_636 {K : Type} [Field K] [CharZero K] (y : K) : Derivation ℚ K K →ₗ[K] K where
  toFun d := d y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem lin_indep_lem_67 {K : Type} [Field K] [CharZero K] {ι : Type} [DecidableEq ι]
    {D : ι → Derivation ℚ K K} {x : ι → K} (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) :
    LinearIndependent K D := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h := congrArg (aux_sym_636 (x i)) hg
  rw [map_sum, map_zero, Finset.sum_eq_single i] at h
  · simpa [aux_sym_636, hD] using h
  · intro j _ hji
    simp [aux_sym_636, hD, hji]
  · intro h'
    exact absurd hi h'

theorem derivation_eq_lem_29 {K : Type} [Field K] [CharZero K] {n : ℕ} (b : Module.Basis (Fin n) K (Derivation ℚ K K))
    (hD : aux_sym_5167.V.AuxNs5957.intermediateFieldDerivationDef_9) (τ : Fin n → K) (hτ : AlgebraicIndependent ℚ τ) :
    IsTranscendenceBasis ℚ τ ∧
      ∃ aux_sym_1508 : Module.Basis (Fin n) K (Derivation ℚ K K), ∀ a c, aux_sym_1508 c (τ a) = if a = c then 1 else 0 := by
  classical
  have : Module.Finite K (Derivation ℚ K K) := Module.Finite.of_basis b
  have hrank : Module.finrank K (Derivation ℚ K K) = n := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  obtain ⟨T, hsub, hT⟩ := exists_isTranscendenceBasis_superset hτ.to_subtype_range
  obtain ⟨D, -, h_step_24382⟩ := hD K ⊥ T (↑) ((intermediate_field_iff_lem_6 _).mpr hT)
  have aux_sym_8385 : LinearIndependent K D := lin_indep_lem_67 (x := (↑)) h_step_24382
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
    have hle := (aux_sym_8385.comp f hf).fintype_card_le_finrank
    rw [hrank, Fintype.card_option, Fintype.card_fin] at hle
    omega
  have h_step_53543 : IsTranscendenceBasis ℚ τ := by
    refine ⟨hτ, fun s hs h_step_52148 => ?_⟩
    rw [hrange] at h_step_52148 ⊢
    simpa using hT.2 s hs (by simpa using h_step_52148)
  obtain ⟨E, -, hE⟩ := hD K ⊥ (Fin n) τ ((intermediate_field_iff_lem_6 _).mpr h_step_53543)
  refine ⟨h_step_53543, basisOfLinearIndependentOfCardEqFinrank' E (lin_indep_lem_67 hE)
    (by rw [Fintype.card_fin, hrank]), fun a c => ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank', hE]
  exact if_congr eq_comm rfl rfl

end aux_sym_5167.AuxNs416.AuxNs2554
