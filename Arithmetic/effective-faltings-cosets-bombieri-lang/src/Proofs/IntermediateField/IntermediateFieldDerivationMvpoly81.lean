module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace35
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq32

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs3816.AuxNs100
open Module MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem aux_sym_6781 {τ L : Type} [Field L] [CharZero L] {y : τ → L}
    (hy : AlgebraicIndependent ℚ y) {g : ℕ} {x : L} (hx : aux_sym_9536 g y x) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, hH, -, h_step_8519⟩ := hx
  have hn : ¬AlgebraicIndependent ℚ fun o : Option τ => o.elim x y := by
    intro h
    refine hH (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int ?_)
    rw [map_zero]
    refine algebraicIndependent_iff.1 h _ ?_
    rw [MvPolynomial.aeval_map_algebraMap]
    exact h_step_8519
  rw [hy.option_iff_transcendental] at hn
  exact IntermediateField.isAlgebraic_adjoin_iff.2 (not_not.1 hn)

private theorem eq_zero_of_derivation_lem_4 {τ L M : Type} [Field L] [CharZero L] [Field M] [CharZero M] [Algebra L M] {y : τ → L}
    (hy : AlgebraicIndependent ℚ y) (D : Derivation ℚ L M) (hD : ∀ i, D (y i) = 0) {g : ℕ} {x : L}
    (hx : aux_sym_9536 g y x) : D x = 0 :=
  IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 D (by rintro _ ⟨i, rfl⟩; exact hD i) (aux_sym_6781 hy hx)

variable {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs3590 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.AuxNs1344 o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))} {g : ℕ}

theorem card_eq_lem_88 (hΦ : Φ.AuxNs3915 g c U T) : Φ.n = T.card := by
  classical
  obtain ⟨hgen, -, -, -, aux_sym_6589, hc, hξ⟩ := hΦ
  have hinj : ∀ D : Derivation k K K, (∀ t : T, D (ξ t) = 0) → D = 0 := by
    intro D hD
    have h_step_13483 : ∀ l, D (ξ l) = 0 := fun l =>
      eq_zero_of_derivation_lem_4 (M := K) aux_sym_6589 (D.restrictScalars ℚ) (by
        rintro (j | t)
        · exact D.map_algebraMap (c j)
        · exact hD t) (hξ l).1
    ext x
    have hx : x ∈ IntermediateField.adjoin k (Set.range ξ) := Φ.adjoin ▸ IntermediateField.mem_top
    exact IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 D (by rintro _ ⟨l, rfl⟩; exact h_step_13483 l)
      (isAlgebraic_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin k (Set.range ξ)))
  have h_step_35907 : ∀ t : T, ∃ D : Derivation k K K, ∀ s : T, D (ξ s) = if s = t then 1 else 0 := by
    intro t
    obtain ⟨δ, hδ⟩ := IntermediateFieldDerivationNs38.derivation_eq_lem (E := ℚ) (C := K) (K := K) aux_sym_6589
      fun a => if a = Sum.inr t then 1 else 0
    have hU : ∀ j : U, (δ.compAlgebraMap k) (c j) = 0 := fun j => by
      simpa [finsetDef_443, Derivation.compAlgebraMap_apply] using hδ (Sum.inl j)
    have hcU : AlgebraicIndependent ℚ fun j : U => c j :=
      AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ k K) (aux_sym_6589.comp Sum.inl Sum.inl_injective)
    have aux_sym_3246 : ∀ j, (δ.compAlgebraMap k) (c j) = 0 := fun j => eq_zero_of_derivation_lem_4 (M := K) hcU _ hU (hc j)
    obtain ⟨D, hD⟩ := IntermediateFieldDerivationNs38.aux_lem_5192 (E := ℚ) (C := k) (K := K) δ fun f => by
      have hf : f ∈ gen c := hgen ▸ IntermediateField.mem_top
      simpa [Derivation.compAlgebraMap_apply] using IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14
        (δ.compAlgebraMap k) (by rintro _ ⟨j, rfl⟩; exact aux_sym_3246 j) (isAlgebraic_algebraMap (⟨f, hf⟩ : gen c))
    refine ⟨D, fun s => ?_⟩
    rw [hD]
    simpa [finsetDef_443] using hδ (Sum.inr s)
  choose δ hδ using h_step_35907
  let φ : Derivation k K K →ₗ[K] (T → K) :=
    { toFun := fun D t => D (ξ t)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφ : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun D hD => hinj D fun t => congrFun hD t
  have hli : LinearIndependent K δ := by
    rw [Fintype.linearIndependent_iff]
    intro a ha t
    have h := congrArg (fun D : Derivation k K K => D (ξ t)) ha
    simpa [Finset.sum_apply, hδ] using h
  have : Module.Finite K (Derivation k K K) := Module.Finite.of_basis Φ.D
  have hn : finrank K (Derivation k K K) = Φ.n := by simpa using finrank_eq_card_basis Φ.D
  have hle := LinearMap.finrank_le_finrank_of_injective hφ
  have aux_sym_1561 := hli.fintype_card_le_finrank
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle aux_sym_1561
  omega

end AuxNs3019.AuxNs3294.AuxNs3816.AuxNs100
