module
public import Proofs.ArtinGalois.LogCotangentMvpolyPolyMvpoly
public import Proofs.MatrixLinear.MatrixLinearNs1930MvpolyPolyEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.WittSubspaceNs644.Frames2
open Module MvPolynomial Arithmetic2.V.EffectiveForm

private theorem artin_galois_prop_lem_1890 {τ L : Type} [Field L] [CharZero L] {y : τ → L}
    (hy : AlgebraicIndependent ℚ y) {g : ℕ} {x : L} (hx : AlgOfSize g y x) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, hH, -, h_ne_zero_hyp_280⟩ := hx
  have hn : ¬AlgebraicIndependent ℚ fun o : Option τ => o.elim x y := by
    intro h
    refine hH (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int ?_)
    rw [map_zero]
    refine algebraicIndependent_iff.1 h _ ?_
    rw [MvPolynomial.aeval_map_algebraMap]
    exact h_ne_zero_hyp_280
  rw [hy.option_iff_transcendental] at hn
  exact IntermediateField.isAlgebraic_adjoin_iff.2 (not_not.1 hn)

private theorem artin_galois_eq_zero_lem_30 {τ L M : Type} [Field L] [CharZero L] [Field M] [CharZero M] [Algebra L M] {y : τ → L}
    (hy : AlgebraicIndependent ℚ y) (D : Derivation ℚ L M) (hD : ∀ i, D (y i) = 0) {g : ℕ} {x : L}
    (hx : AlgOfSize g y x) : D x = 0 :=
  MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238 D (by rintro _ ⟨i, rfl⟩; exact hD i) (artin_galois_prop_lem_1890 hy hx)

variable {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.SchemesCurvesNs168 o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))} {g : ℕ}

theorem card_eq_lem_302 (hΦ : Φ.PolynomialRingsNs1340 g c U T) : Φ.n = T.card := by
  classical
  obtain ⟨hgen, -, -, -, core_arithmetic_eq_lem_15176, hc, hξ⟩ := hΦ
  have hinj : ∀ D : Derivation k K K, (∀ t : T, D (ξ t) = 0) → D = 0 := by
    intro D hD
    have h_mem_hyp_1090 : ∀ l, D (ξ l) = 0 := fun l =>
      artin_galois_eq_zero_lem_30 (M := K) core_arithmetic_eq_lem_15176 (D.restrictScalars ℚ) (by
        rintro (j | t)
        · exact D.map_algebraMap (c j)
        · exact hD t) (hξ l).1
    ext x
    have hx : x ∈ IntermediateField.adjoin k (Set.range ξ) := Φ.adjoin ▸ IntermediateField.mem_top
    exact MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238 D (by rintro _ ⟨l, rfl⟩; exact h_mem_hyp_1090 l)
      (isAlgebraic_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin k (Set.range ξ)))
  have h_sum_hyp_218 : ∀ t : T, ∃ D : Derivation k K K, ∀ s : T, D (ξ s) = if s = t then 1 else 0 := by
    intro t
    obtain ⟨δ, hδ⟩ := MatrixLinearNs1930.matrix_linear_eq_lem_168 (E := ℚ) (C := K) (K := K) core_arithmetic_eq_lem_15176
      fun a => if a = Sum.inr t then 1 else 0
    have hU : ∀ j : U, (δ.compAlgebraMap k) (c j) = 0 := fun j => by
      simpa [polynomialRingsDef_1208, Derivation.compAlgebraMap_apply] using hδ (Sum.inl j)
    have hcU : AlgebraicIndependent ℚ fun j : U => c j :=
      AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ k K) (core_arithmetic_eq_lem_15176.comp Sum.inl Sum.inl_injective)
    have core_arithmetic_eq_lem_7230 : ∀ j, (δ.compAlgebraMap k) (c j) = 0 := fun j => artin_galois_eq_zero_lem_30 (M := K) hcU _ hU (hc j)
    obtain ⟨D, hD⟩ := MatrixLinearNs1930.prime_spectrum_ideal_prop_lem (E := ℚ) (C := k) (K := K) δ fun f => by
      have hf : f ∈ gen c := hgen ▸ IntermediateField.mem_top
      simpa [Derivation.compAlgebraMap_apply] using MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238
        (δ.compAlgebraMap k) (by rintro _ ⟨j, rfl⟩; exact core_arithmetic_eq_lem_7230 j) (isAlgebraic_algebraMap (⟨f, hf⟩ : gen c))
    refine ⟨D, fun s => ?_⟩
    rw [hD]
    simpa [polynomialRingsDef_1208] using hδ (Sum.inr s)
  choose δ hδ using h_sum_hyp_218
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
  have IsSumExistsPred28 := hli.fintype_card_le_finrank
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle IsSumExistsPred28
  omega

end Corollaries.LogCotangent.WittSubspaceNs644.Frames2
