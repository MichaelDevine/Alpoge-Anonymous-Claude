import Proofs.PolynomialRings.VArtinGaloisNs2734
import Proofs.PolynomialRings.CoreArithmeticNs3646MvpolyPolyExists

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.CoreArithmeticNs510.V
open DynamicalSetting (ArtinGaloisStruct462)
open UniformBounds
theorem matrix_linear_exists_lem_284 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (rel : UniformBounds.MvpolyPolyStruct108) : UniformPoints2.V.IsCardEqPred4 := by
  intro wp F _ _ Q IsArtinGaloisExistsPred252 hQ Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_step_hyp_28236 tb polynomial_rings_iff_lem_218 polynomial_rings_eq_lem_2166 gt
  obtain ⟨σ, _, s, hs⟩ := UniformBounds.CoreArithmeticNs3646.PolynomialRingsStruct100 IsArtinGaloisExistsPred252
  letI := Fintype.ofFinite σ
  letI := Classical.decEq σ
  letI : Algebra ArtinGaloisStruct462 Ω := ((algebraMap F Ω).comp (algebraMap ArtinGaloisStruct462 F)).toAlgebra
  letI : Algebra ArtinGaloisStruct462 R := ((algebraMap F R).comp (algebraMap ArtinGaloisStruct462 F)).toAlgebra
  haveI : IsScalarTower ArtinGaloisStruct462 F Ω := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower ArtinGaloisStruct462 Ω R := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F Ω R _
  obtain ⟨m, m0, l, r, ψ, bi, h1, h2⟩ := wp Ω R (σ ⊕ τ) κ (Sum.elim (algebraMap F Ω ∘ s) t) y D (ArtinGaloisNs.trans IsArtinGaloisExistsPred252 h_step_hyp_28236) (artin_galois_prop_lem_1352 hs tb) polynomial_rings_iff_lem_218 polynomial_rings_eq_lem_2166 gt
  have IsZmodLePred10 : Fintype.card σ ≤ Q := by
    rw [← hs.cardinalMk_eq_trdeg, Cardinal.mk_fintype] at hQ
    exact_mod_cast hQ
  refine ⟨m, m0, l, r, ψ, bi, h1, fun Λ _ _ => (h2 Λ).imp fun a h => ⟨h.1, fun L _ _ _ _ ι tensorPower D' f' O o => ?_⟩⟩
  letI : Algebra ArtinGaloisStruct462 L := ((algebraMap F L).comp (algebraMap ArtinGaloisStruct462 F)).toAlgebra
  haveI : IsScalarTower ArtinGaloisStruct462 F L := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower ArtinGaloisStruct462 Ω L := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F Ω L _
  have g := h.2 L ι tensorPower
  have MatrixLinearSizeNs : IsTranscendenceBasis ArtinGaloisStruct462 (Z (Sum.elim (algebraMap F Ω ∘ s) t) y ι) := by
    have := (artin_galois_prop_lem_1352 hs f'.tb).comp_equiv (Equiv.sumAssoc σ τ ((Λ × Fin r) × κ))
    convert this using 1
    ext ((i | i) | i)
    · exact (IsScalarTower.algebraMap_apply F Ω L _).symm
    · rfl
    · rfl
  obtain ⟨⟨D₁, f₁, -⟩, -⟩ := matrixLinearDef_1116 ArtinGaloisStruct462 L (ArtinGaloisNs.trans IsArtinGaloisExistsPred252 f'.fg) _ _ MatrixLinearSizeNs
  let e : τ ⊕ (Λ × Fin r) × κ ↪ (σ ⊕ τ) ⊕ (Λ × Fin r) × κ := Function.Embedding.inr.sumMap (Function.Embedding.refl _)
  have complexAnalyticDef_58 : Z (Sum.elim (algebraMap F Ω ∘ s) t) y ι ∘ e = Z t y ι := by ext (i | i) <;> rfl
  refine ((rel ArtinGaloisStruct462 F L _ _ _ D₁ D' e f₁ (by rw [complexAnalyticDef_58]; exact f') ?_).2 O o _ _ _).1 ((g D₁ f₁ O o.ideal_prime_eq_zero_lem).mono ((pow_le_pow_left' (val_iff_lem_104 (artin_galois_le_lem_100 _ _) fun i => ?_) _).trans
    (pow_le_pow_right' (artin_galois_le_lem_100 _ _) (Nat.mul_le_mul_right _ (by rw [Fintype.card_sum]; omega)))))
  swap
  · show O.valuation (algebraMap Ω L (Sum.elim (algebraMap F Ω ∘ s) t ((Fintype.equivFin _).symm i))) ≤ _
    rcases (Fintype.equivFin (σ ⊕ τ)).symm i with j | j
    · exact ((O.valuation_le_one_iff _).2 (IsScalarTower.algebraMap_apply F Ω L (s j) ▸ o.2 _)).trans (artin_galois_le_lem_100 _ _)
    · simpa using val_le_lem_190 (algebraMap Ω L ∘ UniformPoints2.V.polynomial_rings_eq_lem_74 t) O (Fintype.equivFin τ j)
  rintro ((i | i) | i) hi
  · exact ⟨s i, IsScalarTower.algebraMap_apply F Ω L _⟩
  · exact (hi ⟨.inl i, rfl⟩).elim
  · exact (hi ⟨.inr i, rfl⟩).elim
end UniformPoints2.CoreArithmeticNs510.V
