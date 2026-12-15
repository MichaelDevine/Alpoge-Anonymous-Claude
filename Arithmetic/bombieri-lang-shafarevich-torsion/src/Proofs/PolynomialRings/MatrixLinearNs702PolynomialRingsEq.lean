import Proofs.ArtinGalois.UniformBoundsSubmodule248
import Proofs.PolynomialRings.CoreArithmeticNs3646MvpolyPolyExists

set_option autoImplicit false
noncomputable section
namespace UniformBounds.MatrixLinearNs702
open DynamicalSetting (ArtinGaloisStruct462)
theorem polynomial_rings_eq_lem_4296 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (rel : UniformBounds.MvpolyPolyStruct108) : UniformBounds.IsMatrixLinearEqPred1906 := by
  intro wp F _ _ IsArtinGaloisExistsPred252 Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_step_hyp_28236 tb polynomial_rings_iff_lem_218 polynomial_rings_eq_lem_2166 gt
  obtain ⟨σ, _, s, hs⟩ := UniformBounds.CoreArithmeticNs3646.PolynomialRingsStruct100 IsArtinGaloisExistsPred252
  letI := Fintype.ofFinite σ
  letI := Classical.decEq σ
  letI : Algebra ArtinGaloisStruct462 Ω := ((algebraMap F Ω).comp (algebraMap ArtinGaloisStruct462 F)).toAlgebra
  letI : Algebra ArtinGaloisStruct462 R := ((algebraMap F R).comp (algebraMap ArtinGaloisStruct462 F)).toAlgebra
  haveI : IsScalarTower ArtinGaloisStruct462 F Ω := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower ArtinGaloisStruct462 Ω R := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F Ω R _
  obtain ⟨m, m0, c, l, r, b, ψ, h1, h2⟩ := wp Ω R (σ ⊕ τ) κ (Sum.elim (algebraMap F Ω ∘ s) t) y D (ArtinGaloisNs.trans IsArtinGaloisExistsPred252 h_step_hyp_28236) (artin_galois_prop_lem_1352 hs tb) polynomial_rings_iff_lem_218 polynomial_rings_eq_lem_2166 gt
  refine ⟨m, m0, c, l, r, b, ψ, h1, fun n L _ _ _ _ ι tensorPower => ?_⟩
  letI : Algebra ArtinGaloisStruct462 L := ((algebraMap F L).comp (algebraMap ArtinGaloisStruct462 F)).toAlgebra
  haveI : IsScalarTower ArtinGaloisStruct462 F L := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower ArtinGaloisStruct462 Ω L := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F Ω L _
  obtain ⟨a, g, ne⟩ := h2 n L ι tensorPower
  refine ⟨a, fun D' f' O o => ?_, ne⟩
  have MatrixLinearSizeNs : IsTranscendenceBasis ArtinGaloisStruct462 (Z (Sum.elim (algebraMap F Ω ∘ s) t) y ι) := by
    have := (artin_galois_prop_lem_1352 hs f'.tb).comp_equiv (Equiv.sumAssoc σ τ (Fin n × κ))
    convert this using 1
    ext ((i | i) | i)
    · exact (IsScalarTower.algebraMap_apply F Ω L _).symm
    · rfl
    · rfl
  obtain ⟨⟨D₁, f₁, -⟩, -⟩ := matrixLinearDef_1116 ArtinGaloisStruct462 L (ArtinGaloisNs.trans IsArtinGaloisExistsPred252 f'.fg) _ _ MatrixLinearSizeNs
  let e : τ ⊕ Fin n × κ ↪ (σ ⊕ τ) ⊕ Fin n × κ := Function.Embedding.inr.sumMap (Function.Embedding.refl _)
  have complexAnalyticDef_58 : Z (Sum.elim (algebraMap F Ω ∘ s) t) y ι ∘ e = Z t y ι := by ext (i | i) <;> rfl
  refine ((rel ArtinGaloisStruct462 F L _ _ _ D₁ D' e f₁ (by rw [complexAnalyticDef_58]; exact f') ?_).2 O o _ _ _).1 (g D₁ f₁ O o.ideal_prime_eq_zero_lem)
  rintro ((i | i) | i) hi
  · exact ⟨s i, IsScalarTower.algebraMap_apply F Ω L _⟩
  · exact (hi ⟨.inl i, rfl⟩).elim
  · exact (hi ⟨.inr i, rfl⟩).elim
end UniformBounds.MatrixLinearNs702
