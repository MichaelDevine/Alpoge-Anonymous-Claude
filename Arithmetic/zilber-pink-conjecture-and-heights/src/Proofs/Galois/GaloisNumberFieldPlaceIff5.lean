import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisIntermediateFieldNumberField50
import Proofs.Galois.GaloisNumberFieldPlaceIff8

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs428

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem iff_of_place_ring_hom_lem_3 (ψ : Gal(L/K) →* ℂˣ) (v : {v : InfinitePlace K // v.IsReal})
    (φ : L →+* ℂ) (τ : Gal(L/K)) (hφ : φ.comp (algebraMap K L) = v.1.embedding)
    (hτ : ComplexEmbedding.IsConj φ τ) :
    v ∈ placeAlgHomFinsetDef K (intermediateFieldDef_47 ψ) ↔ ψ τ ≠ 1 := by
  set M := intermediateFieldDef_47 ψ with hM
  set τ' : Gal(M/K) := AlgEquiv.restrictNormalHom M τ with hτ'
  set φ' : M →+* ℂ := φ.comp (algebraMap M L) with hφ'
  have h1 : φ'.comp (algebraMap K M) = v.1.embedding := by
    rw [hφ', RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq K M L, hφ]
  have h2 : ComplexEmbedding.IsConj φ' τ' := by
    unfold ComplexEmbedding.IsConj at hτ ⊢
    ext y
    have hy := congrArg (fun f : L →+* ℂ => f (algebraMap M L y)) hτ
    simp only [ComplexEmbedding.conjugate_coe_eq, RingHom.coe_comp, Function.comp_apply] at hy ⊢
    rw [hφ']
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [hy, hτ']
    exact congrArg φ (AlgEquiv.restrictNormal_commutes τ M y).symm
  rw [iff_of_place_ring_hom_lem_2 (K := K) (M := M) v φ' τ' h1 h2]
  rw [← alg_hom_eq_of_complex_lem_4 ψ τ, ← hτ']
  exact not_congr ((injective_of_complex_lem_2 ψ).eq_iff' (map_one _)).symm

end

end AuxNs428

end AuxNs3766

end AuxNs288
