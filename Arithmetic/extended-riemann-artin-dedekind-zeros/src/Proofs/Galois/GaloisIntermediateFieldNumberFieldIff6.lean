import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisIntermediateFieldNumberField50
import Proofs.Galois.GaloisIntermediateFieldNumberField43
import Proofs.Galois.GaloisNumberFieldPlaceEq44

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs428

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem iff_of_ideal_complex_lem_2 (ψ : Gal(L/K) →* ℂˣ) (Q : Ideal (𝓞 L)) [Q.IsMaximal] :
    (∀ g ∈ Q.inertia Gal(L/K), ψ g = 1) ↔
      (Q.under (𝓞 (intermediateFieldDef_47 ψ))).inertia Gal(↥(intermediateFieldDef_47 ψ)/K) = ⊥ := by
  constructor
  · intro h
    have hinv : Algebra.IsInvariant (𝓞 (intermediateFieldDef_47 ψ)) (𝓞 L) ψ.ker := by
      refine ⟨fun x hx => ?_⟩
      have hmem : (x : L) ∈ intermediateFieldDef_47 ψ := by
        rw [IntermediateField.mem_fixedField_iff]
        intro g hg
        have := congrArg (fun y : 𝓞 L => (y : L)) (hx ⟨g, hg⟩)
        exact this
      have hint : IsIntegral ℤ (⟨(x : L), hmem⟩ : intermediateFieldDef_47 ψ) :=
        (isIntegral_algHom_iff ((intermediateFieldDef_47 ψ).val.restrictScalars ℤ)
          (intermediateFieldDef_47 ψ).val.injective).mp x.2
      exact ⟨⟨⟨(x : L), hmem⟩, hint⟩, rfl⟩
    have aux_sym_5181 : ψ.ker ≤ (AlgEquiv.restrictNormalHom (intermediateFieldDef_47 ψ)).ker := by
      intro g hg
      rw [MonoidHom.mem_ker] at hg ⊢
      apply injective_of_complex_lem_2 ψ
      rw [alg_hom_eq_of_complex_lem_4, hg, map_one]
    have hf : ∀ (g : Gal(L/K)) (x : 𝓞 (intermediateFieldDef_47 ψ)),
        algebraMap (𝓞 (intermediateFieldDef_47 ψ)) (𝓞 L) (AlgEquiv.restrictNormalHom (intermediateFieldDef_47 ψ) g • x) =
          g • algebraMap (𝓞 (intermediateFieldDef_47 ψ)) (𝓞 L) x := by
      intro g x
      apply Subtype.ext
      exact AlgEquiv.restrictNormal_commutes g (intermediateFieldDef_47 ψ) (x : intermediateFieldDef_47 ψ)
    have key := Ideal.map_inertia_of_surjective (AlgEquiv.restrictNormalHom (intermediateFieldDef_47 ψ)) ψ.ker
      (Q.under (𝓞 (intermediateFieldDef_47 ψ))) Q (AlgEquiv.restrictNormalHom_surjective L) aux_sym_5181 hf
    rw [eq_bot_iff]
    intro τ hτ
    rw [← key] at hτ
    obtain ⟨g, hg, rfl⟩ := hτ
    rw [Subgroup.mem_bot]
    apply injective_of_complex_lem_2 ψ
    rw [alg_hom_eq_of_complex_lem_4, h g hg, map_one]
  · intro h g hg
    have h1 := alg_hom_mem_of_ideal_lem_4 (intermediateFieldDef_47 ψ) hg
    rw [h, Subgroup.mem_bot] at h1
    rw [← alg_hom_eq_of_complex_lem_4, h1, map_one]

end

end AuxNs428

end AuxNs3766

end AuxNs288
