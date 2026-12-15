import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionArtinGalois1020
import Proofs.ArtinGalois.DeductionArtinGaloisEq
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart18

namespace Deduction

namespace ArtinGaloisNs1706

namespace ArtinGaloisNs86

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem artin_galois_iff_of_ideal_lem_8 (ψ : Gal(L/K) →* ℂˣ) (Q : Ideal (𝓞 L)) [Q.IsMaximal] :
    (∀ g ∈ Q.inertia Gal(L/K), ψ g = 1) ↔
      (Q.under (𝓞 (artinGaloisDef_1020 ψ))).inertia Gal(↥(artinGaloisDef_1020 ψ)/K) = ⊥ := by
  constructor
  · intro h
    have hinv : Algebra.IsInvariant (𝓞 (artinGaloisDef_1020 ψ)) (𝓞 L) ψ.ker := by
      refine ⟨fun x hx => ?_⟩
      have hmem : (x : L) ∈ artinGaloisDef_1020 ψ := by
        rw [IntermediateField.mem_fixedField_iff]
        intro g hg
        have := congrArg (fun y : 𝓞 L => (y : L)) (hx ⟨g, hg⟩)
        exact this
      have hint : IsIntegral ℤ (⟨(x : L), hmem⟩ : artinGaloisDef_1020 ψ) :=
        (isIntegral_algHom_iff ((artinGaloisDef_1020 ψ).val.restrictScalars ℤ)
          (artinGaloisDef_1020 ψ).val.injective).mp x.2
      exact ⟨⟨⟨(x : L), hmem⟩, hint⟩, rfl⟩
    have det_exists_lem_30 : ψ.ker ≤ (AlgEquiv.restrictNormalHom (artinGaloisDef_1020 ψ)).ker := by
      intro g hg
      rw [MonoidHom.mem_ker] at hg ⊢
      apply inj_eq_lem_110 ψ
      rw [artin_galois_eq_lem_6578, hg, map_one]
    have hf : ∀ (g : Gal(L/K)) (x : 𝓞 (artinGaloisDef_1020 ψ)),
        algebraMap (𝓞 (artinGaloisDef_1020 ψ)) (𝓞 L) (AlgEquiv.restrictNormalHom (artinGaloisDef_1020 ψ) g • x) =
          g • algebraMap (𝓞 (artinGaloisDef_1020 ψ)) (𝓞 L) x := by
      intro g x
      apply Subtype.ext
      exact AlgEquiv.restrictNormal_commutes g (artinGaloisDef_1020 ψ) (x : artinGaloisDef_1020 ψ)
    have key := Ideal.map_inertia_of_surjective (AlgEquiv.restrictNormalHom (artinGaloisDef_1020 ψ)) ψ.ker
      (Q.under (𝓞 (artinGaloisDef_1020 ψ))) Q (AlgEquiv.restrictNormalHom_surjective L) det_exists_lem_30 hf
    rw [eq_bot_iff]
    intro τ hτ
    rw [← key] at hτ
    obtain ⟨g, hg, rfl⟩ := hτ
    rw [Subgroup.mem_bot]
    apply inj_eq_lem_110 ψ
    rw [artin_galois_eq_lem_6578, h g hg, map_one]
  · intro h g hg
    have h1 := artin_galois_mem_of_ideal_lem_14 (artinGaloisDef_1020 ψ) hg
    rw [h, Subgroup.mem_bot] at h1
    rw [← artin_galois_eq_lem_6578, h1, map_one]

end

end ArtinGaloisNs86

end ArtinGaloisNs1706

end Deduction
