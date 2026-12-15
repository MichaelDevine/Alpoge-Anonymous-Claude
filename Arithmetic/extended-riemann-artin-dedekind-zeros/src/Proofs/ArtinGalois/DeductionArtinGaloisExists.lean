import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ArtinGalois.DeductionArtinGalois146

namespace Deduction
namespace ArtinGaloisNs2122

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem artin_galois_exists_of_inf_place_lem (v : {v : InfinitePlace K // v.IsReal}) :
    ∃ (φ : L →+* ℂ) (τ : Gal(L/K)),
      φ.comp (algebraMap K L) = v.1.embedding ∧ ComplexEmbedding.IsConj φ τ := by
  let polynomial_rings_eq_lem_1186 : K →+* ℂ := v.1.embedding
  have h1 : (ComplexEmbedding.lift L polynomial_rings_eq_lem_1186).comp (algebraMap K L) = polynomial_rings_eq_lem_1186 :=
    ComplexEmbedding.lift_comp_algebraMap L polynomial_rings_eq_lem_1186
  have h_eq_hyp_6764 : ComplexEmbedding.conjugate polynomial_rings_eq_lem_1186 = polynomial_rings_eq_lem_1186 :=
    ComplexEmbedding.isReal_iff.mp (isReal_iff.mp v.2)
  have h2 : (ComplexEmbedding.conjugate (ComplexEmbedding.lift L polynomial_rings_eq_lem_1186)).comp (algebraMap K L) =
      (ComplexEmbedding.lift L polynomial_rings_eq_lem_1186).comp (algebraMap K L) := by
    rw [ComplexEmbedding.conjugate_comp, h1, h_eq_hyp_6764]
  obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := K)
    (ComplexEmbedding.lift L polynomial_rings_eq_lem_1186) (ComplexEmbedding.conjugate (ComplexEmbedding.lift L polynomial_rings_eq_lem_1186)) h2.symm
  exact ⟨ComplexEmbedding.lift L polynomial_rings_eq_lem_1186, σ.symm, h1, hσ.symm⟩

theorem artin_galois_iff_of_inf_place_lem (hr : InfPlaceGaloisIdealStruct) (ψ : Gal(L/K) →* ℂˣ)
    (v : {v : InfinitePlace K // v.IsReal}) (φ : L →+* ℂ) (τ : Gal(L/K))
    (hφ : φ.comp (algebraMap K L) = v.1.embedding) (hτ : ComplexEmbedding.IsConj φ τ) :
    v ∈ (artinGaloisDef_146 hr ψ).inf_place_fld ↔ ψ τ ≠ 1 := by
  unfold artinGaloisDef_146
  exact (hr K L ψ).choose_spec.2 v φ τ hφ hτ

theorem artin_galois_prop_lem_68 (hr : InfPlaceGaloisIdealStruct) :
    (artinGaloisDef_146 (K := K) (L := L) hr 1).inf_place_fld = ∅ := by
  ext v
  simp only [Finset.notMem_empty, iff_false]
  obtain ⟨φ, τ, hφ, hτ⟩ := artin_galois_exists_of_inf_place_lem (L := L) v
  rw [artin_galois_iff_of_inf_place_lem hr 1 v φ τ hφ hτ]
  simp

end

end ArtinGaloisNs2122
end Deduction
