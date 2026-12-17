import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.Galois.GaloisNumberFieldIdeal10

namespace AuxNs288
namespace AuxNs4586

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem ring_hom_alg_hom_eq_of_place_lem (v : {v : InfinitePlace K // v.IsReal}) :
    ∃ (φ : L →+* ℂ) (τ : Gal(L/K)),
      φ.comp (algebraMap K L) = v.1.embedding ∧ ComplexEmbedding.IsConj φ τ := by
  let aux_sym_2052 : K →+* ℂ := v.1.embedding
  have h1 : (ComplexEmbedding.lift L aux_sym_2052).comp (algebraMap K L) = aux_sym_2052 :=
    ComplexEmbedding.lift_comp_algebraMap L aux_sym_2052
  have h_step_38824 : ComplexEmbedding.conjugate aux_sym_2052 = aux_sym_2052 :=
    ComplexEmbedding.isReal_iff.mp (isReal_iff.mp v.2)
  have h2 : (ComplexEmbedding.conjugate (ComplexEmbedding.lift L aux_sym_2052)).comp (algebraMap K L) =
      (ComplexEmbedding.lift L aux_sym_2052).comp (algebraMap K L) := by
    rw [ComplexEmbedding.conjugate_comp, h1, h_step_38824]
  obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := K)
    (ComplexEmbedding.lift L aux_sym_2052) (ComplexEmbedding.conjugate (ComplexEmbedding.lift L aux_sym_2052)) h2.symm
  exact ⟨ComplexEmbedding.lift L aux_sym_2052, σ.symm, h1, hσ.symm⟩

theorem iff_of_place_ring_hom_lem (hr : galoisNumberFieldPlaceDef) (ψ : Gal(L/K) →* ℂˣ)
    (v : {v : InfinitePlace K // v.IsReal}) (φ : L →+* ℂ) (τ : Gal(L/K))
    (hφ : φ.comp (algebraMap K L) = v.1.embedding) (hτ : ComplexEmbedding.IsConj φ τ) :
    v ∈ (aux_sym_857 hr ψ).aux_sym_4017 ↔ ψ τ ≠ 1 := by
  unfold aux_sym_857
  exact (hr K L ψ).choose_spec.2 v φ τ hφ hτ

theorem aux_eq_lem_440 (hr : galoisNumberFieldPlaceDef) :
    (aux_sym_857 (K := K) (L := L) hr 1).aux_sym_4017 = ∅ := by
  ext v
  simp only [Finset.notMem_empty, iff_false]
  obtain ⟨φ, τ, hφ, hτ⟩ := ring_hom_alg_hom_eq_of_place_lem (L := L) v
  rw [iff_of_place_ring_hom_lem hr 1 v φ τ hφ hτ]
  simp

end

end AuxNs4586
end AuxNs288
