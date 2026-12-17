import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlaceIff8

namespace AuxNs288

namespace AuxNs3766

open NumberField NumberField.InfinitePlace

noncomputable section

private lemma eq_of_complex_lem_598 (z : ℂ) (Q : ℕ) (hQ : 0 < Q) (hz : z ^ Q = 1) :
    star z = z ^ (Q - 1) := by
  have hn : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz (by omega)
  have h1 : star z * z = 1 := by
    have h := Complex.mul_conj z
    rw [Complex.normSq_eq_norm_sq, hn] at h
    rw [mul_comm]
    simpa using h
  have h2 : z * z ^ (Q - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ Q)]
    exact hz
  calc star z = star z * (z * z ^ (Q - 1)) := by rw [h2, mul_one]
    _ = (star z * z) * z ^ (Q - 1) := by ring
    _ = z ^ (Q - 1) := by rw [h1, one_mul]


theorem ring_hom_alg_hom_eq_of_galois_lem_2 {K L L' : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Field L'] [NumberField L'] [Algebra K L] [Algebra L L'] [Algebra K L']
    [IsScalarTower K L L'] [IsGalois K L] [IsGalois K L'] {Q : ℕ} (hQ : 0 < Q) {ζ : 𝓞 L'}
    (hζ : IsPrimitiveRoot ζ Q) (v : {v : InfinitePlace K // v.IsReal}) (aux_sym_6589 : v ∈ placeAlgHomFinsetDef K L) :
    ∃ (φ : L' →+* ℂ) (c : Gal(L'/K)), φ.comp (algebraMap K L') = v.1.embedding ∧
      ComplexEmbedding.IsConj φ c ∧ c • ζ = ζ ^ (Q - 1) ∧ orderOf (c.restrictNormal L) = 2 := by
  set ι : K →+* ℂ := v.1.embedding with hι
  have h_step_25125 : ComplexEmbedding.IsReal ι := isReal_iff.mp v.2
  obtain ⟨φ, hφ⟩ : ∃ φ : L' →+* ℂ, φ.comp (algebraMap K L') = ι := by
    let _ : Algebra K ℂ := ι.toAlgebra
    have : Algebra.IsAlgebraic K L' := Algebra.IsAlgebraic.tower_top (K := ℚ) K
    refine ⟨(IsAlgClosed.lift (R := K) (M := ℂ) (S := L')).toRingHom, ?_⟩
    ext x
    exact (IsAlgClosed.lift (R := K) (M := ℂ) (S := L')).commutes x
  have hconj : (ComplexEmbedding.conjugate φ).comp (algebraMap K L') =
      φ.comp (algebraMap K L') := by
    ext x
    have := RingHom.congr_fun hφ x
    simp only [RingHom.coe_comp, Function.comp_apply] at this
    simp only [RingHom.coe_comp, Function.comp_apply, ComplexEmbedding.conjugate_coe_eq, this]
    exact RingHom.congr_fun h_step_25125 x
  obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq φ
    (ComplexEmbedding.conjugate φ) hconj.symm
  have hc : ComplexEmbedding.IsConj φ σ.symm := hσ.symm
  refine ⟨φ, σ.symm, hφ, hc, ?_, ?_⟩
  · apply RingOfIntegers.ext
    apply φ.injective
    have hcoe : ((σ.symm • ζ : 𝓞 L') : L') = σ.symm (ζ : L') := rfl
    have hp : ∀ n : ℕ, ((ζ ^ n : 𝓞 L') : L') = (ζ : L') ^ n := fun n => by
      simp
    rw [hcoe, hc.eq, hp, map_pow]
    apply eq_of_complex_lem_598 _ Q hQ
    rw [← map_pow, ← hp, hζ.pow_eq_one]
    simp
  · have hτ : ComplexEmbedding.IsConj (φ.comp (algebraMap L L')) (σ.symm.restrictNormal L) := by
      ext x
      simp only [ComplexEmbedding.conjugate_coe_eq, RingHom.coe_comp, Function.comp_apply]
      rw [starRingEnd_apply, ← hc.eq]
      exact congrArg φ (AlgEquiv.restrictNormal_commutes σ.symm L x).symm
    have h_step_18507 : (φ.comp (algebraMap L L')).comp (algebraMap K L) = v.1.embedding := by
      rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
      exact hφ
    have aux_sym_8036 : σ.symm.restrictNormal L ≠ 1 :=
      (AuxNs428.iff_of_place_ring_hom_lem_2 v _ _ h_step_18507 hτ).mp aux_sym_6589
    exact ComplexEmbedding.orderOf_isConj_two_of_ne_one hτ aux_sym_8036

theorem intermediate_field_place_of_galois_lem {K L' : Type} [Field K] [NumberField K] [Field L'] [NumberField L']
    [Algebra K L'] [IsGalois K L'] (H : Subgroup Gal(L'/K)) (φ : L' →+* ℂ) (c : Gal(L'/K))
    (hc : ComplexEmbedding.IsConj φ c) (h_step_39626 : c ∈ H) :
    (InfinitePlace.mk (φ.comp (algebraMap (IntermediateField.fixedField H) L'))).IsReal := by
  rw [isReal_mk_iff, ComplexEmbedding.isReal_iff]
  ext x
  simp only [ComplexEmbedding.conjugate_coe_eq, RingHom.coe_comp, Function.comp_apply]
  rw [starRingEnd_apply, ← hc.eq]
  congr 1
  exact (IntermediateField.mem_fixedField_iff H _).mp x.2 c h_step_39626

end

end AuxNs3766

end AuxNs288
