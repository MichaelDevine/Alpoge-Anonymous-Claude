module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule14

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

private def mvpolyRingHomComplexDef_10 {ι : Type} (φ : ℂ ≃+* ℂ) :
    MvPolynomial ι ℂ ≃+* MvPolynomial ι ℂ :=
  RingEquiv.ofRingHom (MvPolynomial.map (φ : ℂ →+* ℂ)) (MvPolynomial.map (φ.symm : ℂ →+* ℂ))
    (by ext <;> simp) (by ext <;> simp)

private def mvpolyIdealRingHomDef_12 {ι : Type} (φ : ℂ ≃+* ℂ) (I : Ideal (MvPolynomial ι ℂ)) :
    MvPolynomial ι ℂ ⧸ I ≃+* MvPolynomial ι ℂ ⧸ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I :=
  Ideal.quotientEquiv I _ (mvpolyRingHomComplexDef_10 φ) (by congr 1)

private lemma ring_hom_complex_of_mvpoly_lem_4 {ι : Type} (φ : ℂ ≃+* ℂ) (I : Ideal (MvPolynomial ι ℂ))
    {n : ℕ} (v : Fin n → MvPolynomial ι ℂ ⧸ I) (F : MvPolynomial (Fin n) ℂ) :
    aeval (mvpolyIdealRingHomDef_12 φ I ∘ v) F =
      mvpolyIdealRingHomDef_12 φ I (aeval v (F.map (φ.symm : ℂ →+* ℂ))) := by
  have key : (aeval (mvpolyIdealRingHomDef_12 φ I ∘ v)).toRingHom =
      ((mvpolyIdealRingHomDef_12 φ I).toRingHom.comp
        ((aeval v).toRingHom.comp (MvPolynomial.map (φ.symm : ℂ →+* ℂ)))) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, RingHom.coe_comp,
        Function.comp_apply, map_C, RingEquiv.toRingHom_eq_coe]
      rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ ⧸ I),
        IsScalarTower.algebraMap_apply ℂ (MvPolynomial ι ℂ)
          (MvPolynomial ι ℂ ⧸ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I),
        Ideal.Quotient.algebraMap_eq, Ideal.Quotient.algebraMap_eq, mvpolyIdealRingHomDef_12,
        Ideal.quotientEquiv_mk]
      simp [mvpolyRingHomComplexDef_10]
    · intro i
      simp
  exact congrArg (fun f => f F) key

theorem aux_lem_32227 : mvpolyIdealRingHomDef_21 := by
  intro ι _ φ I n ⟨v, aux_sym_6589⟩
  refine ⟨mvpolyIdealRingHomDef_12 φ I ∘ v, ?_⟩
  rw [algebraicIndependent_iff]
  intro F hF
  rw [ring_hom_complex_of_mvpoly_lem_4, map_eq_zero_iff _ (mvpolyIdealRingHomDef_12 φ I).injective] at hF
  have h0 := aux_sym_6589.eq_zero_of_aeval_eq_zero _ hF
  exact MvPolynomial.map_injective _ φ.symm.injective (by simpa using h0)

end aux_sym_5167.aux_sym_6953
