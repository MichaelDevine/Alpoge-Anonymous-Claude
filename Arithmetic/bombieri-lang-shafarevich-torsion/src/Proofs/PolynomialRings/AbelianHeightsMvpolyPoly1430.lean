module
public import Proofs.MatrixLinear.AbelianHeightsMvpolyPoly190

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

private def mvpolyPolyDef_1430 {ι : Type} (φ : ℂ ≃+* ℂ) :
    MvPolynomial ι ℂ ≃+* MvPolynomial ι ℂ :=
  RingEquiv.ofRingHom (MvPolynomial.map (φ : ℂ →+* ℂ)) (MvPolynomial.map (φ.symm : ℂ →+* ℂ))
    (by ext <;> simp) (by ext <;> simp)

private def mvpolyPolyIdealDef_60 {ι : Type} (φ : ℂ ≃+* ℂ) (I : Ideal (MvPolynomial ι ℂ)) :
    MvPolynomial ι ℂ ⧸ I ≃+* MvPolynomial ι ℂ ⧸ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I :=
  Ideal.quotientEquiv I _ (mvpolyPolyDef_1430 φ) (by congr 1)

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_1370 {ι : Type} (φ : ℂ ≃+* ℂ) (I : Ideal (MvPolynomial ι ℂ))
    {n : ℕ} (v : Fin n → MvPolynomial ι ℂ ⧸ I) (F : MvPolynomial (Fin n) ℂ) :
    aeval (mvpolyPolyIdealDef_60 φ I ∘ v) F =
      mvpolyPolyIdealDef_60 φ I (aeval v (F.map (φ.symm : ℂ →+* ℂ))) := by
  have key : (aeval (mvpolyPolyIdealDef_60 φ I ∘ v)).toRingHom =
      ((mvpolyPolyIdealDef_60 φ I).toRingHom.comp
        ((aeval v).toRingHom.comp (MvPolynomial.map (φ.symm : ℂ →+* ℂ)))) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, RingHom.coe_comp,
        Function.comp_apply, map_C, RingEquiv.toRingHom_eq_coe]
      rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ ⧸ I),
        IsScalarTower.algebraMap_apply ℂ (MvPolynomial ι ℂ)
          (MvPolynomial ι ℂ ⧸ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I),
        Ideal.Quotient.algebraMap_eq, Ideal.Quotient.algebraMap_eq, mvpolyPolyIdealDef_60,
        Ideal.quotientEquiv_mk]
      simp [mvpolyPolyDef_1430]
    · intro i
      simp
  exact congrArg (fun f => f F) key

theorem polynomial_rings_eq_lem_7202 : MvpolyPolyIdealStruct70 := by
  intro ι _ φ I n ⟨v, core_arithmetic_eq_lem_15176⟩
  refine ⟨mvpolyPolyIdealDef_60 φ I ∘ v, ?_⟩
  rw [algebraicIndependent_iff]
  intro F hF
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1370, map_eq_zero_iff _ (mvpolyPolyIdealDef_60 φ I).injective] at hF
  have h0 := core_arithmetic_eq_lem_15176.eq_zero_of_aeval_eq_zero _ hF
  exact MvPolynomial.map_injective _ φ.symm.injective (by simpa using h0)

end Arithmetic2.AbelianHeights
