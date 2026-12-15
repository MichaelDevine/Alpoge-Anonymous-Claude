module
public import Proofs.WittSubspace.MatrixLinearNs12MvpolyPolySupp

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries AbcStatement UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

namespace PolynomialRingsNs536

noncomputable def polynomialRingsDef_132 {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) (σ : ℂ ≃+* ℂ) (u : Equiv.Perm ι)
    (x : ℍ × ℂ) (j : ι ⊕ Fin 2) : ℂ :=
  σ (wittSubspaceDef_52 k g (Sum.map (⇑u⁻¹) id j) x)

theorem mvpoly_poly_eq_lem_1752 {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) (σ : ℂ ≃+* ℂ) (u : Equiv.Perm ι)
    (x : ℍ × ℂ) (P : MvPolynomial (ι ⊕ Fin 2) ℂ) :
    MvPolynomial.aeval (polynomialRingsDef_132 k g σ u x) P =
      σ (MvPolynomial.aeval (wittSubspaceDef_52 k g)
        (MvPolynomial.rename (Sum.map (⇑u⁻¹) id) (P.map (σ.symm : ℂ →+* ℂ))) x) := by
  have key : (MvPolynomial.aeval (polynomialRingsDef_132 k g σ u x) : MvPolynomial (ι ⊕ Fin 2) ℂ →ₐ[ℂ] ℂ).toRingHom =
      (σ : ℂ →+* ℂ).comp ((Pi.evalRingHom (fun _ : ℍ × ℂ => ℂ) x).comp
        ((MvPolynomial.aeval (wittSubspaceDef_52 k g)).toRingHom.comp
          ((MvPolynomial.rename (Sum.map (⇑u⁻¹) id)).toRingHom.comp
            (MvPolynomial.map (σ.symm : ℂ →+* ℂ))))) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp
    · intro j
      simp [polynomialRingsDef_132]
  exact congrArg (fun F : MvPolynomial (ι ⊕ Fin 2) ℂ →+* ℂ => F P) key

theorem mvpoly_poly_eq_zero_lem_230 (h_le_hyp_7238 : PolynomialRingsNs1840) {N : ℕ} {ι : Type} [Fintype ι] {k : ι → ℕ}
    {g : ∀ i, ModularForm (Gamma N) (k i)} {σ : ℂ ≃+* ℂ} {u : Equiv.Perm ι} (x : ℍ × ℂ) (hN : 1 ≤ N)
    (hk : ∀ i, k (u i) = k i)
    (hcoeff : ∀ i m, σ ((qExpansion N (g i)).coeff m) = (qExpansion N (g (u i))).coeff m)
    {P : MvPolynomial (ι ⊕ Fin 2) ℂ} (hP : MvPolynomial.aeval (wittSubspaceDef_52 k fun i => g i) P = 0) :
    MvPolynomial.aeval (polynomialRingsDef_132 k (fun i => g i) σ u x) P = 0 := by
  have hk' : ∀ i, k (u⁻¹ i) = k i := fun i => by
    simpa using (hk (u⁻¹ i)).symm
  have hg : ∀ a b, a = b → ∀ m, (qExpansion N (g a)).coeff m = (qExpansion N (g b)).coeff m := by
    rintro a b rfl m
    rfl
  have h_coeff_eq_hyp_18 : ∀ i m, σ.symm ((qExpansion N (g i)).coeff m) = (qExpansion N (g (u⁻¹ i))).coeff m := by
    intro i m
    rw [RingEquiv.symm_apply_eq, hcoeff]
    exact hg _ _ (by simp) m
  have h := h_le_hyp_7238 N ι k g σ.symm u⁻¹ hN hk' h_coeff_eq_hyp_18 P hP
  rw [mvpoly_poly_eq_lem_1752]
  rw [h]
  simp

end PolynomialRingsNs536

open PolynomialRingsNs536 in
theorem coeff_eq_lem_660 : PolynomialRingsNs536 := by
  intro h_le_hyp_7238 N ι _ k g σ u τ μ hN hk hcoeff
  set complex_analytic_eq_lem_98 := wittSubspaceDef_52 k fun i => g i
  let Φ : MvPolynomial (ι ⊕ Fin 2) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval (polynomialRingsDef_132 k (fun i => g i) σ u (τ, μ))
  have hA : wittSubspaceDef_374 k (fun i => g i) = (MvPolynomial.aeval complex_analytic_eq_lem_98).range :=
    Algebra.adjoin_range_eq_range_aeval ℂ complex_analytic_eq_lem_98
  let f : MvPolynomial (ι ⊕ Fin 2) ℂ →ₐ[ℂ] wittSubspaceDef_374 k (fun i => g i) :=
    (Subalgebra.equivOfEq _ _ hA).symm.toAlgHom.comp (MvPolynomial.aeval complex_analytic_eq_lem_98).rangeRestrict
  have hf : Function.Surjective f :=
    (Subalgebra.equivOfEq _ _ hA).symm.surjective.comp (MvPolynomial.aeval complex_analytic_eq_lem_98).rangeRestrict_surjective
  have zmodDef_48 : ∀ P, (f P : ℍ × ℂ → ℂ) = MvPolynomial.aeval complex_analytic_eq_lem_98 P := fun P => rfl
  have det_exists_lem_30 : RingHom.ker f.toRingHom ≤ RingHom.ker Φ.toRingHom := by
    intro P hP
    rw [RingHom.mem_ker] at hP ⊢
    have h0 : MvPolynomial.aeval complex_analytic_eq_lem_98 P = 0 := by
      rw [← zmodDef_48]
      exact congrArg Subtype.val hP
    exact mvpoly_poly_eq_zero_lem_230 h_le_hyp_7238 (τ, μ) hN hk hcoeff h0
  let ψ := AlgHom.liftOfSurjective f hf Φ det_exists_lem_30
  have hgen : ∀ j, ψ (wittSubspaceDef_266 k (fun i => g i) j) = polynomialRingsDef_132 k (fun i => g i) σ u (τ, μ) j := by
    intro j
    have he : wittSubspaceDef_266 k (fun i => g i) j = f (MvPolynomial.X j) := by
      apply Subtype.ext
      rw [zmodDef_48]
      simp [wittSubspaceDef_266, complex_analytic_eq_lem_98]
    rw [he, AlgHom.liftOfSurjective_apply]
    simp [Φ]
  refine ⟨ψ, fun i => ?_, ?_, ?_⟩
  · rw [hgen]; simp [polynomialRingsDef_132, wittSubspaceDef_52, mvpolyPolySuppDef_28]
  · rw [hgen]; simp [polynomialRingsDef_132, wittSubspaceDef_52, mvpolyPolySuppDef_28]
  · rw [hgen]; simp [polynomialRingsDef_132, wittSubspaceDef_52, mvpolyPolySuppDef_28]

end Arithmetic2.Variants.MatrixLinearNs12
