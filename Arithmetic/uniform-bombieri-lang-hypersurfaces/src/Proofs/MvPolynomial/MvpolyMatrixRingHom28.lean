module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule46

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019 aux_sym_4157 UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

namespace AuxNs1698

noncomputable def ringHomComplexDef_8 {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) (σ : ℂ ≃+* ℂ) (u : Equiv.Perm ι)
    (x : ℍ × ℂ) (j : ι ⊕ Fin 2) : ℂ :=
  σ (complexDef_29 k g (Sum.map (⇑u⁻¹) id j) x)

theorem mvpoly_ring_hom_lem_11 {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) (σ : ℂ ≃+* ℂ) (u : Equiv.Perm ι)
    (x : ℍ × ℂ) (P : MvPolynomial (ι ⊕ Fin 2) ℂ) :
    MvPolynomial.aeval (ringHomComplexDef_8 k g σ u x) P =
      σ (MvPolynomial.aeval (complexDef_29 k g)
        (MvPolynomial.rename (Sum.map (⇑u⁻¹) id) (P.map (σ.symm : ℂ →+* ℂ))) x) := by
  have key : (MvPolynomial.aeval (ringHomComplexDef_8 k g σ u x) : MvPolynomial (ι ⊕ Fin 2) ℂ →ₐ[ℂ] ℂ).toRingHom =
      (σ : ℂ →+* ℂ).comp ((Pi.evalRingHom (fun _ : ℍ × ℂ => ℂ) x).comp
        ((MvPolynomial.aeval (complexDef_29 k g)).toRingHom.comp
          ((MvPolynomial.rename (Sum.map (⇑u⁻¹) id)).toRingHom.comp
            (MvPolynomial.map (σ.symm : ℂ →+* ℂ))))) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp
    · intro j
      simp [ringHomComplexDef_8]
  exact congrArg (fun F : MvPolynomial (ι ⊕ Fin 2) ℂ →+* ℂ => F P) key

theorem mvpoly_aeval_eq_zero_of_ring_hom_lem (h_step_25955 : AuxNs5485) {N : ℕ} {ι : Type} [Fintype ι] {k : ι → ℕ}
    {g : ∀ i, ModularForm (Gamma N) (k i)} {σ : ℂ ≃+* ℂ} {u : Equiv.Perm ι} (x : ℍ × ℂ) (hN : 1 ≤ N)
    (hk : ∀ i, k (u i) = k i)
    (hcoeff : ∀ i m, σ ((qExpansion N (g i)).coeff m) = (qExpansion N (g (u i))).coeff m)
    {P : MvPolynomial (ι ⊕ Fin 2) ℂ} (hP : MvPolynomial.aeval (complexDef_29 k fun i => g i) P = 0) :
    MvPolynomial.aeval (ringHomComplexDef_8 k (fun i => g i) σ u x) P = 0 := by
  have hk' : ∀ i, k (u⁻¹ i) = k i := fun i => by
    simpa using (hk (u⁻¹ i)).symm
  have hg : ∀ a b, a = b → ∀ m, (qExpansion N (g a)).coeff m = (qExpansion N (g b)).coeff m := by
    rintro a b rfl m
    rfl
  have h_step_12391 : ∀ i m, σ.symm ((qExpansion N (g i)).coeff m) = (qExpansion N (g (u⁻¹ i))).coeff m := by
    intro i m
    rw [RingEquiv.symm_apply_eq, hcoeff]
    exact hg _ _ (by simp) m
  have h := h_step_25955 N ι k g σ.symm u⁻¹ hN hk' h_step_12391 P hP
  rw [mvpoly_ring_hom_lem_11]
  rw [h]
  simp

end AuxNs1698

open AuxNs1698 in
theorem aux_lem_21727 : AuxNs1698 := by
  intro h_step_25955 N ι _ k g σ u τ μ hN hk hcoeff
  set aux_sym_1281 := complexDef_29 k fun i => g i
  let Φ : MvPolynomial (ι ⊕ Fin 2) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval (ringHomComplexDef_8 k (fun i => g i) σ u (τ, μ))
  have hA : subalgebraComplexDef k (fun i => g i) = (MvPolynomial.aeval aux_sym_1281).range :=
    Algebra.adjoin_range_eq_range_aeval ℂ aux_sym_1281
  let f : MvPolynomial (ι ⊕ Fin 2) ℂ →ₐ[ℂ] subalgebraComplexDef k (fun i => g i) :=
    (Subalgebra.equivOfEq _ _ hA).symm.toAlgHom.comp (MvPolynomial.aeval aux_sym_1281).rangeRestrict
  have hf : Function.Surjective f :=
    (Subalgebra.equivOfEq _ _ hA).symm.surjective.comp (MvPolynomial.aeval aux_sym_1281).rangeRestrict_surjective
  have aux_sym_1515 : ∀ P, (f P : ℍ × ℂ → ℂ) = MvPolynomial.aeval aux_sym_1281 P := fun P => rfl
  have aux_sym_5181 : RingHom.ker f.toRingHom ≤ RingHom.ker Φ.toRingHom := by
    intro P hP
    rw [RingHom.mem_ker] at hP ⊢
    have h0 : MvPolynomial.aeval aux_sym_1281 P = 0 := by
      rw [← aux_sym_1515]
      exact congrArg Subtype.val hP
    exact mvpoly_aeval_eq_zero_of_ring_hom_lem h_step_25955 (τ, μ) hN hk hcoeff h0
  let ψ := AlgHom.liftOfSurjective f hf Φ aux_sym_5181
  have hgen : ∀ j, ψ (complexDef_144 k (fun i => g i) j) = ringHomComplexDef_8 k (fun i => g i) σ u (τ, μ) j := by
    intro j
    have he : complexDef_144 k (fun i => g i) j = f (MvPolynomial.X j) := by
      apply Subtype.ext
      rw [aux_sym_1515]
      simp [complexDef_144, aux_sym_1281]
    rw [he, AlgHom.liftOfSurjective_apply]
    simp [Φ]
  refine ⟨ψ, fun i => ?_, ?_, ?_⟩
  · rw [hgen]; simp [ringHomComplexDef_8, complexDef_29, aux_decl_587]
  · rw [hgen]; simp [ringHomComplexDef_8, complexDef_29, aux_decl_587]
  · rw [hgen]; simp [ringHomComplexDef_8, complexDef_29, aux_decl_587]

end aux_sym_5167.AuxNs105.aux_sym_66
