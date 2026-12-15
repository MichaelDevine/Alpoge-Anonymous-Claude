module
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisPred38
import Mathlib.FieldTheory.LinearDisjoint

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open scoped TensorProduct

private theorem artin_galois_eq_of_lin_indep_lem_2 {K L E E' : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E')
    (hsq : φ.comp (algebraMap K E) = (algebraMap L E').comp (algebraMap K L))
    (hli : ∀ (n : ℕ) (x : Fin n → E), LinearIndependent K x → LinearIndependent L (φ ∘ x))
    (polynomial_rings_eq_lem_148 : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) = ⊤)
    (γ : L ≃ₐ[K] L) : ∃ Γ : E' ≃+* E', (∀ x, Γ (φ x) = φ x) ∧
      ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a) := by
  let _ : Algebra K E' := ((algebraMap L E').comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L E' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let φK : E →ₐ[K] E' := { φ with commutes' := fun r => RingHom.congr_fun hsq r }
  let A := φK.fieldRange
  let artin_galois_le_lem_2990 := Module.Basis.ofVectorSpace K E
  let matrixLinearDef_184 : Module.Basis _ K A := artin_galois_le_lem_2990.map (AlgEquiv.ofInjectiveField φK).toLinearEquiv
  have hab : ∀ i, A.val (matrixLinearDef_184 i) = φ (artin_galois_le_lem_2990 i) := fun i => rfl
  have matrixLinearDef_1242 : LinearIndependent L (φ ∘ artin_galois_le_lem_2990) := by
    rw [linearIndependent_iff_finset_linearIndependent]
    intro s
    have h := hli s.card (artin_galois_le_lem_2990 ∘ Subtype.val ∘ s.equivFin.symm)
      (artin_galois_le_lem_2990.linearIndependent.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective))
    exact (linearIndependent_equiv s.equivFin.symm).1 h
  have hdis : A.LinearDisjoint L := by
    refine IntermediateField.LinearDisjoint.of_basis_left matrixLinearDef_184 ?_
    convert matrixLinearDef_1242 using 1
    exact funext hab
  let SchemesCurvesNs922 := (IsScalarTower.toAlgHom K L E').fieldRange
  have h_step_hyp_39566 : FiniteDimensional K SchemesCurvesNs922 :=
    (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K L E')).toLinearEquiv.finiteDimensional
  have h_ideal_hyp_58 : A ⊔ SchemesCurvesNs922 = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) :=
      polynomial_rings_eq_lem_148 ▸ Subfield.mem_top y
    refine (Subfield.closure_le (t := (A ⊔ SchemesCurvesNs922).toSubfield)).2 ?_ hy
    rintro y (⟨a, rfl⟩ | ⟨x, rfl⟩)
    · exact (le_sup_right : SchemesCurvesNs922 ≤ A ⊔ SchemesCurvesNs922) ⟨a, rfl⟩
    · exact (le_sup_left : A ≤ A ⊔ SchemesCurvesNs922) ⟨x, rfl⟩
  have hsup : A.toSubalgebra ⊔ (IsScalarTower.toAlgHom K L E').range = ⊤ := by
    rw [← AlgHom.fieldRange_toSubalgebra, ← IntermediateField.sup_toSubalgebra_of_isAlgebraic_right,
      h_ideal_hyp_58, IntermediateField.top_toSubalgebra]
  let Φ := hdis.mulMapLeftOfSupEqTop hsup
  have hΦ : ∀ (u : A.toSubalgebra) (v : (IsScalarTower.toAlgHom K L E').range),
      Φ (u ⊗ₜ[K] v) = (u : E') * v := fun _ _ => rfl
  let eL := AlgEquiv.ofInjective (IsScalarTower.toAlgHom K L E') (algebraMap L E').injective
  let h_eq_hyp_9800 := eL.symm.trans (γ.trans eL)
  let T := Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[K] A) h_eq_hyp_9800
  refine ⟨Φ.symm.toRingEquiv.trans (T.toRingEquiv.trans Φ.toRingEquiv), fun x => ?_, fun a => ?_⟩
  · have h1 : Φ.symm (φ x) =
        (⟨φ x, x, rfl⟩ : A) ⊗ₜ[K] (1 : (IsScalarTower.toAlgHom K L E').range) := by
      rw [AlgEquiv.symm_apply_eq, hΦ]
      simp
    simp only [RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv, h1]
    simp only [T, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
    rw [hΦ]
    simp
  · have h1 : Φ.symm (algebraMap L E' a) = (1 : A) ⊗ₜ[K] eL a := by
      rw [AlgEquiv.symm_apply_eq, hΦ]
      simp only [OneMemClass.coe_one, one_mul]
      rfl
    simp only [RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv, h1]
    simp only [T, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
    rw [hΦ]
    simp [h_eq_hyp_9800, eL]
    rfl


theorem artin_galois_eq_lem_452 : IsArtinGaloisExistsPred430 := by
  intro K L E E' _ _ _ _ _ _ _ _ φ h γ
  obtain ⟨hsq, hli, polynomial_rings_eq_lem_148⟩ := h
  refine artin_galois_eq_of_lin_indep_lem_2 φ hsq ?_ polynomial_rings_eq_lem_148 γ
  intro n x hx
  have e1 : (algebraMap K E).toAlgebra = ‹Algebra K E› := Algebra.algebra_ext _ _ fun _ => rfl
  have e2 : (algebraMap L E').toAlgebra = ‹Algebra L E'› := Algebra.algebra_ext _ _ fun _ => rfl
  have h := hli n x
  rw [e1, e2] at h
  exact h hx

end Arithmetic2.AbelianHeights
