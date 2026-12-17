import Proofs.WittVector.WittNumberFieldPlace4
import Proofs.NumberField.NumberFieldMvpolyMatrix6

namespace aux_sym_5167.D
open NumberField Polynomial aux_sym_4249
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

def auxDef_9253 (cg ci : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ := cg a N d + ci a N d

theorem of_mvpoly_ring_hom_lem_14 {R S ι : Type} [CommSemiring R] [CommSemiring S] {f : R →+* S}
    (hf : Function.Injective f) {φ : MvPolynomial ι R} {n : ℕ} (h : (MvPolynomial.map f φ).IsHomogeneous n) :
    φ.IsHomogeneous n := fun d hd => h (by rwa [MvPolynomial.coeff_map, ne_eq, map_eq_zero_iff f hf])

theorem AuxNs6769.aux_lem_3786 {R K : Type} [CommRing R] [Field K] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : AuxNs6769 a N G) (φ : R →+* K) : AuxNs781 a N (G.map (MvPolynomial.map φ)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.deg]
  hom i hi := by
    rw [Polynomial.coeff_map]
    exact (hG.hom i hi).map φ

theorem mvpoly_eq_of_witt_number_field_lem {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (aux_sym_7932 p)) (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    wittNumberFieldMvpolyDef_8 σ G = G.map (MvPolynomial.map (aux_decl_983.comp σ)) := by
  rw [wittNumberFieldMvpolyDef_8, Polynomial.map_map]
  congr 1
  ext <;> simp

theorem aux_lem_9876 {cg ci : ℕ → ℕ → ℕ → ℕ} (hg : wittNumberFieldMvpolyDef_18 cg) (hi : wittNumberFieldMvpolyDef ci) :
    wittNumberFieldMvpolyDef_21 (auxDef_9253 cg ci) := by
  intro a N d F _ _ hd aux_sym_5294 α₁ β₁ h_step_20242 Λ hΛ h_step_41516 h_step_9309 aux_sym_3145 aux_sym_4071 h_step_45747 h_step_38914 aux_sym_446
  obtain ⟨aux_sym_4126, h_step_6029, h_step_3372, h_step_34136⟩ := hg a N d F hd aux_sym_5294 α₁ β₁ h_step_20242 Λ hΛ h_step_41516 h_step_9309 aux_sym_3145 aux_sym_4071 h_step_45747 h_step_38914 aux_sym_446
  obtain ⟨Ei, h_step_53596, h_step_6218, h_step_53282⟩ := hi a N d F hd aux_sym_5294 α₁ β₁ h_step_20242 Λ hΛ h_step_41516 h_step_9309 aux_sym_3145 aux_sym_4071
  refine ⟨aux_sym_4126 * Ei, mul_ne_zero h_step_6029 h_step_53596, ?_, fun p _ σ h_step_43532 hkp => ?_⟩
  · calc aux_sym_17 (aux_sym_4126 * Ei) ≤ aux_sym_17 aux_sym_4126 + aux_sym_17 Ei := aux_sym_349.aux_le_lem_3195 _ _
      _ ≤ cg a N d * (1 + Λ) + ci a N d * (1 + Λ) := add_le_add h_step_3372 h_step_6218
      _ = (auxDef_9253 cg ci a N d : ℝ) * (1 + Λ) := by
        simp only [auxDef_9253, Nat.cast_add]
        ring
  · have hpg : ¬ (p : ℤ) ∣ aux_sym_4126 := fun h => h_step_43532 (dvd_mul_of_dvd_left h Ei)
    have hpi : ¬ (p : ℤ) ∣ Ei := fun h => h_step_43532 (dvd_mul_of_dvd_right h aux_sym_4126)
    have aux_sym_6910 : h_step_20242.IsHomogeneous (a - 1) :=
      of_mvpoly_ring_hom_lem_14 (IsFractionRing.injective (𝓞 F) F) h_step_9309.aux_sym_6910
    refine ⟨h_step_9309.a1, h_step_9309.N2, ?_, aux_sym_6910.map _, h_step_53282 p σ hpi hkp, h_step_34136 p σ hpg hkp⟩
    rw [mvpoly_eq_of_witt_number_field_lem]
    exact h_step_41516.aux_lem_3786 _

end aux_sym_5167.D
