import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291.AuxNs834.DerivationLaurentNs3

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (P : aux_sym_9762 k F)

omit [AuxNs699 k F] in
private theorem aux_eq_zero_lem_1343 {z x : F} {i : ℤ} (hi : i < P.aux_sym_61 x) : P.aux_decl_4 z i x = 0 := by
  unfold aux_sym_9762.aux_decl_4
  simp [hi]

omit [AuxNs699 k F] in
theorem coeff_eq_of_laurent_alg_hom_lem_4 {z : F} (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.aux_decl_412 z f)
    (x : F) (i : ℤ) : (φ x).coeff i = P.aux_decl_4 z i x := by
  have hb : BddBelow (Function.support fun j => P.aux_decl_4 z j x) := by
    refine ⟨P.aux_sym_61 x, fun j hj => ?_⟩
    by_contra h
    exact hj (aux_eq_zero_lem_1343 P (not_le.mp h))
  have h_step_35415 : (Function.support fun j => P.aux_decl_4 z j x).IsPWO := hb.isWF.isPWO
  rw [hφ x]
  unfold aux_sym_9762.aux_decl_412
  simp [h_step_35415]

theorem aux_iff_lem_47 (hO : auxDef_5980) (h_step_7053 : auxDef_6227) {z : F} (hz : P.aux_sym_61 z = 1)
    (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.aux_decl_412 z f) (x : F) :
    x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0 := by
  rw [h_step_7053 k F P x]
  constructor
  · rintro (h | h) i hi
    · rw [h, map_zero, HahnSeries.coeff_zero]
    · rw [coeff_eq_of_laurent_alg_hom_lem_4 P φ hφ]
      exact aux_eq_zero_lem_1343 P (by omega)
  · intro h
    by_cases hx : x = 0
    · exact Or.inl hx
    · refine Or.inr (not_lt.mp fun hlt => (hO k F P z x hz hx).2 ?_)
      rw [← coeff_eq_of_laurent_alg_hom_lem_4 P φ hφ]
      exact h _ hlt

private noncomputable def derivationDef_56 (D : Derivation k F F) : Derivation ℤ F F :=
  Derivation.mk' D.toLinearMap.toAddMonoidHom.toIntLinearMap fun a b => D.leibniz a b

omit [AuxNs699 k F] in
private theorem eq_of_derivation_lem_209 (D : Derivation k F F) (x : F) :
    derivationDef_56 D x = D x := rfl

theorem aux_lem_21649 (hD : derivationAlgHomFinsetDef) {z : F} (hz : P.aux_sym_61 z = 1)
    (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.aux_decl_412 z f) (Φ : Frame k F) :
    ∃ δ : Derivation k F F, δ z = 1 ∧ (∀ w ∈ P.R, δ w ∈ P.R) ∧ ∀ h, Φ.D h / Φ.D z = δ h := by
  have h_step_8365 : ∀ j : ℤ, P.aux_decl_4 z j (0 : F) = 0 := fun j => by
    rw [← coeff_eq_of_laurent_alg_hom_lem_4 P φ hφ, map_zero, HahnSeries.coeff_zero]
  have hDz : Φ.D z ≠ 0 := by
    intro h0
    have hb : ∀ c : k, derivationDef_56 Φ.D (algebraMap k F c) =
        algebraMap k F ((0 : Derivation ℤ k k) c) := fun c => by
      rw [eq_of_derivation_lem_209, Derivation.map_algebraMap, Derivation.zero_apply, map_zero]
    have h := (hD k F P z (derivationDef_56 Φ.D) 0 hz hb).2 Φ.x 0
    rw [eq_of_derivation_lem_209, Φ.hD, eq_of_derivation_lem_209, h0] at h
    simp only [h_step_8365, zero_mul, Finset.sum_const_zero, Derivation.zero_apply, add_zero] at h
    rw [← coeff_eq_of_laurent_alg_hom_lem_4 P φ hφ, map_one, HahnSeries.coeff_one] at h
    simp at h
  let δ : Derivation k F F := Derivation.mk' (LinearMap.mulLeft k (Φ.D z)⁻¹ ∘ₗ Φ.D.toLinearMap)
    fun a b => by
      change (Φ.D z)⁻¹ * Φ.D (a * b) = a • ((Φ.D z)⁻¹ * Φ.D b) + b • ((Φ.D z)⁻¹ * Φ.D a)
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
  have hδ : ∀ h, δ h = (Φ.D z)⁻¹ * Φ.D h := fun h => rfl
  refine ⟨δ, by rw [hδ, inv_mul_cancel₀ hDz], ?_, fun h => by rw [hδ, div_eq_inv_mul]⟩
  have hb : ∀ c : k, derivationDef_56 δ (algebraMap k F c) =
      algebraMap k F ((0 : Derivation ℤ k k) c) := fun c => by
    rw [eq_of_derivation_lem_209, Derivation.map_algebraMap, Derivation.zero_apply, map_zero]
  have h1 := (hD k F P z (derivationDef_56 δ) 0 hz hb).1
  intro w hw
  have aux_sym_10234 : derivationDef_56 δ z ∈ P.R := by
    rw [eq_of_derivation_lem_209, hδ, inv_mul_cancel₀ hDz]
    exact P.R.one_mem
  exact h1.2 aux_sym_10234 w hw

end aux_sym_5167.AuxNs6291.AuxNs834.DerivationLaurentNs3
