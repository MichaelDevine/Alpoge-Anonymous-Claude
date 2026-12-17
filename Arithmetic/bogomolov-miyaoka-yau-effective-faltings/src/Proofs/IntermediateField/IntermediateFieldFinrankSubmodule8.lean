import Proofs.Galois.GaloisIntermediateFieldValuation4
import Proofs.Submodule.SubmoduleLocalRingAlgHom
import Proofs.IntermediateField.IntermediateFieldFinrankSubmoduleLe5

namespace aux_sym_5167.AuxNs6291.Pair

open Module IntermediateField

theorem aux_lem_27379 : auxDef_3131 := by
  intro hL k F _ _ _ _ E U hU aux_sym_8921 h2
  by_contra aux_sym_8036
  have : Module.Finite k U := Module.finite_of_finrank_pos (by omega)
  obtain ⟨u₀, h_step_2702, h_step_22970⟩ : ∃ u ∈ U, u ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot fun h => by
    rw [h, finrank_bot] at h2
    omega
  obtain ⟨u₁, h_step_26376, hu₁⟩ : ∃ u₁ ∈ U, u₁ ∉ Submodule.span k {u₀} := by
    by_contra h
    push Not at h
    have hle := Submodule.finrank_mono (show U ≤ Submodule.span k {u₀} from h)
    rw [finrank_span_singleton h_step_22970] at hle
    omega
  have h_step_735 : ∀ u ∈ U, u / u₀ ∈ adjoin k {f | ∃ u ∈ U, ∃ u' ∈ U, f = u / u'} :=
    fun u hu => subset_adjoin _ _ ⟨u, hu, u₀, h_step_2702, rfl⟩
  have hbot : adjoin k {f | ∃ u ∈ U, ∃ u' ∈ U, f = u / u'} ≠ ⊥ := by
    intro hb
    have h1 := h_step_735 u₁ h_step_26376
    rw [hb, mem_bot] at h1
    obtain ⟨c, hc⟩ := h1
    apply hu₁
    have hu : u₁ = c • u₀ := by rw [Algebra.smul_def, hc, div_mul_cancel₀ _ h_step_22970]
    rw [hu]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u₀)
  set F₀ := adjoin k {f | ∃ u ∈ U, ∃ u' ∈ U, f = u / u'} with hF₀
  obtain ⟨h_step_30410, hfin⟩ := hL.fld_1821 k F F₀ hbot
  have he : 2 ≤ finrank F₀ F := by
    have h1 : 0 < finrank F₀ F := Module.finrank_pos
    have h_step_48525 : finrank F₀ F ≠ 1 := fun h => aux_sym_8036 (finrank_eq_one_iff_eq_top.mp h)
    omega
  set D : AuxNs84 k F := E + aux_decl_448 k u₀ with hD
  have h_step_36950 : ∀ Q, D Q = E Q + Q.aux_sym_61 u₀ := fun Q => by
    rw [hD, Finsupp.add_apply, aux_sym_171 hL.fld_2726 h_step_22970]
  have h_step_29637 : ∀ u ∈ U, u ≠ 0 → ∀ Q : aux_sym_9762 k F, -E Q ≤ Q.aux_sym_61 u := fun u hu hu0 Q =>
    (Q.aux_iff_lem_967 hu0).mp ((hL.aux_sym_3971 k F E u).mp (hU hu) Q)
  have h_step_46850 : ∀ Q, 0 ≤ D Q := fun Q => by
    rw [h_step_36950]
    have := h_step_29637 u₀ h_step_2702 h_step_22970 Q
    omega
  have h_step_44953 : D.aux_sym_377 = E.aux_sym_377 := by rw [hD, AuxNs84.aux_lem_25787, hL.fld_2902 k F u₀ h_step_22970, add_zero]
  have hinj : Function.Injective (LinearMap.mulRight k u₀⁻¹ : F →ₗ[k] F) :=
    mul_left_injective₀ (inv_ne_zero h_step_22970)
  set V := U.map (LinearMap.mulRight k u₀⁻¹) with hV
  have h_step_51279 : finrank k V = finrank k U :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj U)).symm
  have h_step_22745 : ∀ v ∈ V, v ∈ F₀ := by
    rintro v ⟨u, hu, rfl⟩
    simpa [div_eq_mul_inv] using h_step_735 u hu
  have h_step_23407 : V ≤ aux_sym_2217 k D := by
    rintro v ⟨u, hu, rfl⟩
    rw [hL.aux_sym_3971 k F]
    intro Q
    by_cases hu0 : u = 0
    · simp only [hu0, LinearMap.mulRight_apply, zero_mul]
      exact Or.inl rfl
    refine Or.inr ?_
    change -(D Q) ≤ Q.aux_sym_61 (u * u₀⁻¹)
    rw [hL.aux_sym_7194 k F Q _ _ hu0 (inv_ne_zero h_step_22970), Q.aux_eq_lem_15486 hL.aux_sym_7194 h_step_22970, h_step_36950]
    have := h_step_29637 u hu hu0 Q
    omega
  obtain ⟨E₀, h_step_10598, h_step_19811, h_step_18014⟩ := AuxNs1250.aux_lem_6134 F₀ hL D h_step_46850
  have h_step_33882 := AuxNs1250.finrank_le_of_submodule_lem_12 F₀ hL D E₀ h_step_19811 V h_step_22745 h_step_23407
  have hdim := hL.fld_1456 k F₀ E₀ h_step_10598
  have h_step_26089 : (2 : ℤ) * E₀.aux_sym_377 ≤ finrank F₀ F * E₀.aux_sym_377 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast he) h_step_10598
  rw [h_step_51279] at h_step_33882
  have h_step_11222 : (finrank k U : ℤ) ≤ finrank k (aux_sym_2217 k E₀) := by exact_mod_cast h_step_33882
  omega

end aux_sym_5167.AuxNs6291.Pair
