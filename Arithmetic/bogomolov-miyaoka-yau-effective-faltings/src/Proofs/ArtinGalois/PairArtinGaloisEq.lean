import Proofs.ArtinGalois.PairBirational
import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearLe
import Proofs.ArtinGalois.ArtinGaloisNs486Iff112

namespace Arithmetic2.CoreArithmeticNs3662.Pair

open Module IntermediateField

theorem artin_galois_eq_lem_8684 : IsArtinGaloisEqPred490 := by
  intro hL k F _ _ _ _ E U hU IsPolyCoeffNatDegLePred6 h2
  by_contra coeff_ne_zero_of_val_lem
  have : Module.Finite k U := Module.finite_of_finrank_pos (by omega)
  obtain ⟨u₀, h_step_hyp_3126, h_ne_zero_hyp_810⟩ : ∃ u ∈ U, u ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot fun h => by
    rw [h, finrank_bot] at h2
    omega
  obtain ⟨u₁, h_step_hyp_29866, hu₁⟩ : ∃ u₁ ∈ U, u₁ ∉ Submodule.span k {u₀} := by
    by_contra h
    push Not at h
    have hle := Submodule.finrank_mono (show U ≤ Submodule.span k {u₀} from h)
    rw [finrank_span_singleton h_ne_zero_hyp_810] at hle
    omega
  have h_step_hyp_888 : ∀ u ∈ U, u / u₀ ∈ adjoin k {f | ∃ u ∈ U, ∃ u' ∈ U, f = u / u'} :=
    fun u hu => subset_adjoin _ _ ⟨u, hu, u₀, h_step_hyp_3126, rfl⟩
  have hbot : adjoin k {f | ∃ u ∈ U, ∃ u' ∈ U, f = u / u'} ≠ ⊥ := by
    intro hb
    have h1 := h_step_hyp_888 u₁ h_step_hyp_29866
    rw [hb, mem_bot] at h1
    obtain ⟨c, hc⟩ := h1
    apply hu₁
    have hu : u₁ = c • u₀ := by rw [Algebra.smul_def, hc, div_mul_cancel₀ _ h_ne_zero_hyp_810]
    rw [hu]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u₀)
  set F₀ := adjoin k {f | ∃ u ∈ U, ∃ u' ∈ U, f = u / u'} with hF₀
  obtain ⟨h_mem_hyp_2336, hfin⟩ := hL.val_fld_4124 k F F₀ hbot
  have he : 2 ≤ finrank F₀ F := by
    have h1 : 0 < finrank F₀ F := Module.finrank_pos
    have h_eq_hyp_8490 : finrank F₀ F ≠ 1 := fun h => coeff_ne_zero_of_val_lem (finrank_eq_one_iff_eq_top.mp h)
    omega
  set D : SchemesCurvesNs8 k F := E + core_arithmetic_eq_lem_300 k u₀ with hD
  have h_submodule_eq_hyp_14 : ∀ Q, D Q = E Q + Q.nat_deg_exists_lem u₀ := fun Q => by
    rw [hD, Finsupp.add_apply, supp_eq_lem hL.val_fld_6160 h_ne_zero_hyp_810]
  have h_le_hyp_8260 : ∀ u ∈ U, u ≠ 0 → ∀ Q : Place k F, -E Q ≤ Q.nat_deg_exists_lem u := fun u hu hu0 Q =>
    (Q.matrix_linear_iff_lem_570 hu0).mp ((hL.val_fld_2362 k F E u).mp (hU hu) Q)
  have h_log_abs_le_hyp_18 : ∀ Q, 0 ≤ D Q := fun Q => by
    rw [h_submodule_eq_hyp_14]
    have := h_le_hyp_8260 u₀ h_step_hyp_3126 h_ne_zero_hyp_810 Q
    omega
  have h_tot_deg_le_hyp_78 : D.deg_ne_lem = E.deg_ne_lem := by rw [hD, SchemesCurvesNs8.witt_subspace_le_lem_1044, hL.val_fld_6542 k F u₀ h_ne_zero_hyp_810, add_zero]
  have hinj : Function.Injective (LinearMap.mulRight k u₀⁻¹ : F →ₗ[k] F) :=
    mul_left_injective₀ (inv_ne_zero h_ne_zero_hyp_810)
  set V := U.map (LinearMap.mulRight k u₀⁻¹) with hV
  have h_finrank_hyp_66 : finrank k V = finrank k U :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj U)).symm
  have h_subset_hyp_122 : ∀ v ∈ V, v ∈ F₀ := by
    rintro v ⟨u, hu, rfl⟩
    simpa [div_eq_mul_inv] using h_step_hyp_888 u hu
  have h_step_hyp_26468 : V ≤ matrixDef_200 k D := by
    rintro v ⟨u, hu, rfl⟩
    rw [hL.val_fld_2362 k F]
    intro Q
    by_cases hu0 : u = 0
    · simp only [hu0, LinearMap.mulRight_apply, zero_mul]
      exact Or.inl rfl
    refine Or.inr ?_
    change -(D Q) ≤ Q.nat_deg_exists_lem (u * u₀⁻¹)
    rw [hL.val_eq_lem_308 k F Q _ _ hu0 (inv_ne_zero h_ne_zero_hyp_810), Q.artin_galois_eq_lem_9850 hL.val_eq_lem_308 h_ne_zero_hyp_810, h_submodule_eq_hyp_14]
    have := h_le_hyp_8260 u hu hu0 Q
    omega
  obtain ⟨E₀, h_step_hyp_12030, h_step_hyp_22410, h_step_hyp_20358⟩ := ArtinGaloisNs486.val_iff_lem_112 F₀ hL D h_log_abs_le_hyp_18
  have h_step_hyp_38376 := ArtinGaloisNs486.finrank_le_of_submodule_lem_22 F₀ hL D E₀ h_step_hyp_22410 V h_subset_hyp_122 h_step_hyp_26468
  have hdim := hL.val_fld_3262 k F₀ E₀ h_step_hyp_12030
  have h_le_hyp_7282 : (2 : ℤ) * E₀.deg_ne_lem ≤ finrank F₀ F * E₀.deg_ne_lem :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast he) h_step_hyp_12030
  rw [h_finrank_hyp_66] at h_step_hyp_38376
  have h_eq_hyp_1992 : (finrank k U : ℤ) ≤ finrank k (matrixDef_200 k E₀) := by exact_mod_cast h_step_hyp_38376
  omega

end Arithmetic2.CoreArithmeticNs3662.Pair
