import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428MatrixLinear320
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric

variable {g : ℕ}

private theorem card_eq_lem_664 (M : ℕ) (T : Finset (MatrixLinearNs1568 g M)) (τ τ' : ArtinGaloisNs1088 g) (s : ℂ)
    (h : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ' = s • matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) : polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ' = s ^ T.card * polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ := by
  unfold polynomial_rings_prop_of_mvpoly_poly_lem_412
  rw [h]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const]

private theorem analytic_eq_lem_14 (val_fld_3542 : IsComplexAnalyticEqPred322) (M : ℕ) (c : MatrixLinearNs1568 g M) :
    AnalyticOnNhd ℂ (fun v : complexAnalyticDef_90 g => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v) c) (ArtinGaloisNs2080 g) :=
  (val_fld_3542 g fun i => ((c i : ℕ) : ℚ) / M).1.1

private theorem analytic_eq_lem_32 (val_fld_3542 : IsComplexAnalyticEqPred322) (M : ℕ) (T : Finset (MatrixLinearNs1568 g M)) :
    AnalyticOnNhd ℂ (fun v : complexAnalyticDef_90 g => polynomial_rings_prop_of_mvpoly_poly_lem_412 M T (sym v)) (ArtinGaloisNs2080 g) := fun v core_arithmetic_eq_lem_15176 => by
  unfold polynomial_rings_prop_of_mvpoly_poly_lem_412
  exact Finset.analyticAt_fun_prod T fun c _ => analytic_eq_lem_14 val_fld_3542 M c v core_arithmetic_eq_lem_15176

private theorem cont_eq_lem_26 (val_fld_3542 : IsComplexAnalyticEqPred322) (M : ℕ) :
    ContinuousOn (fun v : complexAnalyticDef_90 g => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v)) (ArtinGaloisNs2080 g) :=
  continuousOn_pi.2 fun c => (analytic_eq_lem_14 val_fld_3542 M c).continuousOn

private theorem cont_eq_lem_198 : Continuous (mvpolyPolySuppDef_10 (g := g)) := by
  unfold mvpolyPolySuppDef_10
  fun_prop

theorem card_eq_lem_144 : IsCoreArithmeticEqPred1496 := by
  intro a2 loc core_arithmetic_eq_lem_9840 complex_analytic_mem_lem_50 prop_fld_68 val_fld_3542 abelian_heights_eq_lem_2914 g M 𝒯 hL c₀ T hT
  have hcard : T.card = 4 ^ g := by
    obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := id hL
    exact hB.card T hT
  refine ⟨⟨artin_galois_exists_of_submodule_lem g M, towerBound M c₀ T, complexAnalyticDef_102 M c₀ T, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · have h1 := (analytic_eq_lem_14 val_fld_3542 M c₀).continuousOn
    have h2 := (analytic_eq_lem_32 val_fld_3542 M T).continuousOn
    have h := (h1.mul h2).isOpen_inter_preimage (prop_fld_68 g).1 (isOpen_compl_singleton (x := (0 : ℂ)))
    convert h using 1
    ext v
    simp only [towerBound, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_singleton_iff,
      Pi.mul_apply, mul_ne_zero_iff]
  · intro γ _ v core_arithmetic_eq_lem_15176
    exact ((core_arithmetic_eq_lem_9840 g).2.2.2 γ v core_arithmetic_eq_lem_15176.1).1
  · intro γ hγ v core_arithmetic_eq_lem_15176
    obtain ⟨h_mem_hyp_70, h0, hχ⟩ := core_arithmetic_eq_lem_15176
    have hd := (core_arithmetic_eq_lem_9840 g).2.2.2 γ v h_mem_hyp_70
    have hsym : sym (complexAnalyticDef_36 γ v) = arithmeticAction γ.1 (sym v) := ((complex_analytic_mem_lem_50 g v).2 γ hd.1).2.1
    obtain ⟨s, hs, artin_galois_eq_lem_4258⟩ := ((a2 g M 𝒯 hL).1 γ).1 hγ (sym v) h_mem_hyp_70
    have hn : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym (complexAnalyticDef_36 γ v)) = s • matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v) := by rw [hsym, artin_galois_eq_lem_4258]
    have hχ' := card_eq_lem_664 M T _ _ s hn
    have hc0 : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym (complexAnalyticDef_36 γ v)) c₀ = s * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v) c₀ := by rw [hn]; rfl
    refine ⟨⟨hd.2.1, ?_, ?_⟩, ?_⟩
    · rw [hc0]; exact mul_ne_zero hs h0
    · rw [hχ']; exact mul_ne_zero (pow_ne_zero _ hs) hχ
    · funext j
      cases j with
      | none =>
        simp only [complexAnalyticDef_102, Option.elim, hc0, hχ', hcard]
        rw [mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ hs)]
      | some c =>
        simp only [complexAnalyticDef_102, Option.elim, artin_galois_eq_lem_56, hn, Pi.smul_apply, smul_eq_mul]
        rw [mul_div_mul_left _ _ hs]
  · intro v core_arithmetic_eq_lem_15176
    obtain ⟨h_mem_hyp_70, h0, hχ⟩ := core_arithmetic_eq_lem_15176
    rw [analyticAt_pi_iff]
    intro j
    cases j with
    | none =>
      exact ((analytic_eq_lem_14 val_fld_3542 M c₀ v h_mem_hyp_70).pow _).div (analytic_eq_lem_32 val_fld_3542 M T v h_mem_hyp_70) hχ
    | some c =>
      exact (analytic_eq_lem_14 val_fld_3542 M c v h_mem_hyp_70).div (analytic_eq_lem_14 val_fld_3542 M c₀ v h_mem_hyp_70) h0
  · intro v core_arithmetic_eq_lem_15176
    obtain ⟨f, hf⟩ := abelian_heights_eq_lem_2914 g M 𝒯 hL c₀ v core_arithmetic_eq_lem_15176.1 core_arithmetic_eq_lem_15176.2.1
    exact ⟨fun p => some (f p), hf⟩
  · intro K hK
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
    set R : ℝ := max R₀ 1
    have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
    obtain ⟨K₀, h_subset_hyp_60, h_step_hyp_3606, hK₀⟩ := loc g M 𝒯 hL (R ^ (4 ^ g + 1))⁻¹ (by positivity)
    have hS : IsCompact (mvpolyPolySuppDef_10 '' K₀) := h_step_hyp_3606.image cont_eq_lem_198
    have h_eq_hyp_1224 : mvpolyPolySuppDef_10 '' K₀ ⊆ ArtinGaloisNs2080 g := by
      rintro _ ⟨τ, hτ, rfl⟩
      show sym (mvpolyPolySuppDef_10 τ) ∈ absDef_314 g
      rw [(core_arithmetic_eq_lem_9840 g).1 τ (h_subset_hyp_60 hτ)]
      exact h_subset_hyp_60 hτ
    let F : complexAnalyticDef_90 g → ℝ := fun w => (R * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym w) c₀‖ - ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym w)‖) ⊓
      (R * ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T (sym w)‖ - ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym w) c₀‖ ^ 4 ^ g)
    have hF : ContinuousOn F (ArtinGaloisNs2080 g) := by
      have h1 := (analytic_eq_lem_14 val_fld_3542 M c₀).continuousOn
      have h2 := (analytic_eq_lem_32 val_fld_3542 M T).continuousOn
      have h3 := cont_eq_lem_26 val_fld_3542 M (g := g)
      exact ContinuousOn.inf ((continuousOn_const.mul h1.norm).sub h3.norm)
        ((continuousOn_const.mul h2.norm).sub (h1.norm.pow _))
    refine ⟨mvpolyPolySuppDef_10 '' K₀ ∩ F ⁻¹' Set.Ici 0, ?_, ?_, ?_⟩
    · rintro w ⟨hw, h_step_hyp_10708⟩
      have hwH := h_eq_hyp_1224 hw
      simp only [F, Set.mem_preimage, Set.mem_Ici, le_inf_iff, sub_nonneg] at h_step_hyp_10708
      obtain ⟨hθ, hχ⟩ := h_step_hyp_10708
      have coeff_ne_zero_of_val_lem : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym w) ≠ 0 := (a2 g M 𝒯 hL).2.2.2.1 (sym w) hwH
      have h0 : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym w) c₀ ≠ 0 := by
        intro h
        rw [h, norm_zero, mul_zero] at hθ
        exact coeff_ne_zero_of_val_lem (norm_le_zero_iff.1 hθ)
      refine ⟨hwH, h0, fun h => ?_⟩
      rw [h, norm_zero, mul_zero] at hχ
      have hz : ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym w) c₀‖ ^ 4 ^ g = 0 := le_antisymm hχ (by positivity)
      exact h0 (norm_eq_zero.1 ((pow_eq_zero_iff').1 hz).1)
    · exact hS.of_isClosed_subset
        (ContinuousOn.preimage_isClosed_of_isClosed (hF.mono h_eq_hyp_1224) hS.isClosed isClosed_Ici)
        Set.inter_subset_left
    · intro v core_arithmetic_eq_lem_15176 hxK
      obtain ⟨h_mem_hyp_70, h0, hχ⟩ := core_arithmetic_eq_lem_15176
      have hb : ∀ j, ‖complexAnalyticDef_102 M c₀ T v j‖ ≤ R := fun j =>
        (norm_le_pi_norm _ j).trans ((hR₀ _ hxK).trans (le_max_left _ _))
      have hθ : ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v)‖ ≤ R * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v) c₀‖ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => ?_
        have := hb (some c)
        simp only [complexAnalyticDef_102, Option.elim, artin_galois_eq_lem_56, norm_div] at this
        rwa [div_le_iff₀ (norm_pos_iff.2 h0)] at this
      have h_norm_hyp_126 : ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v) c₀‖ ^ 4 ^ g ≤ R * ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T (sym v)‖ := by
        have := hb none
        simp only [complexAnalyticDef_102, Option.elim, norm_div, norm_pow] at this
        rwa [div_le_iff₀ (norm_pos_iff.2 hχ)] at this
      have hε : (R ^ (4 ^ g + 1))⁻¹ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v)‖ ^ 4 ^ g ≤ ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T (sym v)‖ := by
        rw [inv_mul_le_iff₀ (by positivity)]
        calc ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v)‖ ^ 4 ^ g ≤ (R * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v) c₀‖) ^ 4 ^ g :=
              pow_le_pow_left₀ (norm_nonneg _) hθ _
          _ = R ^ 4 ^ g * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v) c₀‖ ^ 4 ^ g := mul_pow _ _ _
          _ ≤ R ^ 4 ^ g * (R * ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T (sym v)‖) :=
              mul_le_mul_of_nonneg_left h_norm_hyp_126 (by positivity)
          _ = R ^ (4 ^ g + 1) * ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T (sym v)‖ := by ring
      obtain ⟨γ, hγ, τ', h_step_hyp_13382, hτ⟩ := hK₀ T hT (sym v) h_mem_hyp_70 hε
      have h_eq_hyp_5902 := h_subset_hyp_60 h_step_hyp_13382
      have hw : sym (mvpolyPolySuppDef_10 τ') = τ' := (core_arithmetic_eq_lem_9840 g).1 τ' h_eq_hyp_5902
      have hwH : mvpolyPolySuppDef_10 τ' ∈ ArtinGaloisNs2080 g := by
        show sym (mvpolyPolySuppDef_10 τ') ∈ absDef_314 g
        rw [hw]
        exact h_eq_hyp_5902
      have hact : complexAnalyticDef_36 γ (mvpolyPolySuppDef_10 τ') = v := by
        unfold complexAnalyticDef_36
        rw [hw, ← hτ]
        exact ((core_arithmetic_eq_lem_9840 g).2.1 v).1
      refine ⟨γ⁻¹, inv_mem hγ, ?_⟩
      have hinv : complexAnalyticDef_36 γ⁻¹ v = mvpolyPolySuppDef_10 τ' := by
        rw [← hact, ← ((core_arithmetic_eq_lem_9840 g).2.2.2 γ (mvpolyPolySuppDef_10 τ') hwH).2.2.2 γ⁻¹, inv_mul_cancel, (core_arithmetic_eq_lem_9840 g).2.2.1 _ hwH]
      rw [hinv]
      obtain ⟨s, hs, artin_galois_eq_lem_4258⟩ := ((a2 g M 𝒯 hL).1 γ).1 hγ τ' h_eq_hyp_5902
      rw [← hτ] at artin_galois_eq_lem_4258
      have hχs := card_eq_lem_664 M T _ _ s artin_galois_eq_lem_4258
      have hs0 : 0 < ‖s‖ := norm_pos_iff.2 hs
      refine ⟨⟨τ', h_step_hyp_13382, rfl⟩, ?_⟩
      simp only [F, Set.mem_preimage, Set.mem_Ici, le_inf_iff, sub_nonneg]
      rw [hw]
      rw [artin_galois_eq_lem_4258, norm_smul, Pi.smul_apply, smul_eq_mul, norm_mul] at hθ
      rw [artin_galois_eq_lem_4258, hχs, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, norm_pow, hcard, mul_pow] at h_norm_hyp_126
      constructor
      · refine le_of_mul_le_mul_left ?_ hs0
        calc ‖s‖ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ'‖ ≤ R * (‖s‖ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ' c₀‖) := hθ
          _ = ‖s‖ * (R * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ' c₀‖) := by ring
      · refine le_of_mul_le_mul_left ?_ (pow_pos hs0 (4 ^ g))
        calc ‖s‖ ^ 4 ^ g * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ' c₀‖ ^ 4 ^ g ≤ R * (‖s‖ ^ 4 ^ g * ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ'‖) := h_norm_hyp_126
          _ = ‖s‖ ^ 4 ^ g * (R * ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ'‖) := by ring

end MatrixLinearNs2372.MatrixLinearNs1428
