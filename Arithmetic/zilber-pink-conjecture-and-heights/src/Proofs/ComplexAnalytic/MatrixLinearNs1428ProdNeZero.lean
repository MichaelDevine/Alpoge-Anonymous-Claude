import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428MvpolyPolyCard
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem prod_ne_zero_lem_12 {A κ : Type} {θ : A → κ → ℂ} (c₀ : κ) (𝒰 : Finset κ) {T T' : A} (h : ConvexMeasureNs1122 (θ T) (θ T')) :
    (∏ k ∈ 𝒰, θ T k ≠ 0 → ∏ k ∈ 𝒰, θ T' k ≠ 0) ∧ cardProdDef θ c₀ 𝒰 T' = cardProdDef θ c₀ 𝒰 T := by
  obtain ⟨s, hs, h⟩ := h
  have h1 : ∏ k ∈ 𝒰, θ T' k = s ^ 𝒰.card * ∏ k ∈ 𝒰, θ T k := by
    simp only [h, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const]
  refine ⟨fun h0 => h1 ▸ mul_ne_zero (pow_ne_zero _ hs) h0, funext ?_⟩
  rintro (_ | k)
  · show θ T' c₀ ^ _ / _ = θ T c₀ ^ _ / _
    rw [h1, h, Pi.smul_apply, smul_eq_mul, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ hs)]
  · show θ T' k / θ T' c₀ = θ T k / θ T c₀
    rw [h, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hs]

theorem complex_analytic_eq_lem_298 : IsComplexAnalyticEqPred126 := by
  intro sqrtNormIntegralDef core_arithmetic_iff_lem_756 h_step_hyp_48392 det_ne_zero_lem_60 h_step_hyp_42168 complex_analytic_mem_lem_50 coreArithmeticDef_2492 cl complex_analytic_eq_lem_702 linear_recurrence_iff_lem_14 IsMatrixLinearLePred76 g r M c 𝒯 hG
  classical
  have hB := coreArithmeticDef_2492 g r M c 𝒯 hG
  obtain ⟨complex_analytic_eq_lem_858, h_exp_le_hyp_16, 𝓗, hH, -, -, h_step_hyp_7972, -⟩ := IsMatrixLinearLePred76 g r
  have hA : ∀ k, AnalyticOnNhd ℂ (fun v => co M (sym v) k) (MatrixLinearNs1970 g r) := fun k => ((hH _).1 (h_step_hyp_7972 M k)).1
  have artin_galois_eq_lem_7100 : ∀ c₀, ∀ v ∈ MatrixLinearNs1970 g r, co M (sym v) c₀ ≠ 0 → ∃ f : complexAnalyticDef_106 (g + r) → tensorLiouvilleDef_74 g r M,
      Function.Injective (fderiv ℂ (fun y p => F.linear_recurrence_le_lem (co M) c₀ (sym y) (f p)) v) := fun c₀ v core_arithmetic_eq_lem_15176 h0 => by
    have hR : ∀ k, DifferentiableAt ℂ (fun y => F.linear_recurrence_le_lem (co M) c₀ (sym y) k) v := fun k =>
      ((hA k v core_arithmetic_eq_lem_15176).div (hA c₀ v core_arithmetic_eq_lem_15176) h0).differentiableAt
    obtain ⟨f, hf⟩ := matrix_linear_eq_zero_lem_1490
      (fun k => (fderiv ℂ (fun y => F.linear_recurrence_le_lem (co M) c₀ (sym y) k) v : complexAnalyticDef_90 (g + r) →ₗ[ℂ] ℂ)) fun z hz => by
        refine matrix_linear_eq_lem_5826 ((hB.core_arithmetic_eq_lem_19028 (sym v) core_arithmetic_eq_lem_15176 (sym z) (fderiv ℂ (fun y => co M (sym y) c₀) v z / co M (sym v) c₀)
          (matrix_linear_eq_lem_8988 z) fun k => ?_).trans matrixLinearDef_920.map_zero.symm)
        have h1 := artin_galois_eq_lem_1002 (hA k v core_arithmetic_eq_lem_15176).differentiableAt (sym z)
        have h2 : ∀ t : ℂ, sym (mvpolyPolySuppDef_10 (sym v + t • sym z)) = sym v + t • sym z := fun t =>
          matrix_eq_lem_2478 (by rw [transpose_add, transpose_smul, matrix_linear_eq_lem_8988, matrix_linear_eq_lem_8988])
        have h3 : (fun y => co M (sym y) k) =ᶠ[𝓝 v] (fun y => F.linear_recurrence_le_lem (co M) c₀ (sym y) k) * fun y => co M (sym y) c₀ :=
          ((hA c₀ v core_arithmetic_eq_lem_15176).continuousAt.eventually_ne h0).mono fun y hy => (div_mul_cancel₀ _ hy).symm
        simp only [h2, core_arithmetic_eq_lem_766] at h1
        rw [h1, h3.fderiv_eq, fderiv_mul (hR k) (hA c₀ v core_arithmetic_eq_lem_15176).differentiableAt]
        have h4 : fderiv ℂ (fun y => F.linear_recurrence_le_lem (co M) c₀ (sym y) k) v z = 0 := hz k
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, h4]
        unfold F.linear_recurrence_le_lem
        ring
    refine ⟨f, ?_⟩
    rw [fderiv_pi fun p => hR (f p)]
    exact (injective_iff_map_eq_zero _).2 fun z hz => hf z fun p => congrFun hz p
  refine ⟨artin_galois_eq_lem_7100, fun 𝒰 h_eq_hyp_6070 c₀ hc₀ => ?_⟩
  set Ω : Set (complexAnalyticDef_90 (g + r)) := sym ⁻¹' absProdDef (absDef_574 g r) (co M) 𝒰 with h_step_hyp_61992
  have hπ : AnalyticOnNhd ℂ (fun v => ∏ k ∈ 𝒰, co M (sym v) k) (MatrixLinearNs1970 g r) := ((hH _).1 (prod_mem_lem_256 _ fun k => h_step_hyp_7972 M k)).1
  have coeff_ne_zero_of_val_lem : ∀ v ∈ Ω, co M (sym v) c₀ ≠ 0 := fun v core_arithmetic_eq_lem_15176 => Finset.prod_ne_zero_iff.1 core_arithmetic_eq_lem_15176.2 _ hc₀
  have hden : ∀ γ ∈ artin_galois_eq_lem_4852 g r M, ∀ v ∈ MatrixLinearNs1970 g r, (den γ.1 (sym v)).det ≠ 0 := fun γ hγ v core_arithmetic_eq_lem_15176 => by
    obtain ⟨-, γ₀, -, -, h, -⟩ := (core_arithmetic_iff_lem_756 g r).2.2.1 γ ((hB.mem γ).1 hγ).1
    rw [(h_step_hyp_48392 g r).2.2.1 γ ((hB.mem γ).1 hγ).1, ← h]
    exact (((sqrtNormIntegralDef g).2.1 γ₀).2 _ core_arithmetic_eq_lem_15176.2).1
  have hst : ∀ γ ∈ artin_galois_eq_lem_4852 g r M, ∀ v ∈ Ω, complexAnalyticDef_36 γ v ∈ Ω ∧ cardProdDef (co M) c₀ 𝒰 (sym (complexAnalyticDef_36 γ v)) = cardProdDef (co M) c₀ 𝒰 (sym v) := by
    intro γ hγ v core_arithmetic_eq_lem_15176
    obtain ⟨h1, h2⟩ := (hB.mem γ).1 hγ
    obtain ⟨h3, h4⟩ := prod_ne_zero_lem_12 c₀ 𝒰 (h2 _ core_arithmetic_eq_lem_15176.1)
    rw [h_step_hyp_61992, Set.mem_preimage, ((complex_analytic_mem_lem_50 _ v).2 γ (hden γ hγ v core_arithmetic_eq_lem_15176.1)).2.1]
    refine ⟨⟨?_, h3 core_arithmetic_eq_lem_15176.2⟩, h4⟩
    rw [(sqrtNormIntegralDef _).1]
    exact ((det_ne_zero_lem_60 g r _ core_arithmetic_eq_lem_15176.1).2.2.2 _ ((core_arithmetic_iff_lem_756 g r).2.2.1 γ h1).1).1
  have h_step_hyp_41694 : ∀ T ∈ absDef_574 g r, mvpolyPolySuppDef_10 T ∈ MatrixLinearNs1970 g r := fun T h => by show sym _ ∈ absDef_574 g r; rwa [matrix_eq_lem_2478 h.1]
  refine ⟨⟨artin_galois_eq_lem_4852 g r M, Ω, fun v => cardProdDef (co M) c₀ 𝒰 (sym v),
    isOpen_iff_mem_nhds.2 fun v core_arithmetic_eq_lem_15176 => Filter.Eventually.and (complex_analytic_eq_lem_858.mem_nhds core_arithmetic_eq_lem_15176.1)
      ((hπ v core_arithmetic_eq_lem_15176.1).continuousAt.eventually_ne core_arithmetic_eq_lem_15176.2), fun γ hγ v core_arithmetic_eq_lem_15176 => hden γ hγ v core_arithmetic_eq_lem_15176.1, hst,
    fun v core_arithmetic_eq_lem_15176 => analyticAt_pi_iff.2 ?_, fun v core_arithmetic_eq_lem_15176 => (artin_galois_eq_lem_7100 c₀ v core_arithmetic_eq_lem_15176.1 (coeff_ne_zero_of_val_lem v core_arithmetic_eq_lem_15176)).elim fun f hf => ⟨fun p => some (f p), hf⟩,
    fun K hK => ?_⟩, ⟨rfl, rfl, rfl⟩, ⟨fun γ hγ => ⟨((hB.mem γ).1 hγ).1, ?_⟩, fun v core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176.1, ?_,
      fun v core_arithmetic_eq_lem_15176 v' hv' h => ?_, complex_analytic_eq_lem_702 _ _ _ complex_analytic_eq_lem_858 h_exp_le_hyp_16 hπ⟩, fun h_ne_zero_hyp_572 => ?_⟩
  · rintro (_ | k)
    exacts [((hA c₀ v core_arithmetic_eq_lem_15176.1).pow _).div (hπ v core_arithmetic_eq_lem_15176.1) core_arithmetic_eq_lem_15176.2, (hA k v core_arithmetic_eq_lem_15176.1).div (hA c₀ v core_arithmetic_eq_lem_15176.1) (coeff_ne_zero_of_val_lem v core_arithmetic_eq_lem_15176)]
  · obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    obtain ⟨K', hK1, hK2, h_mvpoly_poly_eq_hyp_2⟩ := hB.proper {y ∈ closedBall 0 R | 1 ≤ R * ‖∏ k ∈ 𝒰, y k‖}
      ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_closedBall.isClosed_le (by fun_prop) (by fun_prop))
        fun _ h => h.1) fun y hy => complex_analytic_prop_of_prod_lem h_eq_hyp_6070 fun h0 => by
          have := hy.2
          rw [h0, norm_zero, mul_zero] at this
          exact absurd this (by norm_num)
    have hc : IsCompact (mvpolyPolySuppDef_10 '' K') := hK2.image (continuous_pi fun p => continuous_apply_apply p.1.1 p.1.2)
    have hsub : mvpolyPolySuppDef_10 '' K' ⊆ MatrixLinearNs1970 g r := by
      rintro _ ⟨T, hT, rfl⟩
      exact h_step_hyp_41694 T (hK1 hT)
    refine ⟨{v ∈ mvpolyPolySuppDef_10 '' K' | ‖co M (sym v)‖ ^ 𝒰.card ≤
      ((2 + R) ^ (𝒰.card + 1)) ^ 𝒰.card * ‖∏ k ∈ 𝒰, co M (sym v) k‖}, fun v core_arithmetic_eq_lem_15176 => ⟨hsub core_arithmetic_eq_lem_15176.1, fun h0 => ?_⟩,
      hc.of_isClosed_subset (hc.isClosed.isClosed_le
        (((continuousOn_pi.2 fun k => (hA k).continuousOn.mono hsub).norm).pow _)
        (continuousOn_const.mul (hπ.continuousOn.mono hsub).norm)) fun _ h => h.1, fun v core_arithmetic_eq_lem_15176 hx => ?_⟩
    · obtain ⟨j, hj⟩ := (hB.off _ (hsub core_arithmetic_eq_lem_15176.1)).2 none
      have := core_arithmetic_eq_lem_15176.2
      rw [h0, norm_zero, mul_zero] at this
      exact absurd this (not_le.2 (pow_pos (norm_pos_iff.2 fun h => hj (congrFun h _)) _))
    · have hle : ∀ j, ‖cardProdDef (co M) c₀ 𝒰 (sym v) j‖ ≤ R := fun j => (norm_le_pi_norm _ j).trans (hR _ hx)
      obtain ⟨γ, hγ, T, hT, h1⟩ := h_mvpoly_poly_eq_hyp_2 _ core_arithmetic_eq_lem_15176.1 (co M (sym v) c₀)⁻¹ ⟨by
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hR _ hx))]
        exact fun k => (congrArg norm (div_eq_inv_mul _ _)).symm.trans_le (hle (some k)), by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hle none) (norm_nonneg _))
        have h2 := coeff_ne_zero_of_val_lem v core_arithmetic_eq_lem_15176
        have h3 := core_arithmetic_eq_lem_15176.2
        rw [← norm_mul, ← norm_one (α := ℂ)]
        congr 1
        simp only [cardProdDef, Option.elim, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, inv_pow]
        field_simp⟩
      have h2 : complexAnalyticDef_36 γ⁻¹ v = mvpolyPolySuppDef_10 T := by
        have h3 := (complex_analytic_mem_lem_50 _ (mvpolyPolySuppDef_10 T)).2 γ (hden γ hγ _ (h_step_hyp_41694 T (hK1 hT)))
        rw [matrix_linear_eq_lem_5826 (v := v) (h1.trans (by rw [h3.2.1, matrix_eq_lem_2478 (hK1 hT).1])), ← (h3.2.2.2 γ⁻¹).2, inv_mul_cancel,
          (complex_analytic_mem_lem_50 _ _).1]
      obtain ⟨h4, h5⟩ := hst γ⁻¹ ((artin_galois_eq_lem_4852 g r M).inv_mem hγ) v core_arithmetic_eq_lem_15176
      refine ⟨γ⁻¹, (artin_galois_eq_lem_4852 g r M).inv_mem hγ, ⟨T, hT, h2.symm⟩, ?_⟩
      rw [norm_prod, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k hk => 
        ((card_norm_le_lem_34 (X := absDef_574 g r) (θ := co M) (T := sym (complexAnalyticDef_36 γ⁻¹ v)) hc₀ h4).2 k hk).trans ?_
      rw [h5]
      gcongr
      exact hR _ hx
  · have hd : ((4 : ℕ) : ℤ) ∣ ((2 * M : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 (hG.polynomial_rings_prop_lem_952.2.1.mul_left 2)
    exact (hB.polynomial_rings_prop_of_mvpoly_poly_lem_702 γ hγ).1.imp (fun h i j => hd.trans (h i j)) fun h i j => hd.trans (h.2 i j)
  · obtain ⟨C, hC⟩ := hB.submodule_mem_lem_284
    refine ⟨C * (((𝒰.card + 1) * 4 ^ g : ℕ) : ℝ), fun v core_arithmetic_eq_lem_15176 i j => ?_⟩
    obtain ⟨-, h2⟩ := card_norm_le_lem_34 (X := absDef_574 g r) (θ := co M) (T := sym v) hc₀ core_arithmetic_eq_lem_15176
    obtain ⟨T, hT, hT'⟩ := h_eq_hyp_6070.1
    rw [mul_assoc, ← Real.log_pow]
    have h_le_hyp_668 : 2 ≤ 2 + ‖cardProdDef (co M) c₀ 𝒰 (sym v)‖ := le_add_of_nonneg_right (norm_nonneg _)
    refine hC _ core_arithmetic_eq_lem_15176.1 T hT _ (h_le_hyp_668.trans (le_self_pow₀ (by linarith) (by positivity))) ?_ (fun o => ?_) i j
    · rw [pow_mul, ← hG.base.card T hT, norm_prod, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => h2 _ (hT' j hj)
    · obtain ⟨j, hj⟩ := h_eq_hyp_6070.2 o
      exact (h2 _ hj).trans (mul_le_mul (pow_le_pow_right₀ (by linarith) (Nat.le_mul_of_pos_right _ (by positivity)))
        (norm_le_pi_norm (fun c => co M (sym v) (o, c)) j) (norm_nonneg _) (by positivity))
  · obtain ⟨γ, hγ, h1⟩ := hB.sep _ core_arithmetic_eq_lem_15176.1 _ hv'.1 ⟨co M (sym v') c₀ / co M (sym v) c₀,
      div_ne_zero (coeff_ne_zero_of_val_lem _ hv') (coeff_ne_zero_of_val_lem _ core_arithmetic_eq_lem_15176), funext fun k => by
        have h3 : co M (sym v) k / _ = co M (sym v') k / _ := congrFun h (some k)
        rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, h3, div_mul_cancel₀ _ (coeff_ne_zero_of_val_lem _ hv')]⟩
    exact ⟨γ, hγ, by rw [complexAnalyticDef_36, ← h1, core_arithmetic_eq_lem_766]⟩
  · obtain ⟨v0, abs_sum_le_lem_246 : v0 ∈ Ω⟩ := h_ne_zero_hyp_572
    obtain ⟨𝔭, -, h_step_hyp_14842⟩ := (h_step_hyp_42168 g r).2.1
    obtain ⟨P, hP, IsConvexMeasureExistsPred82, hiff⟩ := (linear_recurrence_iff_lem_14 _ _ (absDef_574 g r) (co M) 𝒰 _ hc₀).2 (fun x hx0 hrel => by
      have := (cl g r M c 𝒯 hG 𝔭 _ (h_step_hyp_14842 _ abs_sum_le_lem_246.1).1).2.2.2 x (complex_analytic_prop_of_prod_lem h_eq_hyp_6070 hx0)
      rw [(h_step_hyp_14842 _ abs_sum_le_lem_246.1).2.1] at this
      exact this hrel) (absDef_574 g r) ⟨⟨∅, Set.empty_subset _, by simp⟩, ⟨_, abs_sum_le_lem_246.1⟩, by
        rintro _ _ ⟨𝒴, h_step_hyp_7872, rfl⟩ ⟨𝒵, h_closed_mem_hyp, rfl⟩ hU
        refine or_iff_not_imp_left.2 fun hn T' hT' => ⟨hT', fun Φ' h_step_hyp_48670 => ?_⟩
        obtain ⟨T, hT, hn⟩ := Set.not_subset.1 hn
        obtain ⟨Φ, hΦ, h0⟩ : ∃ Φ ∈ 𝒴, Φ T ≠ 0 := by
          by_contra h
          exact hn ⟨hT, fun Φ hΦ => by_contra fun h1 => h ⟨Φ, hΦ, h1⟩⟩
        have han : ∀ Ψ ∈ F.polynomial_rings_iff_lem_218 (co (g := g) (r := r) M), AnalyticOnNhd ℂ (fun v => Ψ (sym v)) (MatrixLinearNs1970 g r) := by
          rintro _ ⟨k, Q, -, -, rfl⟩ v core_arithmetic_eq_lem_15176
          exact AnalyticAt.aeval_mvPolynomial (fun k => hA k v core_arithmetic_eq_lem_15176) Q
        have := (han Φ' (h_closed_mem_hyp h_step_hyp_48670)).eqOn_zero_of_preconnected_of_eventuallyEq_zero h_exp_le_hyp_16.isPreconnected (h_step_hyp_41694 T hT) (by
          filter_upwards [complex_analytic_eq_lem_858.mem_nhds (h_step_hyp_41694 T hT), (han Φ (h_step_hyp_7872 hΦ) _ (h_step_hyp_41694 T hT)).continuousAt.eventually_ne
            (by rwa [matrix_eq_lem_2478 hT.1])] with y h1 h2
          exact ((hU h1).resolve_left fun h3 => h2 (h3.2 Φ hΦ)).2 Φ' h_step_hyp_48670) (h_step_hyp_41694 T' hT')
        rw [← matrix_eq_lem_2478 hT'.1]
        exact this⟩ ⟨_, abs_sum_le_lem_246.1, abs_sum_le_lem_246⟩
    refine ⟨P, hP, Set.Subset.antisymm (fun z hz => ?_) ?_⟩
    · obtain ⟨T, hT, rfl⟩ := IsConvexMeasureExistsPred82 hz
      exact ⟨mvpolyPolySuppDef_10 T, by show sym _ ∈ absProdDef _ _ _; rwa [matrix_eq_lem_2478 hT.1.1], by simp only [matrix_eq_lem_2478 hT.1.1]⟩
    · rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
      exact (hiff _ core_arithmetic_eq_lem_15176).2 core_arithmetic_eq_lem_15176.1

end OptimalSubvarieties.MatrixLinearNs1428
