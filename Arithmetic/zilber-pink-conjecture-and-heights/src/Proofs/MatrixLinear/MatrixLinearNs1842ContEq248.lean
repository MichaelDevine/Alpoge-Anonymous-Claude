import Proofs.PolynomialRings.MatrixLinearNs1842TensorLiouvilleEq
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.ComplexAnalyticNs108
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4)
open MvPolynomial (eval)
open MatrixLinearNs2372.CoreArithmeticNs3844
open OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840 (sum_mem_lem_1990 MatrixLinearStruct178 ZmodStruct6)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem cont_eq_lem_248 {G : ℕ} : Continuous (mvpolyPolySuppDef_10 : ArtinGaloisNs1088 G → complexAnalyticDef_90 G) := continuous_pi fun p => continuous_id.matrix_elem p.1.1 p.1.2

set_option maxHeartbeats 1000000 in
theorem matrix_linear_prop_lem_2088 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (prop_fld_68 : MatrixLinearNs1428.CoreArithmeticNs2978) (h_step_hyp_16924 : MatrixLinearNs1428.IsComplexAnalyticEqPred162) (cont_sum_eq_lem_2 : IsComplexAnalyticExistsPred12) (matrix_det_le_of_cont_lem : MatrixLinearNs1428.IsComplexAnalyticExistsPred48) (ht : IsComplexAnalyticExistsPred28)
    (linear_recurrence_eq_lem_844 : MatrixLinearNs1428.MatrixLinearNs2844) (mon : MatrixLinearNs1428.IsMatrixLinearNeZeroPred52) (val_fld_2452 : MatrixLinearNs1428.IsComplexAnalyticIffPred10) (matrix_linear_le_lem_506 : IsComplexAnalyticExistsPred14) (ch : PolynomialRingsMapsNs) (prod_eq_lem_506 : IsAnalyticExistsPred10) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_1812 : IsDetIffPred6)
    (val_fld_146 : IsMatrixLinearIffPred48) (complex_analytic_prop_lem_84 : IsMvpolyPolyExpExistsPred6) (h_step_hyp_55196 : IsMvpolyPolyExpExistsPred) (mvpolyPolySuppDef_90 : ZmodStruct6) : IsMvpolyPolyExistsPred156 := by
  intro g r c₀ d _
  obtain ⟨c₁, complex_analytic_prop_lem_84⟩ := complex_analytic_prop_lem_84
  obtain ⟨c₂, g2⟩ := abs_le_lem_456 l1 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 val_fld_1812 g r
  obtain ⟨c₃, coreArithmeticDef_2204⟩ := abs_le_lem_456 l1 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 val_fld_1812 (g + g) (r + r)
  obtain ⟨c₄, mvpolyPolySuppDef_90⟩ := mvpolyPolySuppDef_90 (g + g) (r + r) c₀
  obtain ⟨C, hC, matrixLinearDef_962⟩ := matrix_linear_le_lem_592 sqrtNormIntegralDef matrix_linear_le_lem_506 (g + r)
  obtain ⟨c, hc⟩ := polynomial_rings_le_lem_958 c₀ c₁ (c₂ + c₃ + 1) c₄ C
  refine ⟨c, fun X e _ h S Γ ρ hX hz IsNormLePred22 => ?_⟩
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  obtain ⟨⟨π, hF⟩, ⟨π₂, hπ₂, hF₂⟩, h_step_hyp_18768⟩ := polynomial_rings_exists_lem_196 IsNormLePred22 sqrtNormIntegralDef core_arithmetic_le_lem_6338 core_arithmetic_eq_lem_9840 prop_fld_68 h_step_hyp_16924 cont_sum_eq_lem_2 matrix_det_le_of_cont_lem ht linear_recurrence_eq_lem_844 mon val_fld_2452 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 val_fld_146 h_step_hyp_55196
  have hW : (1 : ℝ) ≤ X ^ c₁ := one_le_pow₀ (by linarith)
  obtain ⟨lam, val_fld_4140⟩ : ∃ lam : ℝ, lam = X * X ^ c₁ := ⟨_, rfl⟩
  have mvpoly_poly_ideal_exists_lem_42 := fun p (hp : p ∈ S) => polynomial_rings_prop_of_exp_norm_lem IsNormLePred22 abelian_heights_eq_lem_2914 val_fld_146 hp hW
  obtain ⟨s, y, n, β, convex_measure_exists_lem_240, T, A, b, o, σ, a, k, P0, h_mem_hyp_3566, h_le_hyp_4652, h_step_hyp_7150, hc0, hR, h_step_hyp_18782, h_step_hyp_45128, log_height_finrank_le_lem_62, hgen, hk, hch, hE⟩ :=
    complex_analytic_prop_lem_84 _ _ d e X h S Γ (zmodDef_72 (g := g + g) (r := r + r) (lam + 1)) Γ.subtype hX' IsNormLePred22.size hz IsNormLePred22.polynomial_rings_iff_lem_290 IsNormLePred22.conn IsNormLePred22.val_fld_2222
      ⟨fun _ _ => analyticAt_id.add analyticAt_const, fun p hp h2 => show sym _ ∈ absDef_314 _ by
        rw [mvpoly_poly_eq_lem_1154, val_fld_4140]; exact convex_measure_lt_lem_304 (IsNormLePred22.core_arithmetic_eq_lem_17920 p hp).1 (matrix_linear_eq_lem_3258 (mvpoly_poly_ideal_exists_lem_42 p hp h2).1), fun γ p hp => by
        show _ = mvpolyPolySuppDef_10 (arithmeticAction γ.1.1 (sym (zmodDef_72 (g := g + g) (r := r + r) (lam + 1) p.2.1)))
        rw [mvpoly_poly_eq_lem_1154, up, (matrix_linear_eq_lem_1848 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 (polynomial_rings_eq_lem_5176 IsNormLePred22 val_fld_146 γ) (IsNormLePred22.core_arithmetic_eq_lem_17920 p hp).1).2.2 _ (matrix_linear_eq_lem_5962 _)]
        rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = _ := ⟨_, rfl⟩
  replace hc := hc X Y hX' hY
  rw [← val_fld_4140] at mvpoly_poly_ideal_exists_lem_42 hY
  have convexMeasureDef_642 : 0 ≤ lam := by rw [val_fld_4140]; positivity
  clear val_fld_4140
  generalize (X : ℝ) ^ c₁ = W at *
  have v0 : 0 ≤ (X + W) ^ c₀ := by positivity
  obtain ⟨V₀, hV⟩ : ∃ V₀ : ℝ, V₀ = (X + W) ^ c₀ + lam + 1 := ⟨_, rfl⟩
  rw [← hV] at hY
  push_cast at hY
  have v2 : 0 ≤ c₂ * V₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have v3 : 0 ≤ c₃ * V₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have sumDef_200 : 0 ≤ Y ^ c₄ := pow_nonneg (by linarith) _
  have polynomial_rings_eq_lem_4406 : 2 ≤ Real.exp V₀ := by linarith [Real.add_one_le_exp V₀]
  have matrixLinearDef_486 : |lam + 1| ≤ Real.exp V₀ := by rw [abs_of_nonneg (by linarith)]; linarith [Real.add_one_le_exp V₀]
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Real.exp (W + 2 * X + 2) := ⟨_, rfl⟩
  have linear_recurrence_eq_lem_486 : 1 ≤ K := hK ▸ Real.one_le_exp (by linarith)
  have linear_recurrence_eq_lem_476 : 0 ≤ K := by linarith
  have linear_recurrence_eq_lem_500 : 1 ≤ K * K := one_le_mul_of_one_le_of_one_le linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_486
  have h_le_hyp_4686 : 1 ≤ K * K * (K * K) := one_le_mul_of_one_le_of_one_le linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_500
  have core_arithmetic_exists_lem_766 : Real.exp W ≤ K := hK ▸ Real.exp_le_exp.2 (by linarith)
  have fin : C * Real.exp V₀ ^ c₂ * (K * K * (K * K)) ≤ 2 ^ X ^ c := by
    refine le_trans ?_ (sum_eq_lem_1124 (t := C + c₂ * V₀ + 4 * (W + 2 * X + 2)) (by push_cast; linarith))
    rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, hK, ← Real.exp_add, ← Real.exp_add]
    gcongr
    · linarith [Real.add_one_le_exp C]
    · linarith
  let F : Bool → complexAnalyticDef_90 (SchemesCurvesNs400 g r) → complexAnalyticDef_90 (g + r) := fun j v => core_arithmetic_eq_lem_2602 (primeDef_258 j) (zmodDef_72 (g := g + g) (r := r + r) (lam + 1) v)
  have sF : ∀ j v, sym (F j v) = up (lam + 1) (norm_abs_exists_lem_4 j v) := fun j v => by
    simp only [F]; rw [matrix_linear_eq_lem_1142, mvpoly_poly_eq_lem_1154, matrix_linear_eq_lem_8234]; rfl
  have cF : ∀ j v, F j v = mvpolyPolySuppDef_10 (up (lam + 1) (norm_abs_exists_lem_4 j v)) := fun j v => by rw [← sF, ((core_arithmetic_eq_lem_9840 _).2.1 _).1]
  have polynomial_rings_le_lem_80 : ∀ j v, AnalyticAt ℂ (F j) v := fun j v => (cont_eq_lem_360 _ _).comp (analyticAt_id.add analyticAt_const)
  have mF : ∀ p ∈ S, ‖p.1‖ ≤ Real.exp W → ∀ j, up (lam + 1) (norm_abs_exists_lem_4 j p.2.1) ∈ absDef_314 (g + r) := fun p hp h2 j =>
    convex_measure_lt_lem_304 (polynomial_rings_mem_lem_562 IsNormLePred22 val_fld_146 hp j) (matrix_linear_eq_lem_3258 ((mvpoly_poly_ideal_exists_lem_42 p hp h2).2 j))
  have IsArtinGaloisLtPred82 : ∀ p ∈ S, ∀ (γ : Γ) j, up (lam + 1) (norm_abs_exists_lem_4 j (complexAnalyticDef_36 γ.1 p.2.1)) = arithmeticAction (ρ j γ).1 (up (lam + 1) (norm_abs_exists_lem_4 j p.2.1)) :=
    fun p hp γ j => by
      rw [polynomial_rings_eq_lem_2846 IsNormLePred22 h_step_hyp_16924 val_fld_146 γ hp, up, up, (matrix_linear_eq_lem_1848 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 ((IsNormLePred22.grp γ).2.2 j) (polynomial_rings_mem_lem_562 IsNormLePred22 val_fld_146 hp j)).2.2 _ (matrix_linear_eq_lem_5962 _)]
  have h_eq_hyp_2298 : ∀ i, ∀ u ∈ MatrixLinearNs4, (convex_measure_eq_lem_4730 s y u, β i u) ∈ S := fun i => (P0.matrix_linear_le_of_matrix_lem_2 i).2
  have hM := fun i j => prod_eq_lem_506 (g + r) (convex_measure_exists_lem_240 i) (fun u => F j (β i u).1) (ρ j (T i))
    (fun u hu => (polynomial_rings_le_lem_80 j _).comp (analytic_eq_lem_42 (P0.matrix_linear_le_of_matrix_lem_2 i).1 u hu))
    (fun u hu => show sym _ ∈ absDef_314 _ by rw [sF]; exact mF _ (h_eq_hyp_2298 i u hu) (h_mem_hyp_3566 u hu) j) (P0.convex_measure_exists_lem_240 i).1 (polynomial_rings_eq_lem_3568 IsNormLePred22 j _)
    fun u hu => by
      rw [(P0.convex_measure_exists_lem_240 i).2.2 u hu, complexAnalyticDef_36, sF, cF]
      exact congrArg mvpolyPolySuppDef_10 (IsArtinGaloisLtPred82 _ (h_eq_hyp_2298 i u hu) (T i) j)
  obtain ⟨h₀, n₀⟩ := h_step_hyp_45128 0 (mem_ball_self h_step_hyp_7150.1)
  have r₀ := log_height_finrank_le_lem_62 0 1 one_pos zero_le_one
  rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at r₀
  choose α hα h_step_hyp_61214 using (IsNormLePred22.artin_galois_eq_lem_3910 W (by linarith) _ h₀ r₀).2
  replace h_step_hyp_61214 : ∀ j, AbelianHeightsNs314 (Real.exp V₀) (matrixLinearDef_1292 (arithmeticAction (α j).1 (norm_abs_exists_lem_4 j (σ 0).1))) := fun j =>
    artin_galois_le_lem_50 (h_step_hyp_61214 j) (Real.exp_le_exp.2 (by linarith))
  have m₀ : ∀ j, norm_abs_exists_lem_4 j (σ 0).1 ∈ absDef_574 g r := polynomial_rings_mem_lem_562 IsNormLePred22 val_fld_146 h₀
  have s₀ : ∀ j, up (lam + 1) (norm_abs_exists_lem_4 j (σ 0).1) ∈ absDef_314 (g + r) := mF _ h₀ n₀
  have f₀ := fun j => g2 _ (m₀ j) lam _ (α j) (hα j) polynomial_rings_eq_lem_4406 matrixLinearDef_486 ((mvpoly_poly_ideal_exists_lem_42 _ h₀ n₀).2 j) (h_step_hyp_61214 j)
  have h_step_hyp_18216 : ∀ i j (κ : IsMultiplicativeSpectrumPoint (g + r)), Eqv (K * K * (K * K)) (up (lam + 1) (norm_abs_exists_lem_4 j (σ 0).1))
      (arithmeticAction κ.1 (up (lam + 1) (norm_abs_exists_lem_4 i (σ 0).1))) → AbelianHeightsNs314 (2 ^ X ^ c) (α j * κ * (α i)⁻¹).1 := fun i j κ a =>
    artin_galois_le_lem_50 (matrixLinearDef_962 _ (s₀ i) _ (s₀ j) _ _ κ _ _ h_le_hyp_4686 (f₀ i) (f₀ j) a) fin
  have h_step_hyp_15034 : ∀ i j, up (lam + 1) (norm_abs_exists_lem_4 j (β i I).1) ∈ absDef_314 (g + r) := fun i => mF _ (h_eq_hyp_2298 i I analytic_mem_lem_2) (h_mem_hyp_3566 I analytic_mem_lem_2)
  have e1 : ∀ i j, Eqv K (up (lam + 1) (norm_abs_exists_lem_4 j (σ 0).1)) (up (lam + 1) (norm_abs_exists_lem_4 j (β i I).1)) := fun i j => by
    have := hE i _ (core_arithmetic_eq_lem_2602 (primeDef_258 j)) (fun v _ => cont_eq_lem_360 _ v) (cont_mem_of_inj_lem (inj_lt_lem_36 j))
    rw [h_step_hyp_18782] at this
    refine abs_le_lem_1372 ?_ (s₀ j) (h_step_hyp_15034 i j) core_arithmetic_exists_lem_766
    rw [← sF, ← sF]; exact this
  have abs_ne_zero_lem_140 : ∀ i, (convex_measure_exists_lem_240 i : ℝ) ^ 2 + 4 ≤ K := fun i =>
    hK ▸ (exp_le_lem_650 0 (convex_measure_exists_lem_240 i) _ (by push_cast; linarith) (by linarith [(P0.convex_measure_exists_lem_240 i).2.1])).2
  have e2 : ∀ i j b, IsTendstoMemPred (fun u => norm_abs_exists_lem_4 j (β i u).1) b → up (lam + 1) b ∈ absDef_314 (g + r) ∧
      Eqv (K * K) (up (lam + 1) (norm_abs_exists_lem_4 j (σ 0).1)) (up (lam + 1) b) := fun i j b hb => by
    obtain ⟨a1, a2⟩ := tendsto_mem_lem lam hb fun u hu => (mvpoly_poly_ideal_exists_lem_42 _ (h_eq_hyp_2298 i u hu) (h_mem_hyp_3566 u hu)).2 j
    have := (hM i j).2.2.2.2.2 (mvpolyPolySuppDef_10 (up (lam + 1) b)) ⟨show sym _ ∈ absDef_314 _ by rwa [matrix_eq_lem_2478 a1.1], by
      simpa only [cF] using a2⟩
    rw [sF, matrix_eq_lem_2478 a1.1] at this
    exact ⟨a1, tensor_liouville_eq_lem_122 (e1 i j) (abs_le_lem_1372 this (h_step_hyp_15034 i j) a1
      (le_trans (by nlinarith [sq_nonneg ((convex_measure_exists_lem_240 i : ℝ) - 2)]) (abs_ne_zero_lem_140 i))) linear_recurrence_eq_lem_476 linear_recurrence_eq_lem_476⟩
  obtain ⟨δ, hδ, -, h_ne_zero_hyp_1834⟩ := (val_fld_146 g r g r).2.1 _ _ (hα false) (hα true)
  have IsZmodEqPred32 : ∀ p ∈ S, arithmeticAction δ.1 (sym p.2.1) = zmodDef_96 (arithmeticAction (α false).1 (norm_abs_exists_lem_4 false p.2.1)) (arithmeticAction (α true).1 (norm_abs_exists_lem_4 true p.2.1)) :=
    fun p hp => by rw [← h_ne_zero_hyp_1834 _ (polynomial_rings_mem_lem_562 IsNormLePred22 val_fld_146 hp false) _ (polynomial_rings_mem_lem_562 IsNormLePred22 val_fld_146 hp true), ← (IsNormLePred22.core_arithmetic_eq_lem_17920 p hp).2]
  have sh : ∀ t, sum_mem_lem_1990 (lam + 1) (a.β t) = sym (σ t).1 := fun t => by rw [h_step_hyp_18782, sum_mem_lem_1990, mvpoly_poly_eq_lem_1154, matrix_linear_eq_zero_lem_8]
  obtain ⟨_, ⟨p, hp, rfl⟩, N, N', n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756⟩ := mvpolyPolySuppDef_90 Γ Γ.subtype π₂ ((fun p => sym p.2.1) '' S) A a (lam + 1) Y δ
    ⟨by linarith, matrixLinearDef_486.trans (Real.exp_le_exp.2 (by linarith)), by rintro _ ⟨p, hp, rfl⟩; exact (IsNormLePred22.core_arithmetic_eq_lem_17920 p hp).1,
      fun γ => ⟨polynomial_rings_eq_lem_5176 IsNormLePred22 val_fld_146 γ, hπ₂ γ⟩,
      by rintro γ _ ⟨p, hp, rfl⟩; exact ⟨_, IsNormLePred22.polynomial_rings_iff_lem_290.schemes_curves_eq_lem_248 γ.1 γ.2 p hp, polynomial_rings_mem_lem_406 IsNormLePred22 h_step_hyp_16924 γ hp⟩, hF₂, by
        rintro U hU _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ x hx
        obtain ⟨n, c, γ, H⟩ := h_step_hyp_18768 p hp q hq
        rw [H x (hU x hx).1]
        exact sum_mem fun i _ => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨_, U.sub_mem ((hU x hx).2 (γ i)) hx, rfl⟩),
      hgen, ⟨h_step_hyp_7150, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR⟩, ⟨k, by linarith, hch⟩, fun m Q hQ hm hlt => by
        obtain ⟨hξ, -⟩ := h_step_hyp_45128 ((m : ℂ) / Q) (by
          rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
        have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
        obtain ⟨N, a1, a2⟩ := (IsNormLePred22.artin_galois_eq_lem_3910 _ (by linarith) _ hξ (log_height_finrank_le_lem_62 m Q hQ hm)).1
        rw [sh]
        exact ⟨⟨_, hξ, rfl⟩, N, a1, a2.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩⟩ hδ (by
      have a1 := (matrix_linear_eq_lem_1848 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 hδ (IsNormLePred22.core_arithmetic_eq_lem_17920 _ h₀).1).1
      have a2 := coreArithmeticDef_2204 _ (IsNormLePred22.core_arithmetic_eq_lem_17920 _ h₀).1 lam _ δ hδ polynomial_rings_eq_lem_4406 matrixLinearDef_486 (mvpoly_poly_ideal_exists_lem_42 _ h₀ n₀).1 (by
        rw [IsZmodEqPred32 _ h₀] at a1 ⊢
        rw [((val_fld_146 g r g r).1 _ _).2.2 a1]
        exact matrix_linear_eq_lem_8484 (Real.exp_pos _).le (h_step_hyp_61214 false) (h_step_hyp_61214 true))
      show AbelianHeightsNs314 _ (artinGaloisDef_132 (sym (complexAnalyticDef_36 δ (a.β 0))))
      rw [polynomial_rings_eq_lem_4788 core_arithmetic_eq_lem_9840 δ _ (h_step_hyp_7150.2.2 (by rw [hc0]; exact mem_ball_self h_step_hyp_7150.1)), h_step_hyp_18782, mvpoly_poly_eq_lem_1154]
      refine artin_galois_le_lem_50 a2 ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by linarith))
  refine ⟨s, y, n, β, convex_measure_exists_lem_240, T, π, A, α, ⟨P0.ind, P0.pos, P0.ne, P0.card, P0.matrix_linear_le_of_matrix_lem_2, P0.all, P0.monoAbsDef, P0.convex_measure_exists_lem_240,
    fun i j => ⟨(hM i j).1, (hM i j).2.1⟩, fun i j => ⟨fun ⟨B, hB⟩ => ?_, fun h1 => ?_⟩⟩, hF, hgen,
    fun j => ⟨hα j, fun γ hγ => ?_⟩, fun i κ b hκ h1 h2 => h_step_hyp_18216 _ _ κ ?_, _, ⟨p, hp, rfl⟩, ?_, ?_, ?_⟩
  · have key := (hM i j).2.2.1 ((hM i j).2.2.2.1 ⟨max B (Real.exp V₀) ^ c₂,
      (hB.and_eventually (eventually_gt_atTop 0)).mono fun t ⟨⟨γ, hγ, a1⟩, ht⟩ => ⟨γ, ?_⟩⟩)
    · obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_3516⟩ := key
      refine ⟨sum_mem_lem_1990 (lam + 1) b, matrix_linear_mem_lem_1534 (matrix_linear_mem_lem_1084 mvpoly_poly_eq_lem_1986) (matrix_linear_eq_lem_5962 _), ?_⟩
      refine (((cont_eq_lem_58.add continuous_const).tendsto b).comp polynomial_rings_eq_lem_3516).congr fun t => ?_
      show sym (F j _) + _ = _
      rw [sF, matrix_linear_eq_zero_lem_8]
    · have hu : (t : ℂ) * I ∈ MatrixLinearNs4 := by simpa [MatrixLinearNs4] using ht
      show AbelianHeightsNs314 _ (artinGaloisDef_132 (sym (complexAnalyticDef_36 γ (F j (β i (t * I)).1))))
      rw [polynomial_rings_eq_lem_4788 core_arithmetic_eq_lem_9840 γ _ (show sym _ ∈  absDef_314 _ by rw [sF]; exact mF _ (h_eq_hyp_2298 i _ hu) (h_mem_hyp_3566 _ hu) j), sF]
      exact g2 _ (polynomial_rings_mem_lem_562 IsNormLePred22 val_fld_146 (h_eq_hyp_2298 i _ hu) j) lam _ γ hγ (le_max_of_le_right polynomial_rings_eq_lem_4406) (le_max_of_le_right matrixLinearDef_486)
        ((mvpoly_poly_ideal_exists_lem_42 _ (h_eq_hyp_2298 i _ hu) (h_mem_hyp_3566 _ hu)).2 j) (artin_galois_le_lem_50 a1 (le_max_left _ _))
  · have artinGaloisDef_1286 : ∀ v : complexAnalyticDef_90 (SchemesCurvesNs400 g r), sym (core_arithmetic_eq_lem_2602 (primeDef_258 j ∘ Fin.castAdd r) v) = tau_2 (norm_abs_exists_lem_4 j v) := fun v => matrix_linear_eq_lem_1142 _ v
    obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_3516⟩ := (prod_eq_lem_506 g (convex_measure_exists_lem_240 i) (fun u => core_arithmetic_eq_lem_2602 (primeDef_258 j ∘ Fin.castAdd r) (β i u).1) 1
      (fun u hu => (cont_eq_lem_360 _ _).comp (analytic_eq_lem_42 (P0.matrix_linear_le_of_matrix_lem_2 i).1 u hu))
      (fun u hu => show sym _ ∈ absDef_314 _ by rw [artinGaloisDef_1286]; exact (polynomial_rings_mem_lem_562 IsNormLePred22 val_fld_146 (h_eq_hyp_2298 i u hu) j).2) (P0.convex_measure_exists_lem_240 i).1
      (fun _ _ => by simp) fun u hu => by
        have a1 := congrArg tau_2 (polynomial_rings_eq_lem_2846 IsNormLePred22 h_step_hyp_16924 val_fld_146 (T i) (h_eq_hyp_2298 i u hu) j)
        rw [(matrix_linear_eq_lem_1848 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 ((IsNormLePred22.grp _).2.2 j) (polynomial_rings_mem_lem_562 IsNormLePred22 val_fld_146 (h_eq_hyp_2298 i u hu) j)).2.1, h1] at a1
        rw [(P0.convex_measure_exists_lem_240 i).2.2 u hu, complexAnalyticDef_36, artinGaloisDef_1286]
        exact congrArg mvpolyPolySuppDef_10 a1).2.2.1 rfl
    exact ⟨sym b, mvpoly_poly_eq_lem_1986, ((cont_eq_lem_58.tendsto b).comp polynomial_rings_eq_lem_3516).congr fun t => artinGaloisDef_1286 _⟩
  · have a1 : Eqv (K * K * (K * K)) (up (lam + 1) (norm_abs_exists_lem_4 j (σ 0).1)) (arithmeticAction (ρ j γ).1 (up (lam + 1) (norm_abs_exists_lem_4 j (σ 0).1))) := by
      rcases hγ with hγ | ⟨i, rfl⟩
      · obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := ((ch _ k a h_step_hyp_7150).1 _ (hch γ hγ)).2.2 _ (core_arithmetic_eq_lem_2602 (primeDef_258 j)) (fun v _ => cont_eq_lem_360 _ v)
          (cont_mem_of_inj_lem (inj_lt_lem_36 j))
        have a2 : Eqv (2 ^ k) (sym (core_arithmetic_eq_lem_2602 (primeDef_258 j) (a.β a.c))) (sym (core_arithmetic_eq_lem_2602 (primeDef_258 j) (complexAnalyticDef_36 γ.1 (a.β a.c)))) :=
          ((ch _ k _ matrix_linear_le_lem_2040).1 _ polynomial_rings_le_lem_1078).2.1
        rw [matrix_linear_eq_lem_1142, matrix_linear_eq_lem_1142, polynomial_rings_eq_lem_4788 core_arithmetic_eq_lem_9840 _ _ (h_step_hyp_7150.2.2 (mem_ball_self h_step_hyp_7150.1)), hc0, h_step_hyp_18782, mvpoly_poly_eq_lem_1154, matrix_linear_eq_lem_8234] at a2
        have a3 : arithmeticAction γ.1.1 (up (g := g + g) (r := r + r) (lam + 1) (sym (σ 0).1)) =
            up (g := g + g) (r := r + r) (lam + 1) (sym (complexAnalyticDef_36 γ.1 (σ 0).1)) := by
          rw [polynomial_rings_mem_lem_406 IsNormLePred22 h_step_hyp_16924 γ h₀]
          exact (matrix_linear_eq_lem_1848 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 (polynomial_rings_eq_lem_5176 IsNormLePred22 val_fld_146 γ) (IsNormLePred22.core_arithmetic_eq_lem_17920 _ h₀).1).2.2 _ (matrix_linear_eq_lem_5962 _)
        rw [a3, matrix_linear_eq_lem_8234] at a2
        have polynomial_rings_le_lem_1128 := (exp_le_lem_650 k 0 (W + 2 * X + 2) (by linarith) (by push_cast; linarith)).1
        have polynomial_rings_le_lem_1056 : (0 : ℝ) ≤ 2 ^ k := by positivity
        refine abs_le_lem_1372 (κ := 2 ^ k) ?_ (s₀ j) (polynomial_rings_mem_lem_572 sqrtNormIntegralDef _ (s₀ j)).1 (by nlinarith)
        rw [← IsArtinGaloisLtPred82 _ h₀ γ j]; exact a2
      · have a2 := (hM i j).2.2.2.2.1
        rw [sF] at a2
        exact tensor_liouville_eq_lem_122 (tensor_liouville_eq_lem_122 (e1 i j) (abs_le_lem_1372 a2 (h_step_hyp_15034 i j) (polynomial_rings_mem_lem_572 sqrtNormIntegralDef _ (h_step_hyp_15034 i j)).1 (abs_ne_zero_lem_140 i)) linear_recurrence_eq_lem_476 linear_recurrence_eq_lem_476)
          (polynomial_rings_prop_lem_428 matrix_linear_le_lem_506 (abs_le_lem_1372 (tensor_liouville_eq_lem_148 (e1 i j)) (h_step_hyp_15034 i j) (s₀ j) (by nlinarith)) (h_step_hyp_15034 i j) (s₀ j) linear_recurrence_eq_lem_500 _)
          (by linarith) (by linarith)
    refine ⟨h_step_hyp_18216 j j _ a1, h_step_hyp_18216 j j _ (tensor_liouville_eq_lem_148 ?_)⟩
    have a2 := polynomial_rings_prop_lem_428 matrix_linear_le_lem_506 a1 (s₀ j) (polynomial_rings_mem_lem_572 sqrtNormIntegralDef _ (s₀ j)).1 h_le_hyp_4686 (ρ j γ)⁻¹
    rwa [(polynomial_rings_mem_lem_572 sqrtNormIntegralDef _ (s₀ j)).2] at a2
  · obtain ⟨a1, a2⟩ := e2 i false b h1
    obtain ⟨-, a3⟩ := e2 i true _ h2
    rw [show up (lam + 1) (arithmeticAction κ.1 b) = arithmeticAction κ.1 (up (lam + 1) b) from
      ((matrix_linear_eq_lem_1848 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 hκ h1.1).2.2 _ (matrix_linear_eq_lem_5962 _)).symm] at a3
    exact tensor_liouville_eq_lem_122 a3 (polynomial_rings_prop_lem_428 matrix_linear_le_lem_506 (tensor_liouville_eq_lem_148 a2) a1 (s₀ false) linear_recurrence_eq_lem_500 κ) (by linarith) (by linarith)
  · have : N ≤ X ^ c := by exact_mod_cast (show (N : ℝ) ≤ X ^ c by linarith)
    obtain ⟨γ, a1, a2⟩ := convexMeasureDef_106
    simp only [← (IsNormLePred22.core_arithmetic_eq_lem_17920 p hp).2]
    exact ⟨γ, a1, a2.trans (Submodule.span_mono fun _ ⟨a3, B, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ =>
      ⟨a3, B, fun i j => (polynomial_rings_le_lem_1128 i j).trans (Nat.cast_le.2 this), polynomial_rings_le_lem_1056⟩)⟩
  · have : N' ≤ 2 ^ X ^ c := by exact_mod_cast polynomial_rings_not_lem_24.trans (sum_eq_lem_1124 (n := X ^ c) (by push_cast; linarith))
    simp only [← IsZmodEqPred32 p hp]
    exact le_trans polynomial_rings_le_lem_1608 (Submodule.span_mono fun _ ⟨a3, B, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ =>
      ⟨a3, B, fun i j => (polynomial_rings_le_lem_1128 i j).trans (Nat.cast_le.2 this), polynomial_rings_le_lem_1056⟩)
  · rintro _ ⟨q, hq, rfl⟩
    simp only [← (IsNormLePred22.core_arithmetic_eq_lem_17920 p hp).2, ← (IsNormLePred22.core_arithmetic_eq_lem_17920 q hq).2]
    exact polynomial_rings_le_lem_1756 _ ⟨q, hq, rfl⟩

end OptimalSubvarieties.MatrixLinearNs1842
