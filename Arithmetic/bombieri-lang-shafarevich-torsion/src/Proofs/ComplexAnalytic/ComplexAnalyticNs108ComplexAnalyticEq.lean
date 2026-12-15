import Proofs.CoreArithmetic.GRingPolynomialRings562
import Proofs.ComplexAnalytic.ComplexAnalyticNs108ComplexAnalyticAnalytic
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MvPolynomial (eval)
open MatrixLinearNs2372.ComplexAnalyticNs108.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem complex_analytic_eq_lem_876 (sqrtNormIntegralDef : ArtinGaloisNs94) (δ γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : arithmeticAction (δ * γ).1 τ = arithmeticAction δ.1 (arithmeticAction γ.1 τ) := by
  obtain ⟨a1, a2, -, polynomial_rings_le_lem_1128⟩ := sqrtNormIntegralDef g
  rw [a1, a1, a1, ← ((polynomial_rings_le_lem_1128 _ (a2 γ).1).2 τ h).2.2 _ (a2 δ).1]
  exact congrArg (artinGaloisDef_1512 · τ) (matrix_eq_lem_660 (R := ℚ) δ γ)

theorem complex_analytic_eq_lem_1016 (sqrtNormIntegralDef : ArtinGaloisNs94) (τ : ArtinGaloisNs1088 g) : arithmeticAction (1 : IsMultiplicativeSpectrumPoint g).1 τ = τ := by
  obtain ⟨a1, -, a3, -⟩ := sqrtNormIntegralDef g
  rw [a1]
  exact (congrArg (artinGaloisDef_1512 · τ) (matrix_eq_lem_334 (R := ℚ))).trans (a3 τ).1

theorem complex_analytic_iff_lem_38 {γ : IsMultiplicativeSpectrumPoint g} {𝔩 h_step_hyp_27536 : Lie g} (h : CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) 𝔩 h_step_hyp_27536) (A : AbelianHeightsNs14 g ℚ) : complexAnalyticDef_136 ℚ γ⁻¹ A ∈ 𝔩 ↔ A ∈ h_step_hyp_27536 := by
  have := h (complexAnalyticDef_136 ℚ γ⁻¹ A)
  rw [show combinatoricsGraphDef_32 γ.1 = complexAnalyticDef_30 ℚ γ from rfl, matrix_eq_lem_544] at this
  rw [this]
  exact iff_of_eq (congrArg (· ∈ h_step_hyp_27536) (core_arithmetic_eq_lem_15126 γ A))

theorem complex_analytic_exists_lem_60 (sqrtNormIntegralDef : ArtinGaloisNs94) (complex_analytic_eq_lem_634 : PolynomialRingsNs2336) (α : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} {𝔥 : Lie g} (h : IsComplexAnalyticMemPred8 𝔥 τ) :
    ∃ h_step_hyp_41076, CoreArithmeticNs3204 (combinatoricsGraphDef_32 α.1) 𝔥 h_step_hyp_41076 ∧ IsComplexAnalyticMemPred8 h_step_hyp_41076 (arithmeticAction α.1 τ) ∧ ∀ N, SchemesCurvesNs30 (𝔥 : Set (AbelianHeightsNs14 g ℚ)) N → SchemesCurvesNs30 (h_step_hyp_41076 : Set (AbelianHeightsNs14 g ℚ)) N := by
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := complex_analytic_eq_lem_634 g _ ((sqrtNormIntegralDef g).2.1 α).1
  obtain ⟨h_step_hyp_41076, hc⟩ := mvpoly_poly_eq_lem_1986 𝔥
  obtain ⟨-, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ := polynomial_rings_eq_lem_3516 _ _ hc
  rw [(sqrtNormIntegralDef g).1]
  refine ⟨h_step_hyp_41076, hc, ⟨(core_arithmetic_le_lem_4402 τ h.1.1).2.2.1 h.1, fun A hA B hB => ?_⟩, polynomial_rings_exists_lem_690 α rfl⟩
  rw [← complex_analytic_iff_lem_38 (polynomial_rings_eq_lem_4406 τ h.1.1).1, core_arithmetic_eq_lem_14810, core_arithmetic_eq_lem_13320, core_arithmetic_eq_lem_13320]
  exact h.2 _ ((complex_analytic_iff_lem_38 hc A).2 hA) _ ((complex_analytic_iff_lem_38 hc B).2 hB)

theorem complex_analytic_eq_lem_726 (sqrtNormIntegralDef : ArtinGaloisNs94) (complex_analytic_eq_lem_634 : PolynomialRingsNs2336) (α : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} {Y : ℝ} (h : ConvexMeasurePermNs τ Y) : ConvexMeasurePermNs (arithmeticAction α.1 τ) Y := by
  obtain ⟨𝔫, N, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := complex_analytic_eq_lem_634 g _ ((sqrtNormIntegralDef g).2.1 α).1
  obtain ⟨h_step_hyp_35684, hc⟩ := mvpoly_poly_eq_lem_1986 𝔫
  obtain ⟨-, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ := polynomial_rings_eq_lem_3516 _ _ hc
  rw [(sqrtNormIntegralDef g).1]
  refine ⟨h_step_hyp_35684, N, fun h => h1 (eq_bot_iff.2 fun A hA => ?_), (core_arithmetic_le_lem_4402 τ h2.1.1).2.1 h2,
    fun A hA => (complex_analytic_iff_lem_38 (polynomial_rings_eq_lem_4406 τ h2.1.1).1 A).1 (h3 ((complex_analytic_iff_lem_38 hc A).2 hA)), polynomial_rings_exists_lem_690 α rfl N h4, h5⟩
  have core_arithmetic_eq_lem_23628 := (complex_analytic_iff_lem_38 hc (complexAnalyticDef_136 ℚ α A)).1 (by rwa [core_arithmetic_eq_lem_5390])
  rw [h, LieSubalgebra.mem_bot] at core_arithmetic_eq_lem_23628
  rw [LieSubalgebra.mem_bot, ← core_arithmetic_eq_lem_5390 α A, core_arithmetic_eq_lem_23628]
  simp [complexAnalyticDef_136]

theorem complex_analytic_mem_lem_134 (P Q : PlacedSiteTensor g ℤ) {Λ Λ' : Set (PlacedSiteTensor g ℤ)} (h : ∀ y ∈ Λ, P * y * Q ∈ Λ') :
    ∀ y ∈ submoduleDef_294 Λ, submoduleDef_244 P * y * submoduleDef_244 Q ∈ submoduleDef_294 Λ' := fun y hy => by
  refine Submodule.span_le (p := (submoduleDef_294 Λ').comap ((LinearMap.mulRight ℝ (submoduleDef_244 Q)).comp (LinearMap.mulLeft ℝ (submoduleDef_244 P))))
    |>.2 ?_ hy
  rintro _ ⟨z, hz, rfl⟩
  exact Submodule.subset_span ⟨_, h z hz, by rw [matrix_eq_lem_284, matrix_eq_lem_284]; rfl⟩

theorem complex_analytic_mem_lem_38 {G : Type} [Group G] (α : IsMultiplicativeSpectrumPoint g) (ρ : G →* IsMultiplicativeSpectrumPoint g) (γ : G) : complexAnalyticDef_72 α ρ γ = α * ρ γ * α⁻¹ := rfl

theorem complex_analytic_eq_lem_998 (sqrtNormIntegralDef : ArtinGaloisNs94) (α δ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) :
    arithmeticAction (α * δ * α⁻¹).1 (arithmeticAction α.1 τ) = arithmeticAction α.1 (arithmeticAction δ.1 τ) := by
  rw [← complex_analytic_eq_lem_876 sqrtNormIntegralDef _ _ h, ← complex_analytic_eq_lem_876 sqrtNormIntegralDef _ _ h, inv_mul_cancel_right]

theorem complex_analytic_eq_lem_234 (sqrtNormIntegralDef : ArtinGaloisNs94) {G : Type} [Group G] {ρ : Bool → G →* IsMultiplicativeSpectrumPoint g} {𝒯 : Set (Bool → ArtinGaloisNs1088 g)} (h : ConvexMeasureNs1988 ρ 𝒯)
    (α : Bool → IsMultiplicativeSpectrumPoint g) : ConvexMeasureNs1988 (fun j => complexAnalyticDef_72 (α j) (ρ j)) (matrix_linear_eq_lem_120 α '' 𝒯) where
  mem := by
    rintro _ ⟨τ, hτ, rfl⟩ j
    exact (matrix_linear_eq_lem_13876 sqrtNormIntegralDef _ (h.mem τ hτ j)).1
  artin_galois_exists_of_submodule_lem := by
    rintro γ _ ⟨τ, hτ, rfl⟩
    exact ⟨_, h.artin_galois_exists_of_submodule_lem γ τ hτ, funext fun j => (complex_analytic_eq_lem_998 sqrtNormIntegralDef _ _ (h.mem τ hτ j)).symm⟩
  conn := h.conn.image _ (continuousOn_pi.2 fun j => by
    simp only [matrix_linear_eq_lem_120, (sqrtNormIntegralDef g).1]
    exact ContinuousOn.comp (f := fun τ : Bool → ArtinGaloisNs1088 g => τ j) ((sqrtNormIntegralDef g).2.2.2 _ ((sqrtNormIntegralDef g).2.1 (α j)).1).1
      (continuous_apply j).continuousOn fun τ hτ => h.mem τ hτ j)
  four := fun j γ => by
    have e : (α j * ρ j γ * (α j)⁻¹).1 - 1 = (α j).1 * ((ρ j γ).1 - 1) * ((α j)⁻¹).1 := by
      rw [mul_sub, sub_mul, mul_one, core_arithmetic_eq_lem_19022]
      rfl
    have : CoreArithmeticNs1746 4 ((α j * ρ j γ * (α j)⁻¹).1 - 1) := e ▸ matrix_eq_lem_998 (matrix_eq_lem_2762 _ (h.four j γ)) _
    exact this
  key := by
    rintro i j Λ hΛ _ ⟨τ, hτ, rfl⟩ _ ⟨τ', hτ', rfl⟩ y hy
    have h1 := h.key i j {z | complexAnalyticDef_70 (α j) * z * complexAnalyticDef_70 (α i)⁻¹ ∈ Λ} (fun γ z hz => by
      have := hΛ γ _ hz
      simp only [complex_analytic_mem_lem_38, _root_.mul_inv_rev, inv_inv, core_arithmetic_eq_lem_994, mul_assoc] at this
      rw [← mul_assoc (complexAnalyticDef_70 (α j)⁻¹), core_arithmetic_eq_lem_3142, one_mul, ← mul_assoc (complexAnalyticDef_70 (α i)⁻¹), core_arithmetic_eq_lem_3142, one_mul] at this
      simpa only [Set.mem_setOf_eq, mul_assoc] using this) τ hτ τ' hτ' _
      (complex_analytic_mem_lem_134 (complexAnalyticDef_70 (α j)⁻¹) (complexAnalyticDef_70 (α i)) (fun z hz => by
        simp only [Set.mem_setOf_eq, mul_assoc]
        rwa [core_arithmetic_eq_lem_20484, mul_one, ← mul_assoc, core_arithmetic_eq_lem_20484, one_mul]) y hy)
    have h2 := complex_analytic_mem_lem_134 (complexAnalyticDef_70 (α j)) (complexAnalyticDef_70 (α i)⁻¹) (Λ' := Λ) (fun z hz => hz) _ h1
    rw [← core_arithmetic_eq_lem_4906] at h2
    simp only [mul_assoc] at h2
    rw [core_arithmetic_eq_lem_16228, mul_one, ← mul_assoc, core_arithmetic_eq_lem_16228, one_mul] at h2
    simpa only [matrix_linear_eq_lem_120, (matrix_linear_eq_lem_13876 sqrtNormIntegralDef _ (h.mem τ hτ _)).2, (matrix_linear_eq_lem_13876 sqrtNormIntegralDef _ (h.mem τ' hτ' _)).2, core_arithmetic_eq_lem_14810] using h2
  split := fun j => by
    obtain ⟨Z, h1, h2⟩ := h.split j
    refine ⟨complexAnalyticDef_136 ℝ (α j) Z, fun γ => by rw [complex_analytic_mem_lem_38, core_arithmetic_eq_lem_6512, core_arithmetic_eq_lem_6512, core_arithmetic_eq_lem_5390, h1], ?_⟩
    rintro U hU _ ⟨τ, hτ, rfl⟩ a ha
    have h3 : complexAnalyticDef_136 ℝ (α j) _ ∈ U := h2 (U.comap ((LinearMap.mulRight ℝ (complexAnalyticDef_30 ℝ (α j)⁻¹)).comp
      (LinearMap.mulLeft ℝ (complexAnalyticDef_30 ℝ (α j))))) (fun γ x hx => by
        have := hU γ (complexAnalyticDef_136 ℝ (α j) x) hx
        rw [complex_analytic_mem_lem_38, core_arithmetic_eq_lem_6512, core_arithmetic_eq_lem_6512, core_arithmetic_eq_lem_5390] at this
        exact this) τ hτ (complexAnalyticDef_136 ℝ (α j)⁻¹ a) (by
        show complexAnalyticDef_136 ℝ (α j) _ ∈ U
        rwa [core_arithmetic_eq_lem_15126])
    simpa only [matrix_linear_eq_lem_120, (matrix_linear_eq_lem_13876 sqrtNormIntegralDef _ (h.mem τ hτ _)).2, core_arithmetic_eq_lem_14810, core_arithmetic_eq_lem_13320, core_arithmetic_eq_lem_15126] using h3

theorem complex_analytic_eq_lem_306 (f : complexAnalyticDef_90 g → complexAnalyticDef_90 g) (a : MatrixLinearNs2678 g) (t : ℂ) : (a.map f).β t = f (a.β t) := rfl
theorem complex_analytic_mem_lem_116 (α : Bool → IsMultiplicativeSpectrumPoint g) (τ : Bool → ArtinGaloisNs1088 g) (j : Bool) : matrix_linear_eq_lem_120 α τ j = arithmeticAction (α j).1 (τ j) := rfl

theorem complex_analytic_prop_lem_26 {a : MatrixLinearNs2678 g} {f₁ f₂ f₃ f₄ : complexAnalyticDef_90 g → complexAnalyticDef_90 g} (h : ((a.map f₁).map f₂).IsAnalyticLtPred)
    (he : ∀ t ∈ ball a.c a.R, f₂ (f₁ (a.β t)) = f₄ (f₃ (a.β t))) : MatrixLinearNs42 ((a.map f₁).map f₂) ((a.map f₃).map f₄) :=
  complex_analytic_prop_lem_14 h rfl rfl he

theorem complex_analytic_eq_lem_318 : IsPolynomialRingsEqPred202 := by
  intro core_arithmetic_eq_lem_9840 prop_fld_68 sqrtNormIntegralDef complex_analytic_eq_lem_634 abs_sum_eq_lem_10 matrix_linear_le_lem_506 _ _ g
  refine ⟨fun c₀ G _ ρ 𝒯 A a τ₀ Y α h => ?_, fun α τ hτ => ⟨fun Y h => ?_, fun 𝔥 h =>
    (complex_analytic_exists_lem_60 sqrtNormIntegralDef complex_analytic_eq_lem_634 α h).imp fun _ h => ⟨h.1, h.2.1⟩⟩⟩
  swap
  · have := complex_analytic_eq_lem_726 sqrtNormIntegralDef complex_analytic_eq_lem_634 α⁻¹ h
    rwa [← complex_analytic_eq_lem_876 sqrtNormIntegralDef _ _ hτ, inv_mul_cancel, complex_analytic_eq_lem_1016 sqrtNormIntegralDef] at this
  obtain ⟨C, -, hE⟩ := matrix_linear_le_lem_506 g
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ := h.base
  have h2 := h.two
  have han : ∀ δ : IsMultiplicativeSpectrumPoint g, AnalyticOnNhd ℂ (complexAnalyticDef_36 δ) (ArtinGaloisNs2080 g) := fun δ => ((prop_fld_68 g).2.2 δ).1
  have hmp : ∀ δ : IsMultiplicativeSpectrumPoint g, Set.MapsTo (complexAnalyticDef_36 δ) (ArtinGaloisNs2080 g) (ArtinGaloisNs2080 g) := fun δ v core_arithmetic_eq_lem_15176 => ((core_arithmetic_eq_lem_9840 g).2.2.2 δ v core_arithmetic_eq_lem_15176).2.1
  have hsy : ∀ τ ∈ 𝒯, ∀ t, τ false = sym (a.β t) → matrix_linear_eq_lem_120 α τ false = sym ((a.map (complexAnalyticDef_36 (α false))).β t) :=
    fun τ hτ v core_arithmetic_eq_lem_15176 => by rw [complex_analytic_eq_lem_306, complexAnalyticDef_36, ← core_arithmetic_eq_lem_15176, (core_arithmetic_eq_lem_9840 g).1 _ (matrix_linear_eq_lem_13876 sqrtNormIntegralDef _ (h.lin_indep_exists_lem.mem τ hτ _)).1, complex_analytic_mem_lem_116]
  refine ⟨by linarith, complex_analytic_eq_lem_234 sqrtNormIntegralDef h.lin_indep_exists_lem α, h.gen, ⟨complex_analytic_prop_of_analytic_lem_16 mvpoly_poly_eq_lem_1986 (han _) (hmp _), polynomial_rings_eq_lem_4406,
    (Real.exp_le_exp.2 (by linarith)).trans polynomial_rings_eq_lem_3516, ⟨_, polynomial_rings_exists_lem_690, rfl⟩, hsy _ polynomial_rings_exists_lem_690 _ core_arithmetic_le_lem_4402⟩, ?_, fun γ hγ j => ?_,
    fun m Q hQ hm hR => ?_⟩
  · obtain ⟨k, hk, hs⟩ := h.ch
    refine ⟨k + 1, by push_cast; linarith, fun γ hγ => ?_⟩
    refine (abs_sum_eq_lem_10 _ _ MatrixLinearNs42 (MatrixLinearNs42 (g := g)) k 1 _ _ _).2.1 (complex_analytic_prop_of_analytic_lem_22 (hs γ hγ) (han _) (hmp _))
      ((abs_sum_eq_lem_10 _ _ MatrixLinearNs42 (MatrixLinearNs42 (g := g)) 0 0 _ _ a).2.2.2.1.1
        (complex_analytic_prop_lem_26 (complex_analytic_prop_of_analytic_lem_16 (complex_analytic_prop_of_analytic_lem_16 mvpoly_poly_eq_lem_1986 (han _) (hmp _)) (han _) (hmp _)) fun t ht => ?_))
    rw [← ((core_arithmetic_eq_lem_9840 g).2.2.2 _ _ (mvpoly_poly_eq_lem_1986.2.2 ht)).2.2.2, ← ((core_arithmetic_eq_lem_9840 g).2.2.2 _ _ (mvpoly_poly_eq_lem_1986.2.2 ht)).2.2.2, complex_analytic_mem_lem_38,
      inv_mul_cancel_right]
  · have m1 := h.lin_indep_exists_lem.mem _ polynomial_rings_exists_lem_690 j
    have log_sum_prod_exists_lem := (matrix_linear_eq_lem_13876 sqrtNormIntegralDef (ρ j γ) m1).1
    have e1 : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
    have e2 : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
    have h3 := (((hE _ m1).2.2.2 _ log_sum_prod_exists_lem).2 _ e1 (h.eq γ hγ j)).2.1 _ e2
    have h4 := (((hE _ m1).2.2.2 _ log_sum_prod_exists_lem).2 _ (e1.trans e2) h3).2.2.2.1 (α j)
    rwa [complex_analytic_mem_lem_116, complex_analytic_mem_lem_38, complex_analytic_eq_lem_998 sqrtNormIntegralDef _ _ m1]
  · obtain ⟨τ, hτ, h3, 𝔥, N, h4, h5, core_arithmetic_eq_lem_23628⟩ := h.norm_le_lem_740 m Q hQ hm hR
    obtain ⟨h_step_hyp_41076, -, h7, h_dvd_hyp_98⟩ := complex_analytic_exists_lem_60 sqrtNormIntegralDef complex_analytic_eq_lem_634 (α false) h4
    have := Real.log_natCast_nonneg Q
    exact ⟨_, ⟨τ, hτ, rfl⟩, hsy τ hτ _ h3, h_step_hyp_41076, N, by rwa [complex_analytic_mem_lem_116], h_dvd_hyp_98 N h5,
      core_arithmetic_eq_lem_23628.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩

end MatrixLinearNs2372.ComplexAnalyticNs108
