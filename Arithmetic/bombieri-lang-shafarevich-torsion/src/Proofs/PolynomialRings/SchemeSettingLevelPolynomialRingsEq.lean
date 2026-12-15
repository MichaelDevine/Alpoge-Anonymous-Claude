import Proofs.PolynomialRings.SchemeSettingLevelArtinGaloisEq
import Proofs.MatrixLinear.SchemeSettingMvpolyPolySum
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart23
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart59
import Proofs.CoreArithmetic.AbelianHeightsMatrixMatrix178

set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.SchemeSetting
open Arithmetic2.AbelianHeights Matrix Complex MvPolynomial

variable {g : ℕ}

theorem polynomial_rings_eq_lem_2180 : IsArtinGaloisExistsPred504 := by
  intro g
  obtain ⟨c, hc, h⟩ := core_arithmetic_eq_lem_8174 g
  refine ⟨c, hc, fun τ hτ => ?_⟩
  obtain ⟨γ, hγ, h1, h2, h3, h4⟩ := h τ hτ
  exact ⟨⟨γ, hγ⟩, (matrix_linear_eq_lem_14128 g γ hγ τ hτ).2.1, h1,
    fun i j => (h2 i j).trans (min_le_left _ _), h3, h4⟩

theorem polynomial_rings_eq_lem_2856 : IsMatrixLinearExistsPred200 :=
  core_arithmetic_eq_lem_13052 (core_arithmetic_prop_lem_3878 matrix_linear_eq_lem_14128 core_arithmetic_eq_lem_8174)

theorem polynomial_rings_eq_lem_600 (τ : ArtinGaloisNs1088 g) {Δ : ArtinGaloisNs1088 g} (hΔ : Δ.IsSymm) (s : ℂ) :
    matrixSumMatrixDef_22 τ (s • matrixMatrixDef_178 Δ) = τ + s • Δ := by
  have := core_arithmetic_eq_of_matrix_lem_454 hΔ
  rw [IsMatrixSumLePred2] at this
  rw [matrixSumMatrixDef_22]
  conv_rhs => rw [← this, Finset.smul_sum]
  simp only [Pi.smul_apply, smul_assoc]

theorem diff_eq_lem_112 (M : ℕ) {τ : ArtinGaloisNs1088 g} (hτ : Siegel τ) (c : CoreArithmeticNs3768 g M) :
    DifferentiableAt ℂ (fun t => matrixDef_668 M (matrixSumMatrixDef_22 τ t) c) 0 := by
  obtain ⟨ε, hε, -, h⟩ := matrix_linear_eq_lem_9744 g M τ hτ
  exact ((h c).contDiffAt (Metric.ball_mem_nhds _ hε)).differentiableAt one_ne_zero

theorem deriv_eq_of_diff_lem_58 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : E → ℂ} (hF : DifferentiableAt ℂ F 0)
    (v : E) : deriv (fun s : ℂ => F (s • v)) 0 = fderiv ℂ F 0 v := by
  have h1 : HasDerivAt (fun s : ℂ => s • v) v 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
  have h2 : HasFDerivAt F (fderiv ℂ F 0) ((0 : ℂ) • v) := by rw [zero_smul]; exact hF.hasFDerivAt
  exact (h2.comp_hasDerivAt (0 : ℂ) h1).deriv

section Level
variable {M : ℕ} [NeZero M]

theorem diff_on_diff_matrix_mem_lem (i : MatrixLinearNs1568 g M) : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (Matrix.of τ) i)
    {τ | Matrix.of τ ∈ absDef_314 g} := by
  intro τ₀ h₀
  have h1 : DifferentiableAt ℂ (fun τ : Fin g → Fin g → ℂ => matrixMatrixDef_178 (Matrix.of τ - Matrix.of τ₀)) τ₀ := by
    refine differentiableAt_pi.2 fun p => ?_
    by_cases hp : p.1.1 = p.1.2
    · simp only [matrixMatrixDef_178, if_pos hp, Matrix.sub_apply, Matrix.of_apply]; fun_prop
    · simp only [matrixMatrixDef_178, if_neg hp, Matrix.sub_apply, Matrix.of_apply]; fun_prop
  have h2 : DifferentiableAt ℂ (fun t => matrixDef_668 M (matrixSumMatrixDef_22 (Matrix.of τ₀) t) (complex_analytic_eq_lem_4 i))
      (matrixMatrixDef_178 (Matrix.of τ₀ - Matrix.of τ₀)) := by
    have : matrixMatrixDef_178 (Matrix.of τ₀ - Matrix.of τ₀) = 0 := by
      ext p; simp [matrixMatrixDef_178]
    rw [this]; exact diff_eq_lem_112 M h₀ _
  have e : ∀ τ ∈ {τ : Fin g → Fin g → ℂ | Matrix.of τ ∈ absDef_314 g}, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (Matrix.of τ) i = artinGaloisDef_26 i *
      matrixDef_668 M (matrixSumMatrixDef_22 (Matrix.of τ₀) (matrixMatrixDef_178 (Matrix.of τ - Matrix.of τ₀))) (complex_analytic_eq_lem_4 i) := by
    intro τ hτ
    have := polynomial_rings_eq_lem_600 (Matrix.of τ₀) (hτ.1.sub h₀.1) 1
    rw [one_smul, one_smul, add_sub_cancel] at this
    rw [this, core_arithmetic_eq_lem_6676]
  exact ((h2.comp τ₀ h1).const_mul (artinGaloisDef_26 i)).differentiableWithinAt.congr e (e τ₀ h₀)

theorem det_eq_lem_118 (h2 : 2 ∣ M) (γ : IsMultiplicativeSpectrumPoint g) : ∃ (π : MatrixLinearNs1568 g M ≃ MatrixLinearNs1568 g M) (ζ : MatrixLinearNs1568 g M → ℂ),
    (∀ i, ζ i ^ (8 * M ^ 2) = 1) ∧ (∀ T ∈ IsCoreArithmeticIffPred24 g M, T.map π.toEmbedding ∈ IsCoreArithmeticIffPred24 g M) ∧ ∀ τ ∈ absDef_314 g, ∃ s : ℂ,
      s ^ (16 * M ^ 2) = (den γ.1 τ).det ^ (8 * M ^ 2) ∧
        ∀ i, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ) (π i) = s * ζ i * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i := by
  obtain ⟨σ, ζ, hζ, hT, h⟩ := core_arithmetic_prop_lem_2764 matrix_linear_eq_lem_14128 g M h2
    (Nat.pos_of_ne_zero (NeZero.ne M)) γ.1 γ.2
  refine ⟨(complex_analytic_eq_lem_4.trans σ.symm).trans complex_analytic_eq_lem_4.symm, fun i => artinGaloisDef_26 (complex_analytic_eq_lem_4.symm (σ.symm (complex_analytic_eq_lem_4 i))) * ζ (σ.symm (complex_analytic_eq_lem_4 i)) / artinGaloisDef_26 i,
    fun i => by rw [div_pow, mul_pow, polynomial_rings_ne_zero_lem_82, polynomial_rings_ne_zero_lem_82, hζ]; simp, fun T hT' => ?_, fun τ hτ => ?_⟩
  · have hb := ((Set.toFinite {T : Finset (CoreArithmeticNs3768 g M) | IsMvpolyPolyAbsLtPred M T}).injOn_iff_bijOn_of_mapsTo
      (f := Finset.map σ.toEmbedding) fun T h => hT T h).1 (Finset.map_injective _).injOn
    obtain ⟨T', h1, e⟩ := hb.2.2 ((polynomial_rings_iff_lem_240 T).1 (core_arithmetic_iff_lem_96.1 hT'))
    have e' : T.map ((complex_analytic_eq_lem_4.trans σ.symm).trans complex_analytic_eq_lem_4.symm).toEmbedding = T'.map complex_analytic_eq_lem_4.symm.toEmbedding := by
      ext c
      have := Finset.ext_iff.1 e (σ (complex_analytic_eq_lem_4 c))
      simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at this
      simp only [Finset.mem_map_equiv, Equiv.symm_trans_apply, Equiv.symm_symm]
      exact this.symm
    rw [e']
    exact core_arithmetic_iff_lem_96.2 (polynomial_rings_eq_lem_4738 T' h1).1
  · obtain ⟨s, hs, e⟩ := h τ hτ
    refine ⟨s, ?_, fun i => ?_⟩
    · rw [show 16 * M ^ 2 = 2 * (8 * M ^ 2) by ring, pow_mul, hs]; rfl
    · have := e (σ.symm (complex_analytic_eq_lem_4 i))
      rw [σ.apply_symm_apply] at this
      have ho := artin_galois_ne_zero_lem_426 i
      rw [core_arithmetic_eq_lem_6676, core_arithmetic_eq_lem_6676]
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
      rw [show arithmeticAction γ.1 τ = matrixMatrixDef_50 γ.1 τ from rfl, this]
      field_simp

theorem prod_exists_lem_44 (h4 : 4 ∣ M) (τ : ArtinGaloisNs1088 g) (hτ : τ ∈ absDef_314 g) : ∃ T ∈ IsCoreArithmeticIffPred24 g M, ∏ i ∈ T, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i ≠ 0 := by
  obtain ⟨T, hT, h⟩ := core_arithmetic_eq_lem_3090 g M (Nat.pos_of_ne_zero (NeZero.ne M)) h4 τ hτ
  refine ⟨_, core_arithmetic_iff_lem_96.2 (polynomial_rings_eq_lem_4738 T hT).1, ?_⟩
  rw [prod_eq, (polynomial_rings_eq_lem_4738 T hT).2, polynomial_rings_eq_lem_3780]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => artin_galois_ne_zero_lem_426 i) h

theorem polynomial_rings_eq_zero_of_deriv_lem (matrix_eq_zero_lem_168 : ∀ τ : ArtinGaloisNs1088 g, Siegel τ → ∃ f : Frame g M, matrixDetMatrixDef_8 M τ f ≠ 0) (τ : ArtinGaloisNs1088 g)
    (hτ : τ ∈ absDef_314 g) (Δ : ArtinGaloisNs1088 g) (s : ℂ) (hΔ : Δ.IsSymm)
    (h : ∀ i, deriv (fun t : ℂ => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ + t • Δ) i) 0 = s * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i) : Δ = 0 := by
  classical
  obtain ⟨f, hf⟩ := matrix_eq_zero_lem_168 τ hτ
  have key : ∀ c : CoreArithmeticNs3768 g M, matrixDef_668 M τ c * -s +
      ∑ p, matrixDef_464 M τ c p * (2 * Real.pi * I * matrixMatrixDef_178 Δ p) = 0 := by
    intro c
    obtain ⟨i, rfl⟩ := complex_analytic_eq_lem_4.surjective c
    have h1 := h i
    simp only [core_arithmetic_eq_lem_6676, deriv_const_mul_field', ← polynomial_rings_eq_lem_600 τ hΔ] at h1
    rw [deriv_eq_of_diff_lem_58 (diff_eq_lem_112 M hτ (complex_analytic_eq_lem_4 i))] at h1
    have h2 : ∀ p, matrixDef_464 M τ (complex_analytic_eq_lem_4 i) p * (2 * Real.pi * I) =
        fderiv ℂ (fun t => matrixDef_668 M (matrixSumMatrixDef_22 τ t) (complex_analytic_eq_lem_4 i)) 0 (Pi.single p 1) := by
      intro p
      rw [matrixDef_464, div_mul_cancel₀ _ two_pi_I_ne_zero, ← deriv_eq_of_diff_lem_58 (diff_eq_lem_112 M hτ (complex_analytic_eq_lem_4 i))]
      have : ∀ t : ℂ, matrixSumMatrixDef_22 τ (t • (Pi.single p 1 : matrixDef_580 g → ℂ)) = τ + t • matrixDef_632 p := by
        intro t
        simp [matrixSumMatrixDef_22, Pi.single_apply]
      simp only [this]
    have h3 : matrixMatrixDef_178 Δ = ∑ p, matrixMatrixDef_178 Δ p • (Pi.single p 1 : matrixDef_580 g → ℂ) := by
      ext p; simp [Pi.single_apply]
    rw [h3, map_sum] at h1
    simp only [map_smul, smul_eq_mul, ← h2] at h1
    refine mul_left_cancel₀ (artin_galois_ne_zero_lem_426 i) ?_
    rw [mul_add, show ∑ p, matrixDef_464 M τ (complex_analytic_eq_lem_4 i) p * (2 * Real.pi * I * matrixMatrixDef_178 Δ p) =
      ∑ p, matrixMatrixDef_178 Δ p * (matrixDef_464 M τ (complex_analytic_eq_lem_4 i) p * (2 * Real.pi * I)) from
        Finset.sum_congr rfl fun p _ => by ring, h1]
    ring
  have core_arithmetic_eq_lem_15176 := Matrix.eq_zero_of_mulVec_eq_zero hf
    (v := fun o : Option (matrixDef_580 g) => o.elim (-s) fun p => 2 * Real.pi * I * matrixMatrixDef_178 Δ p)
    (funext fun r => by
      rw [mulVec, dotProduct, Fintype.sum_option]
      exact key (f r))
  have h0 : matrixMatrixDef_178 Δ = 0 := funext fun p =>
    (mul_eq_zero.1 (congrFun core_arithmetic_eq_lem_15176 (some p))).resolve_left two_pi_I_ne_zero
  rw [← core_arithmetic_eq_of_matrix_lem_454 hΔ, h0]
  simp [IsMatrixSumLePred2]

omit [NeZero M] in
theorem polynomial_rings_mem_lem_530 {γ : IsMultiplicativeSpectrumPoint g} (h : γ ∈ artin_galois_exists_of_submodule_lem g M) : ∀ τ ∈ absDef_314 g, ConvexMeasureNs1122 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ)) := by
  have hS := matrix_linear_eq_lem_12644 g
  have hM := matrix_linear_eq_lem_7896 g
  induction h using Subgroup.closure_induction with
  | mem γ h => exact h
  | one => exact fun τ _ => ⟨1, one_ne_zero, by
      rw [show arithmeticAction (1 : IsMultiplicativeSpectrumPoint g).1 τ = τ from core_arithmetic_eq_lem_7184 g τ, one_smul]⟩
  | mul γ δ _ _ h1 h2 =>
    intro τ hτ
    obtain ⟨s, hs, e⟩ := h2 τ hτ
    obtain ⟨r, hr, e'⟩ := h1 (arithmeticAction δ.1 τ) (hS _ _ δ.2 hτ).2
    exact ⟨r * s, mul_ne_zero hr hs, by
      rw [show arithmeticAction (γ * δ).1 τ = arithmeticAction γ.1 (arithmeticAction δ.1 τ) from (hM _ _ _ γ.2 δ.2 hτ).1, e', e, smul_smul]⟩
  | inv γ _ h1 =>
    intro τ hτ
    obtain ⟨s, hs, e⟩ := h1 (arithmeticAction γ⁻¹.1 τ) (hS _ _ γ⁻¹.2 hτ).2
    rw [← show arithmeticAction (γ * γ⁻¹).1 τ = arithmeticAction γ.1 (arithmeticAction γ⁻¹.1 τ) from (hM _ _ _ γ.2 γ⁻¹.2 hτ).1, mul_inv_cancel,
      show arithmeticAction (1 : IsMultiplicativeSpectrumPoint g).1 τ = τ from core_arithmetic_eq_lem_7184 g τ] at e
    exact ⟨s⁻¹, inv_ne_zero hs, by rw [e, smul_smul, inv_mul_cancel₀ hs, one_smul]⟩

end Level

theorem polynomial_rings_eq_lem_220 : IsCoreArithmeticLtPred34 := by
  intro g c hc
  obtain ⟨M₁, h₁⟩ := polynomial_rings_eq_lem_2294 g c hc
  obtain ⟨M₂, p₂, h₂⟩ := polynomial_rings_eq_lem_2856 g
  obtain ⟨M₃, p₃, h₃⟩ := matrix_linear_eq_lem_5482 g
  obtain ⟨M₄, p₄, h₄⟩ := core_arithmetic_exists_lem_1232 g 2 le_rfl
  obtain ⟨M₅, p₅, h₅⟩ := core_arithmetic_eq_lem_21412 g
  refine ⟨4 * (M₁ + 1) * M₂ * M₃ * M₄ * M₅, by positivity, fun M hM hd => ?_⟩
  haveI : NeZero M := ⟨hM.ne'⟩
  have core_arithmetic_le_lem_3474 : 4 ∣ M := dvd_trans ⟨(M₁ + 1) * M₂ * M₃ * M₄ * M₅, by ring⟩ hd
  have d2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ core_arithmetic_le_lem_3474
  replace h₁ := h₁ M (Nat.le_of_succ_le (Nat.le_of_dvd hM
    (dvd_trans (⟨4 * M₂ * M₃ * M₄ * M₅, by ring⟩ : M₁ + 1 ∣ _) hd)))
  replace h₂ := h₂ M hM (dvd_trans ⟨4 * (M₁ + 1) * M₃ * M₄ * M₅, by ring⟩ hd)
  replace h₃ := h₃ M hM (dvd_trans ⟨2 * (M₁ + 1) * M₂ * M₄ * M₅, by ring⟩ hd)
  replace h₄ := h₄ M hM (dvd_trans ⟨4 * (M₁ + 1) * M₂ * M₃ * M₅, by ring⟩ hd) d2
  replace h₅ := h₅ M hM (dvd_trans ⟨4 * (M₁ + 1) * M₂ * M₃ * M₄, by ring⟩ hd)
  refine ⟨core_arithmetic_le_lem_3474, diff_on_diff_matrix_mem_lem, fun T hT => card_eq_lem_270 (core_arithmetic_iff_lem_96.1 hT), det_eq_lem_118 d2, prod_exists_lem_44 core_arithmetic_le_lem_3474, ?_, ?_, ?_, ?_,
    polynomial_rings_eq_zero_of_deriv_lem h₅⟩
  · obtain ⟨C, δ, hδ, h⟩ := h₁
    refine ⟨C, δ, hδ, fun τ ⟨hτ, r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ => ?_⟩
    obtain ⟨⟨c', linear_recurrence_eq_lem_486⟩, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := h τ hτ
      ⟨r1, fun i j => le_min (r2 i j) (by have := r2 j i; rwa [hτ.1.apply i j] at this), matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩
    refine ⟨⟨complex_analytic_eq_lem_4.symm c', ?_⟩, fun i => ?_, fun T hT => ?_⟩
    · rwa [core_arithmetic_eq_lem_6676, norm_mul, norm_eq_lem_322, one_mul, Equiv.apply_symm_apply]
    · rw [core_arithmetic_eq_lem_6676, norm_mul, norm_eq_lem_322, one_mul]; exact linear_recurrence_eq_lem_500 _
    · rw [prod_eq, norm_mul, norm_prod, Finset.prod_eq_one fun i _ => norm_eq_lem_322 i, one_mul, polynomial_rings_eq_lem_3780]
      exact linear_recurrence_eq_lem_320 _ ((polynomial_rings_iff_lem_240 T).1 (core_arithmetic_iff_lem_96.1 hT))
  · rintro x ⟨T, hT, hx⟩ hP
    obtain ⟨τ, hτ, s, e⟩ := h₂ (toCoreArithmeticNs812 x) (fun P h_step_hyp_1450 => by
        show eval (toCoreArithmeticNs812 x) P = 0
        rw [← sum_homogeneousComponent P, map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        obtain ⟨Q, hQ, coreArithmeticDef_482⟩ := ComplexAnalyticAnalysisNs.complex_analytic_eq_of_mvpoly_poly_lem_26 (homogeneousComponent_isHomogeneous k P) (toCoreArithmeticNs812 (g := g) (M := M))
        refine (coreArithmeticDef_482 x).trans (hP k Q hQ fun τ hτ => (coreArithmeticDef_482 _).symm.trans ?_)
        show eval (toCoreArithmeticNs812 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ)) _ = 0
        rw [polynomial_rings_eq_lem_3780]
        exact coeff_eq_of_mvpoly_poly_lem_320 P _ (fun s => h_step_hyp_1450 _ ⟨τ, hτ, s, rfl⟩) k)
      ⟨_, (polynomial_rings_iff_lem_240 T).1 (core_arithmetic_iff_lem_96.1 hT), fun h0 => hx (by rw [prod_eq, h0, mul_zero])⟩
    have e' : x = s • matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ := inj_prod_mem_lem (by rw [map_smul, polynomial_rings_eq_lem_3780]; exact e)
    refine ⟨τ, hτ, s, fun h0 => hx ?_, e'⟩
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [card_eq_lem_270 (core_arithmetic_iff_lem_96.1 hT)]; positivity)
    exact Finset.prod_eq_zero hi (by rw [e', h0, zero_smul, Pi.zero_apply])
  · intro τ hτ τ' hτ' hp
    obtain ⟨κ, hκ, h_step_hyp_62068⟩ := (polynomial_rings_ne_zero_lem_164 τ τ').1 hp
    obtain ⟨γ, hγ, hcg, e⟩ := h₃ τ τ' hτ hτ' ⟨κ, hκ, h_step_hyp_62068⟩
    refine ⟨⟨γ, hγ⟩, Subgroup.subset_closure fun σ hσ => (polynomial_rings_ne_zero_lem_164 _ _).2 ?_, e⟩
    obtain ⟨ε, hε, ht⟩ := h₄ γ hγ hcg
    obtain ⟨A, h, h0, e1⟩ := ht τ hτ
    obtain ⟨A', h', h_deriv_hyp_28, e2⟩ := ht σ hσ
    refine ⟨h' 0 * (κ / h 0), mul_ne_zero (h_deriv_hyp_28 0) (div_ne_zero hκ (h0 0)), funext fun c => ?_⟩
    obtain ⟨c', hc', hn⟩ := core_arithmetic_eq_lem_1334 WittSubspaceNs1154.witt_subspace_eq_lem_2032 g M τ c hM d2 hτ
    have linear_recurrence_eq_lem_486 := e1 0 c'
    have linear_recurrence_eq_lem_500 := e2 0 c
    rw [mulVec_zero] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
    have linear_recurrence_eq_lem_320 : κ * matrixDef_668 M τ c' = h 0 * ε c' * matrixDef_668 M τ c' := by
      rw [← e] at linear_recurrence_eq_lem_486
      exact (congrFun h_step_hyp_62068 c').symm.trans linear_recurrence_eq_lem_486
    have linear_recurrence_eq_lem_844 : ε c = κ / h 0 := by
      rw [hε c c' hc', mul_right_cancel₀ hn linear_recurrence_eq_lem_320, mul_div_cancel_left₀ _ (h0 0)]
    rw [linear_recurrence_eq_lem_844] at linear_recurrence_eq_lem_500
    exact linear_recurrence_eq_lem_500
  · intro γ hγ
    obtain ⟨τ, hτ, h_supp_mem_hyp_54⟩ := polynomial_rings_eq_lem_7206 g
    obtain ⟨δ, hδ, hcg, e⟩ := h₃ τ (arithmeticAction γ.1 τ) hτ (matrix_linear_eq_lem_12644 g _ _ γ.2 hτ).2
      ((polynomial_rings_ne_zero_lem_164 _ _).1 (polynomial_rings_mem_lem_530 hγ τ hτ))
    let d : IsMultiplicativeSpectrumPoint g := ⟨δ, hδ⟩
    have hM' := matrix_linear_eq_lem_7896 g
    have hfix : matrixMatrixDef_20 (d⁻¹ * γ).1 τ = τ := by
      rw [show matrixMatrixDef_20 (d⁻¹ * γ).1 τ = matrixMatrixDef_20 d⁻¹.1 (arithmeticAction γ.1 τ) from (hM' _ _ _ d⁻¹.2 γ.2 hτ).1, e,
        ← show matrixMatrixDef_20 (d⁻¹ * d).1 τ = matrixMatrixDef_20 d⁻¹.1 (matrixMatrixDef_20 δ τ) from (hM' _ _ _ d⁻¹.2 hδ hτ).1,
        inv_mul_cancel]
      exact core_arithmetic_eq_lem_7184 g τ
    have h_step_hyp_38878 : γ.1 = δ * (d⁻¹ * γ).1 := congrArg Subtype.val (mul_inv_cancel_left d γ).symm
    rw [mul_comm M 2] at hcg
    rcases h_supp_mem_hyp_54 _ (d⁻¹ * γ).2 hfix with h1 | h1
    · left; rw [h_step_hyp_38878, h1, mul_one]; exact hcg
    · right; rw [h_step_hyp_38878, h1]
      intro i j
      have : δ * -1 - -1 = -(δ - 1) := by simp only [mul_neg, mul_one, neg_sub]; abel
      rw [this, Matrix.neg_apply]
      exact (hcg i j).neg_right

theorem polynomial_rings_eq_lem_1302 : IsConvexMeasureEqPred2 := core_arithmetic_eq_lem_25786 polynomial_rings_eq_lem_220

theorem polynomial_rings_eq_lem_1868 (hA : CombinatoricsGraphNs6) : IsCoreArithmeticEqPred428 := core_arithmetic_eq_lem_21452 polynomial_rings_eq_lem_220 polynomial_rings_eq_lem_2180 hA

end MatrixLinearNs2372.SchemeSetting
