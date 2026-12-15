import Proofs.MatrixLinear.MatrixLinearNs1842MatrixLinearEq
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.ComplexAnalyticNs108
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4)
open MvPolynomial (eval)
open OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840 (CoreArithmeticNs626 IsMatrixExistsPred128)
variable {g r : ℕ}

theorem polynomial_rings_le_lem_608 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (witt_subspace_eq_lem_3180 : PolynomialRingsNs136) (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ K : ℝ, 1 ≤ K ∧ ∀ τ ∈ absDef_314 g,
    ∀ (γ : IsMultiplicativeSpectrumPoint g) (B : ℝ), 1 ≤ B → AbelianHeightsNs314 B (artinGaloisDef_132 τ) → CombinatoricsGraphNs10 c (arithmeticAction γ.1 τ) → AbelianHeightsNs314 (K * B) (complexAnalyticDef_30 ℝ γ) := by
  obtain ⟨c', h', witt_subspace_eq_lem_3180⟩ := witt_subspace_eq_lem_3180 g c hc
  have linear_recurrence_eq_lem_486 : 0 < c⁻¹ / c' := by positivity
  have linear_recurrence_eq_lem_500 : 0 < c'⁻¹ / c' := by positivity
  refine ⟨1 + c⁻¹ / c' + c'⁻¹ / c', by linarith, fun τ hτ γ B hB hb hr => ?_⟩
  obtain ⟨⟨-, -, complexAnalyticDef_128, -⟩, -⟩ := witt_subspace_eq_lem_3180 _ hr
  have sumDef_200 : ∀ i, 0 < (arithmeticAction γ.1 τ i i).im := fun i => hc.trans_le (hr.2.1 i)
  have yb : ∀ i, (arithmeticAction γ.1 τ i i).im ≤ c'⁻¹ * B := fun i => by
    have e : complexAnalyticDef_30 ℝ γ *ᵥ complexAnalyticDef_30 ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1 = Pi.single (.inl i) 1 := by
      rw [mulVec_mulVec, ← matrix_eq_lem_2256, mul_inv_cancel, matrix_eq_lem_336, one_mulVec]
    obtain ⟨a, ha⟩ : ∃ a, γ⁻¹.1 a (.inl i) ≠ 0 := by
      by_contra h0
      push Not at h0
      rw [show complexAnalyticDef_30 ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1 = 0 from funext fun a => by simp only [mulVec_single_one, col_apply, complexAnalyticDef_30, map_apply, h0, Int.cast_zero, Pi.zero_apply], mulVec_zero] at e
      simpa using congrFun e (.inl i)
    have a1 := (matrix_linear_le_lem_1754 l1 τ hτ B hb (complexAnalyticDef_30 ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1) a).2
    rw [← matrix_linear_eq_lem_5132 sqrtNormIntegralDef γ τ hτ, e, matrix_linear_le_lem_798, mulVec_single_one] at a1
    have a2 : (1 : ℝ) ≤ (γ⁻¹.1 a (.inl i) : ℝ) ^ 2 := by exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs ha)
    have a3 : c' * matrixMatrixDef_250 (arithmeticAction γ.1 τ) (.inl i) (.inl i) ≤ (arithmeticAction γ.1 τ i i).im⁻¹ :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) h'.le).trans (complexAnalyticDef_128 (.inl i) (.inl i))
    have polynomial_rings_le_lem_1128 : c' ≤ B * (arithmeticAction γ.1 τ i i).im⁻¹ := by
      nlinarith [mul_le_mul_of_nonneg_left (a2.trans a1) h'.le, mul_le_mul_of_nonneg_left a3 (zero_le_one.trans hB)]
    rw [← div_eq_mul_inv, le_div_iff₀ (sumDef_200 i)] at polynomial_rings_le_lem_1128
    rwa [le_inv_mul_iff₀ h']
  have witt_subspace_eq_lem_336 : AbelianHeightsNs314 ((1 + c⁻¹ / c' + c'⁻¹ / c') * B) (matrixMatrixDef_250 (arithmeticAction γ.1 τ)) := by
    rintro (i | i) j
    · have := (le_div_iff₀' h').2 ((complexAnalyticDef_128 (.inl i) j).trans (inv_anti₀ hc (hr.2.1 i)))
      exact this.trans (by nlinarith)
    · have := (le_div_iff₀' h').2 ((complexAnalyticDef_128 (.inr i) j).trans (yb i))
      exact this.trans (by rw [mul_div_right_comm]; nlinarith)
  have core_arithmetic_exists_lem_182 := matrix_abs_eq_lem_28 _ _ witt_subspace_eq_lem_336
  rw [matrixMatrixDef_250, mul_neg, ← mul_assoc, J_squared, neg_one_mul, neg_neg] at core_arithmetic_exists_lem_182
  have := matrix_linear_prop_lem_950 l1 τ _ hr.1 _ 1 (complexAnalyticDef_30 ℝ γ) zero_le_one (fun p q => (hb p q).trans (by nlinarith)) core_arithmetic_exists_lem_182
    (fun x => by rw [matrix_linear_eq_lem_5132 sqrtNormIntegralDef γ τ hτ, one_pow, one_mul]) 1 le_rfl
  rwa [one_mul, mul_one] at this

theorem polynomial_rings_exists_lem_594 (sqrtNormIntegralDef : ArtinGaloisNs94) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) {γ : IsMultiplicativeSpectrumPoint (g + r)} (hγ : MatrixLinearNs1276 γ) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) :
    ∃ (γ₀ : IsMultiplicativeSpectrumPoint g) (b : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) (c : MatrixLinearNs1734 r ℚ), combinatoricsGraphDef_32 γ.1 = combinatorics_graph_eq_lem_20 (combinatoricsGraphDef_32 γ₀.1) b c ∧ tau_2 (arithmeticAction γ.1 T) = arithmeticAction γ₀.1 (tau_2 T) ∧
      submoduleMatrixMatrixDef_2 b = polynomial_rings_eq_lem_2610 (arithmeticAction γ.1 T) - complexAnalyticDef_30 ℝ γ₀ * polynomial_rings_eq_lem_2610 T ∧
      submoduleMatrixMatrixDef_2 c = (matrixLinearDef_1370 (arithmeticAction γ.1 T)).map re - (matrixLinearDef_1370 T).map re - (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) (complexAnalyticDef_30 ℝ γ₀ * polynomial_rings_eq_lem_2610 T) := by
  obtain ⟨p, γ₀, -, -, e1, -⟩ := (log_sum_prod_exists_lem g r).2.2.1 γ hγ
  obtain ⟨α, h0, b, c, hc, e⟩ := (((log_sum_prod_exists_lem g r).1 ℚ).1 _).1 p
  obtain rfl : combinatoricsGraphDef_32 γ₀.1 = α := (congrArg combinatoricsGraphDef_32 e1).trans ((congrArg artin_galois_mem_lem_1100 e).trans (((log_sum_prod_exists_lem g r).1 ℚ).2.2 α h0 b c).1)
  obtain ⟨t1, t2, -⟩ := (abelian_heights_eq_lem_2914 g r).1 T hT
  have e2 : toR (combinatoricsGraphDef_32 γ₀.1) = complexAnalyticDef_30 ℝ γ₀ := by ext i j; simp [toR, combinatoricsGraphDef_32, complexAnalyticDef_30]
  have k := ((abelian_heights_eq_lem_2914 g r).2.1 (tau_2 T) hT.2 (polynomial_rings_eq_lem_2610 T) _ t2).2.2.2.2 _ h0 b c hc
  rw [t1, ← e, ← (sqrtNormIntegralDef _).1, e2] at k
  obtain ⟨-, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4, -⟩ := (abelian_heights_eq_lem_2914 g r).2.1 _ (((sqrtNormIntegralDef g).2.2.2 _ h0).2 (tau_2 T) hT.2).1 (complexAnalyticDef_30 ℝ γ₀ * polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 b)
    (matrixLinearDef_1370 T + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 c + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) (complexAnalyticDef_30 ℝ γ₀ * polynomial_rings_eq_lem_2610 T))) (t2.add (IsSymm.map (IsSymm.add (hc.map _) (IsSymm.smul (by
      simp only [IsSymm, matrixLinearDef_962, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.mul_assoc]
      abel) _)) _))
  rw [← k] at core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 u4
  refine ⟨γ₀, b, c, e, by rw [core_arithmetic_eq_lem_20322, (sqrtNormIntegralDef g).1], by rw [wittMvpolyPolyDef_84, add_sub_cancel_left], ?_⟩
  rw [u4]
  generalize (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) (complexAnalyticDef_30 ℝ γ₀ * polynomial_rings_eq_lem_2610 T) = x
  ext i j
  simp [matrixMatrixDef_14]

theorem polynomial_rings_eq_lem_2500 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (witt_subspace_eq_lem_3180 : PolynomialRingsNs136) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) : IsMatrixExistsPred128 := by
  intro g r c hc
  obtain ⟨K, hK, H⟩ := polynomial_rings_le_lem_608 l1 sqrtNormIntegralDef witt_subspace_eq_lem_3180 g hc
  let ι := {x : ArtinGaloisNs1088 (g + r) × IsMultiplicativeSpectrumPoint (g + r) × ℝ // x.1 ∈ absDef_574 g r ∧ 2 ≤ x.2.2 ∧ CoreArithmeticNs626 x.2.2 x.1 ∧ MatrixLinearNs1276 x.2.1 ∧
    IsSubmoduleMatrixAbsLePred c (arithmeticAction x.2.1.1 x.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : ∀ i, 2 ≤ B i := fun i => i.2.2.1
  choose γ₀ b s e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 using fun i : ι => polynomial_rings_exists_lem_594 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 i.2.2.2.2.1 i.2.1
  have p1 : PolynomialRingsRingNs B fun i => complexAnalyticDef_30 ℝ (γ₀ i) := PolynomialRingsRingNs.core_arithmetic_exists_of_matrix_lem_2 ((ArtinGaloisNs42.const hB K).mul (ArtinGaloisNs42.polynomial_rings_eq_lem_6 hB)) fun i =>
    H _ i.2.1.2 _ _ (one_le_two.trans (hB i)) i.2.2.2.1.1 (by have := i.2.2.2.2.2.2.1; rwa [e2 i] at this)
  have p2 := p1.mul hB (PolynomialRingsRingNs.core_arithmetic_exists_of_matrix_lem_2 (ArtinGaloisNs42.polynomial_rings_eq_lem_6 hB) fun i : ι => i.2.2.2.1.2.1)
  have core_arithmetic_ne_zero_lem_70 : PolynomialRingsRingNs B fun i => submoduleMatrixMatrixDef_2 (b i) := ((PolynomialRingsRingNs.core_arithmetic_exists_of_matrix_lem_2 (F := fun i : ι => polynomial_rings_eq_lem_2610 (arithmeticAction i.1.2.1.1 i.1.1)) (ArtinGaloisNs42.const hB 1)
    fun i => i.2.2.2.2.2.2.2.1).core_arithmetic_prop_lem_12 hB p2).congr matrix_linear_eq_lem_9940
  have matrix_linear_le_lem_512 : PolynomialRingsRingNs B fun i => (matrixLinearDef_1370 (arithmeticAction i.1.2.1.1 i.1.1)).map re := PolynomialRingsRingNs.core_arithmetic_exists_of_matrix_lem_2 (ArtinGaloisNs42.const hB 1) fun i => i.2.2.2.2.2.2.2.2
  have core_arithmetic_iff_lem_736 : PolynomialRingsRingNs B fun i => submoduleMatrixMatrixDef_2 (s i) := ((matrix_linear_le_lem_512.core_arithmetic_prop_lem_12 hB (PolynomialRingsRingNs.core_arithmetic_exists_of_matrix_lem_2 (ArtinGaloisNs42.polynomial_rings_eq_lem_6 hB) fun i : ι => i.2.2.2.1.2.2).linear_recurrence_eq_of_computable_lem).core_arithmetic_prop_lem_12 hB
    ((((p2.mvpoly_poly_eq_lem_4.mul hB (PolynomialRingsRingNs.const hB _)).mul hB core_arithmetic_ne_zero_lem_70).core_arithmetic_prop_lem_12 hB ((core_arithmetic_ne_zero_lem_70.mvpoly_poly_eq_lem_4.mul hB (PolynomialRingsRingNs.const hB _)).mul hB p2)).smul hB _)).congr matrix_linear_eq_lem_662
  have witt_subspace_eq_lem_336 : PolynomialRingsRingNs B fun i => combinatoricsGraphDef_32 (γ₀ i).1 := fun p q => (p1 p q).core_arithmetic_le_lem_78 fun i =>
    ((Int.norm_cast_rat _).trans (Int.norm_cast_real _).symm).le
  have matrix_linear_ne_zero_lem_334 : PolynomialRingsRingNs B b := fun p q => (core_arithmetic_ne_zero_lem_70 p q).core_arithmetic_le_lem_78 fun i => (Rat.norm_cast_real _).ge
  have polynomial_rings_eq_lem_2634 : PolynomialRingsRingNs B s := fun p q => (core_arithmetic_iff_lem_736 p q).core_arithmetic_le_lem_78 fun i => (Rat.norm_cast_real _).ge
  have core_arithmetic_eq_lem_8902 := matrix_linear_ne_zero_lem_334.mvpoly_poly_eq_lem_4.mul hB (PolynomialRingsRingNs.const hB (J (Fin g) ℚ))
  have h_le_hyp_9824 : PolynomialRingsRingNs B fun i => combinatorics_graph_eq_lem_20 (combinatoricsGraphDef_32 (γ₀ i).1) (b i) (s i) := PolynomialRingsRingNs.sub' (PolynomialRingsRingNs.disjointDef witt_subspace_eq_lem_336 (PolynomialRingsRingNs.det_ne_zero_of_lin_indep_lem (PolynomialRingsRingNs.const hB 0) matrix_linear_ne_zero_lem_334)
    (by rintro (p | p) q; exacts [(core_arithmetic_eq_lem_8902.mul hB witt_subspace_eq_lem_336).mvpoly_poly_eq_lem_14 p q, ArtinGaloisNs42.const hB 0])
    (PolynomialRingsRingNs.disjointDef (PolynomialRingsRingNs.const hB 1) (polynomial_rings_eq_lem_2634.core_arithmetic_prop_lem_12 hB ((core_arithmetic_eq_lem_8902.mul hB matrix_linear_ne_zero_lem_334).smul hB _)) (PolynomialRingsRingNs.const hB 0) (PolynomialRingsRingNs.const hB 1))) _ _
  have core_arithmetic_exists_lem_160 : PolynomialRingsRingNs B fun i => i.1.2.1.1 := fun p q => ((h_le_hyp_9824.congr e1) p q).core_arithmetic_le_lem_78 fun i => (Int.norm_cast_rat _).ge
  have h_le_hyp_1460 : PolynomialRingsRingNs B fun i => i.1.2.1⁻¹.1 := ((PolynomialRingsRingNs.const hB _).mul hB core_arithmetic_exists_lem_160.mvpoly_poly_eq_lem_4).mul hB (PolynomialRingsRingNs.const hB _)
  obtain ⟨e, he⟩ := (PolynomialRingsRingNs.det_ne_zero_of_lin_indep_lem core_arithmetic_exists_lem_160 h_le_hyp_1460).IsMvpolyPolyCardExistsPred10 hB
  exact ⟨e, fun T h1 γ B h2 h3 h4 h5 => ⟨fun p q => he ⟨(T, γ, B), h1, h2, h3, h4, h5⟩ p (.inl q),
    fun p q => he ⟨(T, γ, B), h1, h2, h3, h4, h5⟩ p (.inr q)⟩⟩

end OptimalSubvarieties.MatrixLinearNs1842
