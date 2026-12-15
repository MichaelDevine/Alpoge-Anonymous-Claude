import Proofs.MatrixLinear.PolynomialRingsNs58InjEq324

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs2022
open Matrix Complex MatrixLinearNs2372 MvPolynomial OptimalSubvarieties.PolynomialRingsNs58
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n M k m : ℕ} {c : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))}

theorem matrix_linear_prop_lem_2360 {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} {f f' : ArtinGaloisNs1088 g → (Fin g → ℂ) → ℂ} (h : DiffOnDiffStruct2 Γ k m f) (h' : DiffOnDiffStruct2 Γ k m f') :
    DiffOnDiffStruct2 Γ k m (f + f') := by
  refine ⟨h.holo.add h'.holo, fun γ a τ b z => ?_, fun τ b z x y => ?_, fun γ c c0 => ?_⟩
  · simp only [Pi.add_apply, h.inv γ a τ b, h'.inv γ a τ b, mul_add]
  · show f τ _ + f' τ _ = _ * (f τ z + f' τ z)
    rw [h.coeffAbsSumDef τ b, h'.coeffAbsSumDef τ b, mul_add]
  · obtain ⟨C, hC⟩ := h.bdd γ c c0
    obtain ⟨C', hC'⟩ := h'.bdd γ c c0
    refine ⟨C + C', fun τ a b z => (norm_add_le _ _).trans ?_⟩
    rw [add_mul, add_mul]
    exact add_le_add (hC τ a b z) (hC' τ a b z)

theorem sum_mem_lem_1196 {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} {ι : Type} (s : Finset ι) {f : ι → ArtinGaloisNs1088 g → (Fin g → ℂ) → ℂ}
    (h : ∀ i ∈ s, DiffOnDiffStruct2 Γ k m (f i)) : DiffOnDiffStruct2 Γ k m (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => matrix_linear_prop_lem_2360)
    ⟨differentiableOn_const 0, by simp, by simp, fun _ _ _ => ⟨0, by simp⟩⟩ h

theorem matrix_eq_zero_lem_236 (μ : MatrixLinearNs1734 (n + 1) ℚ) (t : ℂ) : matrix_linear_eventually_lem_106 μ (t • single 0 0 1) = complexAnalyticDef_42 (μ 0 0 * t) := by
  rw [matrix_linear_eventually_lem_106, Matrix.mul_smul, trace_smul, trace_mul_single]
  simp [mul_comm]

theorem matrix_linear_eq_zero_lem_146 : matrixLinearDef_900 (1 : Fin n → ℂ) = 0 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [matrixLinearDef_900, diagonal_apply]

theorem matrix_linear_eq_lem_13178 (p : matrixLinearDef_306 g n) : sumDef_8 p = sumDef_8 (p.1, p.2.1, 1) + IsMatrixCoeffMatrixEqZeroPred g (matrixLinearDef_900 p.2.2) := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  simp only [sumDef_8, IsMatrixCoeffMatrixEqZeroPred, matrix_linear_eq_zero_lem_146, Matrix.add_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j <;> simp

theorem prod_eq_lem_380 (μ : MatrixLinearNs1734 (n + 1) ℚ) (α : Fin n → ℕ) (h : ∀ j, μ j.succ j.succ = α j / 2) {y : Fin n → ℂ}
    (hy : ∀ j, y j ≠ 0) : matrix_linear_eventually_lem_106 μ (matrixLinearDef_900 y) = ∏ j, y j ^ α j := by
  have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [matrix_linear_eventually_lem_106, matrixLinearDef_900, trace, diag_apply, mul_diagonal, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_zero,
    zero_add, Matrix.map_apply, h, complexAnalyticDef_42, Finset.mul_sum, exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  conv_rhs => rw [← exp_log (hy j), ← exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem matrix_linear_eq_lem_13014 (H : MatrixLinearNs44) {γ : IsMultiplicativeSpectrumPoint (g + (n + 1))} {γ₀ : IsMultiplicativeSpectrumPoint g} {l : artinGaloisDef_1040 g → ℤ} {κ} (d : CoreArithmeticNs518 γ γ₀ (IsNormLePred22 n l) κ) {τ : ArtinGaloisNs1088 g}
    (hτ : τ ∈ absDef_314 g) (v : artinGaloisDef_1040 g → ℝ) {s : ArtinGaloisNs1088 (n + 1)} (hs : s.IsSymm) : arithmeticAction γ.1 (IsConvexMeasureExistsPred2 τ (IsNormLePred22 n v) s) =
      IsConvexMeasureExistsPred2 (arithmeticAction γ₀.1 τ) (IsNormLePred22 n (toR (combinatoricsGraphDef_32 γ₀.1) *ᵥ v + fun i => (l i : ℝ))) (s + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 κ) +
        (-(artinGaloisDef_26 (fun i => (l i : ℝ)) (toR (combinatoricsGraphDef_32 γ₀.1) *ᵥ v) : ℂ)) • single 0 0 1) := by
  have e : submoduleMatrixMatrixDef_2 (matrixLinearDef_836 (IsNormLePred22 n l)) = IsNormLePred22 n fun i => (l i : ℝ) := by
    rw [matrixLinearDef_836, submoduleMatrixMatrixDef_2, matrix_linear_eq_lem_8064 _ Int.cast_zero, matrix_linear_eq_lem_8064 _ Rat.cast_zero]
    simp
  rw [H.polynomial_rings_mem_lem_434 hτ _ hs d, mvpolyPolyDef_12, e, matrix_lt_lem_50, matrix_linear_eq_zero_lem_1446, matrixLinearDef_962, Matrix.mul_assoc, Matrix.mul_assoc, matrix_lt_lem_50 (J _ _), matrix_lt_lem_50 (J _ _),
    matrix_linear_eq_lem_4654, matrix_linear_eq_lem_4654, add_assoc]
  congr 2
  have := sum_eq_lem_88 (fun i => (l i : ℝ)) (toR (combinatoricsGraphDef_32 γ₀.1) *ᵥ v)
  rw [artinGaloisDef_26] at this
  rw [this, artinGaloisDef_26]
  ext i j
  simp only [matrixMatrixDef_14, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply]
  split_ifs <;> simp
  ring

theorem polynomial_rings_eq_lem_7236 (H : MatrixLinearNs44) (mvpolyPolyDef_720 : IsMatrixNormExistsPred10) (complex_analytic_eq_of_nat_deg_lem : IsDiffOnDiffMatrixIffPred) (l : ConvexMeasureCellNs8 g M 𝒯) {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} {IsPrimeAbsMemPred : Subgroup (IsMultiplicativeSpectrumPoint (g + (n + 1)))}
    (ex : ∀ γ₀ ∈ Γ, ∀ x : artinGaloisDef_1040 g → ℤ, ∃ γ ∈ IsPrimeAbsMemPred, CoreArithmeticNs518 γ γ₀ (IsNormLePred22 n x) 0) {μ : MatrixLinearNs1734 (n + 1) ℚ} {u : ArtinGaloisNs1088 (g + (n + 1)) → ℂ}
    (h : SchemesCurvesNs410 M (2 * k) μ u) (i : MatrixLinearNs92 IsPrimeAbsMemPred k u) (hm : μ 0 0 = m) : DiffOnDiffStruct2 Γ k m fun τ z => u (sumDef_8 (τ, z, 1)) := by
  have h_eq_hyp_3276 : ∀ τ ∈ absDef_314 g, ∀ (v : artinGaloisDef_1040 g → ℝ) (t : ℂ),
      u (IsConvexMeasureExistsPred2 τ (IsNormLePred22 n v) (0 + t • single 0 0 1)) = complexAnalyticDef_42 (m * t) * u (IsConvexMeasureExistsPred2 τ (IsNormLePred22 n v) 0) := fun τ a v t => by
    rw [H.convex_measure_eq_lem_7214 a _ isSymm_zero, h.idx _ (H.convex_measure_mem_lem_12 a _ isSymm_zero) _ (matrix_exists_lem_116 t), matrix_eq_zero_lem_236, hm, Rat.cast_natCast]
  have e0 : complexAnalyticDef_42 0 = 1 := by simp [complexAnalyticDef_42]
  have coreArithmeticDef_1900 : ∀ τ ∈ absDef_314 g, ∀ v, artinGaloisDef_1574 m (fun τ z => u (sumDef_8 (τ, z, 1))) τ v = u (IsConvexMeasureExistsPred2 τ (IsNormLePred22 n v) 0) := fun τ a v => by
    rw [artinGaloisDef_1574, matrix_linear_eq_lem_1898, matrix_linear_eq_zero_lem_146, h_eq_hyp_3276 τ a, mul_right_comm, ← tensor_liouville_eq_lem_242, add_neg_cancel, e0, one_mul]
  have law : ∀ γ₀ ∈ Γ, ∀ (x : artinGaloisDef_1040 g → ℤ), ∀ τ ∈ absDef_314 g, ∀ v,
      u (IsConvexMeasureExistsPred2 (arithmeticAction γ₀.1 τ) (IsNormLePred22 n (toR (combinatoricsGraphDef_32 γ₀.1) *ᵥ v + fun i => (x i : ℝ))) 0) =
        complexAnalyticDef_42 (m * (artinGaloisDef_26 (fun i => (x i : ℝ)) (toR (combinatoricsGraphDef_32 γ₀.1) *ᵥ v) : ℝ)) * ((den γ₀.1 τ).det ^ k * u (IsConvexMeasureExistsPred2 τ (IsNormLePred22 n v) 0)) := by
    intro γ₀ a x τ b v
    obtain ⟨γ, p, d⟩ := ex γ₀ a x
    have := i γ p _ (H.convex_measure_mem_lem_12 b (IsNormLePred22 n v) isSymm_zero)
    rw [H.core_arithmetic_eq_lem_76 d, H.matrix_linear_mem_lem_1160 b _ isSymm_zero, matrix_linear_eq_lem_13014 H d b v isSymm_zero,
      show (0 : ArtinGaloisNs1088 (n + 1)) + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 (0 : MatrixLinearNs1734 (n + 1) ℚ)) = 0 by ext; simp [matrixMatrixDef_14, submoduleMatrixMatrixDef_2],
      h_eq_hyp_3276 _ (PolynomialRingsNs244.polynomial_rings_mem_lem_578 H.sqrtNormIntegralDef γ₀ b)] at this
    rw [← this, ← mul_assoc, ← tensor_liouville_eq_lem_242, mul_neg, add_neg_cancel, e0, one_mul]
  refine ((complex_analytic_eq_of_nat_deg_lem g).2 Γ k m _).2 ⟨h.artin_galois_prop_lem_1672.comp (f := fun (p : (Fin g → Fin g → ℂ) × (Fin g → ℂ)) i j =>
    sumDef_8 (Matrix.of p.1, p.2, (1 : Fin n → ℂ)) i j) (Differentiable.differentiableOn (differentiable_pi.2 fun i =>
      differentiable_pi.2 fun j => ?_)) fun p a => (matrix_linear_mem_lem_2706 H complex_analytic_eq_of_nat_deg_lem (p := (Matrix.of p.1, p.2, 1))
        ⟨a, fun _ => one_ne_zero⟩).1, fun γ a τ b v => ?_, fun τ b v x => ?_, fun γ c c0 => ?_⟩
  · obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    have supp_coeff_eq_lem_16 : ∀ a b, Differentiable ℂ fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => IsNormLePred22 n p.2 a b := fun a b => by
      refine Fin.cases ?_ (fun b => ?_) b
      · show Differentiable ℂ fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => p.2 a
        fun_prop
      · exact differentiable_const (0 : ℂ)
    simp only [sumDef_8, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    rcases i with i | i <;> rcases j with j | j
    · show Differentiable ℂ fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => p.1 i j
      fun_prop
    · exact supp_coeff_eq_lem_16 i j
    · exact supp_coeff_eq_lem_16 j i
    · exact differentiable_const (matrixLinearDef_900 1 i j)
  · have := law γ a 0 τ b v
    rw [show (fun i => (((0 : artinGaloisDef_1040 g → ℤ) i : ℤ) : ℝ)) = 0 by funext i; simp, add_zero, artinGaloisDef_26, zero_dotProduct, ofReal_zero,
      mul_zero, e0, one_mul] at this
    rw [coreArithmeticDef_1900 _ (PolynomialRingsNs244.polynomial_rings_mem_lem_578 H.sqrtNormIntegralDef γ b), coreArithmeticDef_1900 τ b, this]
  · have := law 1 Γ.one_mem x τ b v
    have d1 : den (1 : IsMultiplicativeSpectrumPoint g).1 τ = 1 := by
      ext i j
      simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, one_apply]
    rw [PolynomialRingsNs244.core_arithmetic_eq_lem_248 H.sqrtNormIntegralDef, show toR (combinatoricsGraphDef_32 (1 : IsMultiplicativeSpectrumPoint g).1) = 1 by ext i j; simp [toR, combinatoricsGraphDef_32, one_apply, apply_ite], one_mulVec, d1,
      det_one, one_pow, one_mul] at this
    rw [coreArithmeticDef_1900 τ b, coreArithmeticDef_1900 τ b, this, artinGaloisDef_26]
  · obtain ⟨C, C0, b⟩ := h.IsMvpolyPolyCardExistsPred10
    choose D hD using fun x : MatrixLinearNs1568 g M => mvpolyPolyDef_720 g (fun i => ((x i : ℕ) : ℚ) / M) c c0
    obtain ⟨γ', d⟩ := H.PolynomialRingsStruct354 γ (0 : MatrixLinearNs2262 g (n + 1) ℤ) isSymm_zero fun i j => ⟨0, by simp [matrixLinearDef_836]⟩
    refine ⟨C * ‖D‖ ^ (2 * k), fun τ t mvpolyPolyIdealDef_138 v => ?_⟩
    have a := PolynomialRingsNs244.polynomial_rings_mem_lem_578 H.sqrtNormIntegralDef γ t
    have t0 := H.convex_measure_mem_lem_12 t (0 : MatrixLinearNs2262 g (n + 1) ℝ) isSymm_zero
    have n0 := H.det_norm_eq_lem_20 l d.prop_fld_1120 t0 k
    rw [H.matrix_eq_lem_1976 d t0, H.core_arithmetic_eq_lem_76 d, H.matrix_linear_mem_lem_1160 t _ isSymm_zero] at n0
    have n1 : ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ≤ ‖D‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x =>
      (hD x _ t mvpolyPolyIdealDef_138).trans ((le_abs_self _).trans (norm_le_pi_norm D x))
    rw [coreArithmeticDef_1900 _ a]
    refine (b _ (H.convex_measure_mem_lem_12 a _ isSymm_zero)).trans ?_
    rw [H.matrix_linear_eq_lem_4888 a _ isSymm_zero, H.matrix_linear_mem_lem_1160 a _ isSymm_zero, exp_norm_eq_lem_58, norm_one, mul_one, n0, mul_comm (‖_‖ ^ k),
      ← mul_assoc]
    gcongr

def TensorLiouvilleNs94 (n d : ℕ) : Set (MatrixLinearNs1734 (n + 1) ℚ) := {μ | μ.IsSymm ∧ μ 0 0 = d / 2 ∧ ∀ j : Fin n, ∃ a : ℕ, μ j.succ j.succ = a / 2}

theorem matrix_eq_lem_1906 : MatrixLinearNs1280 (TensorLiouvilleNs94 n) := by
  refine ⟨⟨isSymm_zero, by simp, fun _ => ⟨0, by simp⟩⟩, fun i j a x b y => ⟨x.1.add y.1, ?_, fun l => ?_⟩⟩
  · rw [Matrix.add_apply, x.2.1, y.2.1, Nat.cast_add, add_div]
  · obtain ⟨p, hp⟩ := x.2.2 l
    obtain ⟨q, hq⟩ := y.2.2 l
    exact ⟨p + q, by rw [Matrix.add_apply, hp, hq, Nat.cast_add, add_div]⟩

theorem matrix_linear_mem_lem_2186 (H : MatrixLinearNs44) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (G : CoreArithmeticNs3170 g M c 𝒯) (coreArithmeticDef_2492 : DetStruct g (n + 1) M 𝒯) (D : TensorLiouvilleNs16 g (n + 1) M (submoduleDef_44 n)) :
    ∃ d₀ m₀ : ℕ, (∀ i, (fun T => D.θ T i) ∈ CoreArithmeticNs3754 g M d₀ (TensorLiouvilleNs94 n m₀)) ∧
      ∀ (s : ℂ) x, prod_eq_lem_2 D.α (s • x) = s ^ d₀ • prod_eq_lem_2 D.α x := by
  have : ∀ (o : complexAnalyticDef_96 (n + 1)) i, ∃ a : ℕ, suppCoeffDef o i * suppCoeffDef o i = a := fun o i => by
    rcases o with _ | p
    · exact ⟨0, by simp [suppCoeffDef]⟩
    · simp only [suppCoeffDef, Option.elim]
      split_ifs
      exacts [⟨1, by simp⟩, ⟨0, by simp⟩]
  choose matrixDef_726 h_eq_hyp_8556 using this
  obtain ⟨d₀, m₀, h⟩ : ∃ d₀ m₀ : ℕ, ∀ i, ∑ x ∈ (D.α i).support, D.α i x = d₀ ∧
      ∑ x ∈ (D.α i).support, D.α i x * matrixDef_726 x.1 0 = m₀ := by
    rcases isEmpty_or_nonempty (Fin D.n) with e | ⟨⟨i₀⟩⟩
    · exact ⟨0, 0, fun i => e.elim i⟩
    refine ⟨_, _, fun i => ⟨(D.hom i i₀).1, Nat.cast_injective (R := ℚ) (a₂ := ∑ x ∈ (D.α i₀).support,
      D.α i₀ x * matrixDef_726 x.1 0) ?_⟩⟩
    have := (D.hom i i₀).2 _ (Submodule.mem_span_singleton_self _)
    have e : ∀ y : Fin (n + 1) → ℚ, y ⬝ᵥ (single 0 0 1 : MatrixLinearNs1734 (n + 1) ℚ) *ᵥ y = y 0 * y 0 := fun y => by
      simp [dotProduct, mulVec, Matrix.single_apply, ite_and]
    simpa only [Finsupp.sum, e, h_eq_hyp_8556, Nat.cast_sum, Nat.cast_mul] using this
  refine ⟨d₀, m₀, fun i => ?_, fun s x => funext fun i => ?_⟩
  · have := sum_prod_mem_lem_52 matrix_eq_lem_1906 (D.α i).support fun x _ => matrix_linear_mem_lem_1442 matrix_eq_lem_1906 ((matrix_linear_eq_lem_2390 H mvpoly_poly_eq_lem_1986 G coreArithmeticDef_2492 x).submoduleAbsDef (Q := TensorLiouvilleNs94 n (matrixDef_726 x.1 0))
      ⟨Matrix.IsSymm.ext fun a b => by simp [PolynomialRingsNs58.core_arithmetic_le_lem_90, mul_comm], by simp [PolynomialRingsNs58.core_arithmetic_le_lem_90, h_eq_hyp_8556], fun j => ⟨matrixDef_726 x.1 j.succ, by
        simp [PolynomialRingsNs58.core_arithmetic_le_lem_90, h_eq_hyp_8556]⟩⟩) (D.α i x)
    simp only [mul_one, (h i).1, (h i).2] at this
    convert this using 1
    funext T
    simp [TensorLiouvilleNs16.θ, prod_eq_lem_2, Finsupp.prod]
  · simp only [prod_eq_lem_2, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, (h i).1]

theorem matrix_linear_iff_lem_978 (H : MatrixLinearNs44) (st : IsMvpolyPolyExistsPred148) (mvpolyPolyDef_720 : IsMatrixNormExistsPred10) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (complex_analytic_eq_of_nat_deg_lem : IsDiffOnDiffMatrixIffPred) (G : CoreArithmeticNs3170 g M c 𝒯) (coreArithmeticDef_2492 : DetStruct g (n + 1) M 𝒯)
    (D : TensorLiouvilleNs16 g (n + 1) M (submoduleDef_44 n)) {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} {IsPrimeAbsMemPred : Subgroup (IsMultiplicativeSpectrumPoint (g + (n + 1)))} (hP : ∀ γ ∈ IsPrimeAbsMemPred, MatrixLinearNs1276 γ)
    (ex : ∀ γ₀ ∈ Γ, ∀ x : artinGaloisDef_1040 g → ℤ, ∃ γ ∈ IsPrimeAbsMemPred, CoreArithmeticNs518 γ γ₀ (IsNormLePred22 n x) 0) {h : ArtinGaloisNs1088 (g + (n + 1)) → ℂ} (hh : h ∈ F.polynomial_rings_iff_lem_218 D.θ) :
    ∃ f ∈ IsSubmoduleAbsSumExistsPred2 Γ n, ∀ p ∈ convex_measure_eq_lem g n, f p = 0 ↔ ∃ γ ∈ IsPrimeAbsMemPred, h (arithmeticAction γ.1 (sumDef_8 p)) = 0 := by
  classical
  obtain ⟨k, P, hom, -, rfl⟩ := hh
  obtain ⟨d₀, m₀, t1, t2⟩ := matrix_linear_mem_lem_2186 H mvpoly_poly_eq_lem_1986 G coreArithmeticDef_2492 D
  obtain ⟨e, e0, core_arithmetic_eq_lem_15206⟩ := wt H st G.polynomial_rings_prop_lem_952 (θ := co (r := n + 1) M) fun T t x => matrix_linear_eq_lem_7618 mvpoly_poly_eq_lem_1986 t x
  obtain ⟨S, hS⟩ := coreArithmeticDef_2492.fin
  have w := matrix_linear_mem_lem_1442 matrix_eq_lem_1906 (matrix_linear_mem_of_mvpoly_poly_lem_86 matrix_eq_lem_1906 t1 hom) (2 * e)
  rw [mul_assoc] at w
  obtain ⟨j, Φ, a, b, d⟩ := exp_norm_eq_lem_4 H G.polynomial_rings_prop_lem_952 hP (Γ₁ := artin_galois_eq_lem_4852 g (n + 1) M) (polynomial_rings_exists_lem_764 S.finite_toSet fun γ m =>
    ((hS γ (hP γ m)).2).imp fun _ x => ⟨x.1, x.2.2⟩) matrix_eq_lem_1906 w fun γ m T t => by
      obtain ⟨m1, log_sum_prod_exists_lem⟩ := (coreArithmeticDef_2492.mem γ).1 m
      obtain ⟨s, -, hs⟩ := log_sum_prod_exists_lem T t
      have : eval (s ^ d₀ • prod_eq_lem_2 D.α (co M T)) P = (s ^ d₀) ^ k * eval (prod_eq_lem_2 D.α (co M T)) P :=
        PolynomialRingsNs244.artin_galois_le_of_mvpoly_poly_lem_74 hom (RingHom.id ℂ) (s ^ d₀) _
      change eval (prod_eq_lem_2 _ _) P ^ _ = _ * eval (prod_eq_lem_2 _ _) P ^ _
      rw [pow_mul _ e, ← core_arithmetic_eq_lem_15206 γ m1 log_sum_prod_exists_lem T t s hs, hs, t2, this]
      ring
  obtain ⟨s, u, x, rfl⟩ := split H hP a (fun μ h => h.1) b
  have : ∀ μ : MatrixLinearNs1734 (n + 1) ℚ, ∃ α : Fin n → ℕ, μ ∈ s → ∀ j, μ j.succ j.succ = α j / 2 := fun μ => by
    by_cases m : μ ∈ s
    · choose α hα using (x μ m).1.2.2
      exact ⟨α, fun _ => hα⟩
    · exact ⟨0, fun k => absurd k m⟩
  choose α hα using this
  refine ⟨_, ⟨_, j * (e * (k * m₀)), s.image α, fun a => ∑ μ ∈ s.filter fun μ => α μ = a, fun τ z => u μ (sumDef_8 (τ, z, 1)),
    fun a _ => sum_mem_lem_1196 _ fun μ m => polynomial_rings_eq_lem_7236 H mvpolyPolyDef_720 complex_analytic_eq_of_nat_deg_lem G.polynomial_rings_prop_lem_952 ex (x μ (Finset.mem_filter.1 m).1).2.1
      (x μ (Finset.mem_filter.1 m).1).2.2 (by
        rw [(x μ (Finset.mem_filter.1 m).1).1.2.1]
        push_cast
        ring), rfl⟩, fun p hp => Iff.trans (Eq.congr_left ?_) ((d _ (matrix_linear_mem_lem_2706 H complex_analytic_eq_of_nat_deg_lem hp).1).trans (by simp [e0.ne']))⟩
  rw [Finset.sum_apply, ← Finset.sum_fiberwise_of_maps_to fun μ m => Finset.mem_image_of_mem α m]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ m => ?_
  obtain ⟨m1, rfl⟩ := Finset.mem_filter.1 m
  rw [matrix_linear_eq_lem_13178 p, (x μ m1).2.1.idx _ (matrix_linear_mem_lem_2706 H complex_analytic_eq_of_nat_deg_lem (p := (p.1, p.2.1, 1)) ⟨hp.1, fun _ => one_ne_zero⟩).1 (matrixLinearDef_900 p.2.2)
    (isSymm_diagonal _), prod_eq_lem_380 μ _ (hα μ m1) hp.2, mul_comm]

end OptimalSubvarieties.MatrixLinearNs2022
