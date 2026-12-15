import Proofs.PolynomialRings.ComplexAnalyticNs108DiffOnDiff
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MvPolynomial (eval)
variable {g : ℕ}

theorem polynomial_rings_eq_lem_1498 (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (γ : IsMultiplicativeSpectrumPoint g) {v : complexAnalyticDef_90 g} (core_arithmetic_eq_lem_15176 : v ∈ ArtinGaloisNs2080 g) : sym (complexAnalyticDef_36 γ v) = arithmeticAction γ.1 (sym v) := by
  obtain ⟨h1, -, h2, -⟩ := (core_arithmetic_eq_lem_9840 g).2.2.2 γ v core_arithmetic_eq_lem_15176
  rw [← fromBlocks_toBlocks (complexAnalyticDef_30 ℂ γ), fromBlocks_mul_fromRows, fromRows_mul] at h2
  have h3 := congrArg toRows₁ h2
  simp only [toRows₁_fromRows, Matrix.mul_one] at h3
  exact (mul_nonsing_inv_cancel_right _ _ h1.isUnit).symm.trans (congrArg (· * (den γ.1 (sym v))⁻¹) h3.symm)

theorem cont_le_lem_16 : Continuous (sym (g := g)) := continuous_matrix fun i j => by
  simp only [sym, of_apply]
  split_ifs <;> exact continuous_apply _

theorem polynomial_rings_le_lem_1356 {G : Type} [Group G] {K c c' : ℕ} {lam : G → Prop} (h : ArtinGaloisClosureNs K c lam) (hc : c ≤ c') : ArtinGaloisClosureNs K c' lam :=
  h.imp fun _ h γ => (h γ).trans hc

theorem polynomial_rings_eq_lem_4640 {τ : ArtinGaloisNs1088 g} {Y Y' : ℝ} (h : ConvexMeasurePermNs τ Y) (hY : Y ≤ Y') : ConvexMeasurePermNs τ Y' := by
  obtain ⟨𝔫, N, h1, h2, h3, h4, h5⟩ := h
  exact ⟨𝔫, N, h1, h2, h3, h4, h5.trans hY⟩

theorem prime_dvd_of_exp_lem {n : ℕ} {B : ℝ} (p p' : Fin n → ℕ → Prop)
    (h : ∀ i, ∃ CoreArithmeticNs1070 : ℕ, 0 < CoreArithmeticNs1070 ∧ (CoreArithmeticNs1070 : ℝ) ≤ Real.exp B ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ CoreArithmeticNs1070 → p i l)
    (h' : ∀ i, ∃ CoreArithmeticNs1070 : ℕ, 0 < CoreArithmeticNs1070 ∧ (CoreArithmeticNs1070 : ℝ) ≤ Real.exp B ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ CoreArithmeticNs1070 → p' i l) :
    ∃ CoreArithmeticNs1070 : ℕ, 0 < CoreArithmeticNs1070 ∧ (CoreArithmeticNs1070 : ℝ) ≤ Real.exp (n * (2 * B)) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ CoreArithmeticNs1070 → ∀ i, p i l ∧ p' i l := by
  choose a a1 a2 a3 using h
  choose b mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 using h'
  refine ⟨∏ i, a i * b i, Finset.prod_pos fun i _ => mul_pos (a1 i) (mvpoly_poly_eq_lem_1986 i), ?_, fun l hl hd i => ?_⟩
  · rw [Nat.cast_prod, Real.exp_nat_mul]
    refine (Finset.prod_le_prod₀ (g := fun _ => Real.exp (2 * B)) (fun i _ => Nat.cast_nonneg _)
      fun i _ => ?_).trans_eq (by simp)
    rw [Nat.cast_mul, two_mul, Real.exp_add]
    exact mul_le_mul (a2 i) (polynomial_rings_eq_lem_4406 i) (Nat.cast_nonneg _) (Real.exp_pos _).le
  · have := Finset.dvd_prod_of_mem (fun i => a i * b i) (Finset.mem_univ i)
    exact ⟨a3 i l hl fun h => hd ((h.mul_right _).trans this), polynomial_rings_eq_lem_3516 i l hl fun h => hd ((h.mul_left _).trans this)⟩

theorem polynomial_rings_eq_lem_2166 : IsPolynomialRingsEqPred1378 := by
  intro core_arithmetic_eq_lem_9840 _ complex_analytic_eq_lem_560 core_arithmetic_eq_lem_7168 core_arithmetic_eq_lem_18438 g c₀ d _
  obtain ⟨c1, h1⟩ := complex_analytic_eq_lem_560 g c₀
  obtain ⟨c2, h2⟩ := core_arithmetic_eq_lem_7168 g c₀
  obtain ⟨matrix_linear_eq_lem_12938, h3⟩ := core_arithmetic_eq_lem_18438 g c₀
  refine ⟨(c1 + 2) * (c2 + matrix_linear_eq_lem_12938) + 2, fun e _ X h S Γ ρ hX a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 a7 core_arithmetic_le_lem_6554 artin_galois_le_lem_2288 => ?_⟩
  obtain ⟨r, y, n, β, convex_measure_exists_lem_240, T, A, a, τ₀, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 d e X h S Γ ρ hX a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 a7 core_arithmetic_le_lem_6554 artin_galois_le_lem_2288
  refine ⟨r, y, n, β, convex_measure_exists_lem_240, T, hP, fun s hs 𝔥 N v K κ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 => ?_⟩
  by_cases polynomial_rings_eq_of_mvpoly_poly_lem_560 : ConvexMeasurePermNs (sym (complexAnalyticDef_116 false s.2.1)) (X ^ ((c1 + 2) * (c2 + matrix_linear_eq_lem_12938) + 2))
  · exact Or.inl polynomial_rings_eq_of_mvpoly_poly_lem_560
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have val_fld_3716 : 1 ≤ X + K := by linarith
  have hno : ∀ c ≤ c2 + matrix_linear_eq_lem_12938, ¬ ConvexMeasurePermNs (sym (complexAnalyticDef_116 false s.2.1)) ((X ^ c1) ^ c) := fun c hc h => polynomial_rings_eq_of_mvpoly_poly_lem_560 (polynomial_rings_eq_lem_4640 h (by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hX1 (by nlinarith [Nat.mul_le_mul_left c1 hc])))
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ val_fld_3716 (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ val_fld_3716 (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have hB : ∀ c ≤ c2 + matrix_linear_eq_lem_12938, Real.exp ((X ^ c1 + K) ^ c) ≤ Real.exp ((X + K) ^ ((c1 + 2) * (c2 + matrix_linear_eq_lem_12938))) :=
    fun c hc => Real.exp_le_exp.2 (by
      rw [pow_mul]
      exact (pow_le_pow_left₀ (by positivity) hW _).trans (pow_le_pow_right₀ (one_le_pow₀ val_fld_3716) hc))
  have hN := polynomial_rings_eq_lem_3516.trans (Real.exp_le_exp.2 hXY)
  have matrix_linear_le_lem_796 : ((1 : ℕ) : ℝ) ≤ Real.exp ((X + K) ^ ((c1 + 2) * (c2 + matrix_linear_eq_lem_12938))) := by
    rw [Nat.cast_one]
    exact Real.one_le_exp (by positivity)
  refine Or.inr ((prime_dvd_of_exp_lem (B := (X + K) ^ ((c1 + 2) * (c2 + matrix_linear_eq_lem_12938))) _ _ (fun i => ?_) fun i => ?_).imp
    fun CoreArithmeticNs1070 h => ⟨h.1, h.2.1.trans (Real.exp_le_exp.2 ?_), h.2.2⟩)
  · by_cases hb : ∃ b, MatrixLinearNs2860 (fun u => complexAnalyticDef_116 false (β i u).1) b ∧ MatrixLinearNs2860 (fun u => complexAnalyticDef_116 true (β i u).1) (complexAnalyticDef_36 (κ i) b)
    swap
    · exact ⟨1, one_pos, matrix_linear_le_lem_796, fun _ _ _ h => absurd h hb⟩
    by_cases coeff_ne_zero_of_val_lem : complexAnalyticDef_116 true s.2.1 = complexAnalyticDef_36 (κ i) (complexAnalyticDef_116 false s.2.1)
    · exact ⟨1, one_pos, matrix_linear_le_lem_796, fun _ _ _ _ h => absurd coeff_ne_zero_of_val_lem h⟩
    obtain ⟨b, l1, sqrtNormIntegralDef⟩ := hb
    have hk := polynomial_rings_eq_lem_1498 core_arithmetic_eq_lem_9840 (κ i) l1.1
    obtain ⟨CoreArithmeticNs1070, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := (h2 Γ ρ (complexAnalyticDef_130 S) A a τ₀ _ α (κ i) (sym b) 𝔥 N v K hG hα _ ⟨s, hs, rfl⟩ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 hN l1.1
      (mem_closure_of_tendsto (f := fun (t : ℝ) j => sym (complexAnalyticDef_116 j (β i (t * I)).1)) (b := atTop)
        (tendsto_pi_nhds.2 fun j => by
          cases j
          · exact (cont_le_lem_16.tendsto _).comp l1.2
          · rw [← hk]
            exact (cont_le_lem_16.tendsto _).comp sqrtNormIntegralDef.2)
        ((eventually_gt_atTop 0).mono fun t ht => ⟨_, (hP.matrix_linear_le_of_matrix_lem_2 i).2 (t * I) (by simpa [MatrixLinearNs4] using ht), rfl⟩))
      ((hE i false).2 b l1) (hk ▸ (hE i true).2 _ sqrtNormIntegralDef)
      fun h => coeff_ne_zero_of_val_lem (((core_arithmetic_eq_lem_9840 g).2.1 _).1.symm.trans (congrArg mvpolyPolySuppDef_10 h))).resolve_left (hno _ (by omega))
    exact ⟨CoreArithmeticNs1070, n1, polynomial_rings_not_lem_24.trans (hB _ (by omega)), fun l hl hd _ _ v' => polynomial_rings_le_lem_1356 (convexMeasureDef_106 l hl hd v') (by nlinarith)⟩
  · by_cases coeff_ne_zero_of_val_lem : ρ false (T i) = 1
    · exact ⟨1, one_pos, matrix_linear_le_lem_796, fun _ _ _ h => absurd coeff_ne_zero_of_val_lem h⟩
    obtain ⟨CoreArithmeticNs1070, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := (h3 Γ ρ (complexAnalyticDef_130 S) A a τ₀ _ α (T i) 𝔥 N v K hG hα _ ⟨s, hs, rfl⟩ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 hN (hE i false).1
      coeff_ne_zero_of_val_lem (hP.threeSiteGhzOrWittVar i false).1 (hP.threeSiteGhzOrWittVar i false).2).resolve_left (hno _ (by omega))
    exact ⟨CoreArithmeticNs1070, n1, polynomial_rings_not_lem_24.trans (hB _ (by omega)), fun l hl hd _ => polynomial_rings_le_lem_1356 (convexMeasureDef_106 l hl hd) (by nlinarith)⟩
  · have := hP.card
    calc (n : ℝ) * (2 * (X + K) ^ ((c1 + 2) * (c2 + matrix_linear_eq_lem_12938)))
        ≤ (X + K) * ((X + K) * (X + K) ^ ((c1 + 2) * (c2 + matrix_linear_eq_lem_12938))) := by gcongr <;> linarith
      _ = _ := by ring

end MatrixLinearNs2372.ComplexAnalyticNs108
