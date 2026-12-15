import Proofs.MatrixLinear.NMatrixLinearEq
import Proofs.PolynomialRings.SchemeSettingPolynomialRingsEq
import Proofs.CoreArithmetic.CoreArithmeticNs2630ArtinGaloisEq
import Proofs.PolynomialRings.AbelianHeightsExpEq114Part3
import Proofs.PolynomialRings.AbelianHeightsCardEq342
import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEqPart15
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart11
import Proofs.MatrixLinear.AbelianHeightsAbsSumLePart5
import Proofs.CoreArithmetic.AbelianHeightsMatrixEq352Part2
import Proofs.PolynomialRings.AbelianHeightsExpEq114Part2
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart3

set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.N
open MatrixLinearNs2372.SchemeSetting Arithmetic2.AbelianHeights Matrix Complex MvPolynomial

theorem polynomial_rings_eq_lem_6924 : CoreArithmeticNs3868.IsMatrixExistsPred254 fun g => 2 * IsCoreArithmeticLePred268 g (zmodZmodDef g) := by
  have h := core_arithmetic_eq_lem_8640 _
    (fun g c => max (CoreArithmeticNs3868.expCardDef g c) (IsCoreArithmeticLePred268 g (zmodZmodDef g))) matrix_linear_eq_lem_14128 matrix_linear_eq_lem_4086
    (fun g c hc M hM => matrix_linear_prop_lem_790 g c hc M ((le_max_left _ _).trans hM))
    (abs_eq_lem_1252 matrix_linear_eq_lem_14128 core_arithmetic_eq_lem_8582
      matrix_linear_eq_lem_9744)
  convert h using 3 with g
  rw [max_eq_right (show _ ≤ IsCoreArithmeticLePred268 g (zmodZmodDef g) from CoreArithmeticNs2630.core_arithmetic_le_lem_6108 g (abelian_heights_lt_lem_88 g)), max_eq_left (Nat.succ_pos _)]

theorem polynomial_rings_eq_lem_6816 : CoreArithmeticNs3868.IsMatrixLinearExistsPred302 abelianHeightsDef_840 := by
  have h := matrix_linear_eq_lem_8576 _ (fun g c => max (CoreArithmeticNs3868.matrixLinearDef_234 g c) (coreArithmeticDef_406 g (zmodZmodDef g)))
    matrix_linear_eq_lem_14128 matrix_linear_eq_lem_4086 core_arithmetic_eq_lem_8582 matrix_linear_eq_lem_9744
    fun g c hc M hM => polynomial_rings_eq_lem_7298 g c hc M ((le_max_left _ _).trans hM)
  have h' : CoreArithmeticNs3868.IsMatrixLinearExistsPred142 fun g => 2 * coreArithmeticDef_406 g (zmodZmodDef g) := by
    convert h using 3 with g
    rw [max_eq_right (show _ ≤ coreArithmeticDef_406 g (zmodZmodDef g) from CoreArithmeticNs2630.core_arithmetic_le_lem_1864 g (abelian_heights_lt_lem_88 g)), max_eq_left (Nat.succ_pos _)]
  exact polynomial_rings_eq_lem_990 _ _ (mvpoly_poly_mem_lem_70 matrix_linear_eq_lem_9744)
    (core_arithmetic_prop_lem_3878 matrix_linear_eq_lem_14128 core_arithmetic_eq_lem_8174) polynomial_rings_eq_lem_6924 matrix_linear_eq_lem_9744 h'
    prime_eq_lem_94 polynomial_rings_eq_lem_5800
    (combinatorics_graph_eq_lem_1624 abs_ne_zero_lem_50 polynomial_rings_eq_lem_548)
    linear_recurrence_eq_lem_178

theorem polynomial_rings_eq_lem_7280 (g M n : ℕ) (hn : 0 < n) (hM : coreArithmeticDef_406 g n ≤ M) : IsExpNormSumExistsPred g M n := by
  haveI : NeZero M := ⟨by unfold coreArithmeticDef_406 at hM; omega⟩
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have core_arithmetic_eq_lem_23628 : (1 : ℝ) ≤ (6 * (n : ℝ) ^ 2) ^ g := one_le_pow₀ (by nlinarith)
  rintro τ ⟨hτ, r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩
  obtain ⟨⟨c', linear_recurrence_eq_lem_486⟩, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := norm_prop_of_matrix_exp_lem g (1 / n) (by positivity) M ((CoreArithmeticNs2630.core_arithmetic_le_lem_1864 g hn).trans hM) _ core_arithmetic_eq_lem_23628
    (fun c => tsum_le_of_sum_le' (by positivity) (CoreArithmeticNs2630.exp_sum_le_lem_24 hn
      (by have : 0 ≤ Real.pi * (1 / (n : ℝ)) ^ 2 := by positivity
          linarith)
      (fun i => by positivity) fun i => (div_le_one hM').2 (Nat.cast_le.2 (c.1 i).2.le))) τ
    ⟨r1, fun i j => le_min (r2 i j) (by have := r2 j i; rwa [hτ.1.apply i j] at this), matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩
  have e : (matrix_linear_exists_lem_22 g n : ℝ) = ((6 * (n : ℝ) ^ 2) ^ g) ^ 4 ^ g + 32 * n := by rw [matrix_linear_exists_lem_22, ← pow_mul]; push_cast; rfl
  have h7 := le_self_pow₀ core_arithmetic_eq_lem_23628 (by positivity : 4 ^ g ≠ 0)
  have hδ : 1 / (matrix_linear_exists_lem_22 g n : ℝ) ≤ min (1 / 2) (Real.pi * (1 / n) / 32) := by
    refine (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 32 * n) (by linarith)).trans
      (le_min (one_div_le_one_div_of_le two_pos (by linarith)) ?_)
    rw [show Real.pi * (1 / (n : ℝ)) / 32 = Real.pi / (32 * n) by field_simp]
    exact div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) (by positivity)
  refine ⟨⟨complex_analytic_eq_lem_4.symm c', hδ.trans ?_⟩, fun i => ?_, fun T hT => ?_⟩
  · rwa [core_arithmetic_eq_lem_6676, norm_mul, norm_eq_lem_322, one_mul, Equiv.apply_symm_apply]
  · rw [core_arithmetic_eq_lem_6676, norm_mul, norm_eq_lem_322, one_mul]; linarith [linear_recurrence_eq_lem_500 (complex_analytic_eq_lem_4 i)]
  · rw [prod_eq, norm_mul, norm_prod, Finset.prod_eq_one fun i _ => norm_eq_lem_322 i, one_mul, polynomial_rings_eq_lem_3780]
    refine (linear_recurrence_eq_lem_320 _ ((polynomial_rings_iff_lem_240 T).1 (core_arithmetic_iff_lem_96.1 hT))).trans ?_
    rw [Finset.card_map, card_eq_lem_270 (core_arithmetic_iff_lem_96.1 hT)]
    have matrix_linear_mem_lem_1702 : 0 ≤ ∑ i, (τ i i).im := Finset.sum_nonneg fun i _ => le_trans (by positivity) (r1 i)
    exact mul_le_mul (by linarith) (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hδ matrix_linear_mem_lem_1702)))
      (Real.exp_pos _).le (Nat.cast_nonneg _)

theorem polynomial_rings_eq_lem_6604 : IsAbelianHeightsLtPred34 := by
  intro g n M hn hM hd
  haveI : NeZero M := ⟨hM.ne'⟩
  have mvpolyPolyDerivDef_18 : abelianHeightsDef_840 g ∣ M := ((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans hd
  have core_arithmetic_le_lem_3474 : 4 ∣ M := dvd_trans ⟨IsCoreArithmeticLePred268 g (zmodZmodDef g) * coreArithmeticDef_406 g (zmodZmodDef g), by rw [abelianHeightsDef_840]; ring⟩ mvpolyPolyDerivDef_18
  have d2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ core_arithmetic_le_lem_3474
  have h₁ := polynomial_rings_eq_lem_7280 g M n hn (Nat.le_of_dvd hM ((dvd_mul_left _ _).trans hd))
  have h₂ := (polynomial_rings_eq_lem_6816 g).2 M hM mvpolyPolyDerivDef_18
  have h₃ := matrix_linear_exists_lem_44 g M hM (((dvd_mul_left _ _).trans (dvd_mul_right _ _)).trans hd)
  have h₄ := (core_arithmetic_prop_lem_3618 g 2 le_rfl).2 M hM core_arithmetic_le_lem_3474 d2
  have h₅ := (polynomial_rings_eq_lem_6924 g).2 M hM ((dvd_mul_right _ _).trans mvpolyPolyDerivDef_18)
  refine ⟨core_arithmetic_le_lem_3474, ⟨diff_on_diff_matrix_mem_lem, fun T hT => card_eq_lem_270 (core_arithmetic_iff_lem_96.1 hT), det_eq_lem_118 d2, prod_exists_lem_44 core_arithmetic_le_lem_3474,
    ⟨_, _, one_div_pos.2 (Nat.cast_pos.2 (by unfold matrix_linear_exists_lem_22; positivity)), h₁⟩, ?_, ?_, ?_, polynomial_rings_eq_zero_of_deriv_lem h₅⟩, h₁⟩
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

theorem polynomial_rings_dvd_lem_52 : IsAbelianHeightsExistsPred278 := by
  intro g L hL hd σ k hk τ hτ
  have core_arithmetic_le_lem_3474 : 4 ∣ L := dvd_trans ⟨IsCoreArithmeticLePred268 g (zmodZmodDef g) * coreArithmeticDef_406 g (zmodZmodDef g), by rw [abelianHeightsDef_840]; ring⟩ hd
  have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  obtain ⟨⟨k', hk'⟩, t, mvpolyPolyDef_862⟩ := polynomial_rings_exists_lem_402 (L := 2 * L ^ 2) (by positivity) k
  have h_eq_hyp_6690 : (k : ℂ) = k' + 2 * L ^ 2 * t := by exact_mod_cast mvpolyPolyDef_862
  have hσ : ∀ n : ℤ, σ (ex (n / (2 * L ^ 2))) = ex (n * k / (2 * L ^ 2)) := by
    intro n
    rw [div_eq_mul_one_div, polynomial_rings_eq_lem_1718, map_zpow₀, hk, ← polynomial_rings_eq_lem_1718, mul_div_assoc]
  have h_step_hyp_24042 : σ (IsPolynomialRingsLtPred52 L 1) = IsPolynomialRingsLtPred52 L k' := by
    have e1 : IsPolynomialRingsLtPred52 L 1 = ex ((2 : ℤ) / (2 * L ^ 2)) := by
      rw [IsPolynomialRingsLtPred52, ex]; congr 1; push_cast; field_simp
    rw [e1, hσ, IsPolynomialRingsLtPred52, ex, exp_eq_exp_iff_exists_int]
    refine ⟨2 * t, ?_⟩
    rw [h_eq_hyp_6690]; push_cast; field_simp
  have hcop : Nat.Coprime k' L := by
    have hp : IsPrimitiveRoot (IsPolynomialRingsLtPred52 L 1) (L ^ 2) := by
      have := Complex.isPrimitiveRoot_exp (L ^ 2) (by positivity)
      simpa [IsPolynomialRingsLtPred52] using this
    have hq := hp.map_of_injective (f := σ) σ.injective
    have e : IsPolynomialRingsLtPred52 L k' = IsPolynomialRingsLtPred52 L 1 ^ k' := by
      rw [IsPolynomialRingsLtPred52, IsPolynomialRingsLtPred52, ← exp_nat_mul]; congr 1; push_cast; ring
    rw [h_step_hyp_24042, e] at hq
    exact Nat.Coprime.coprime_dvd_right (dvd_pow_self L two_ne_zero)
      ((hp.pow_iff_coprime (by positivity) k').1 hq)
  obtain ⟨w, hw⟩ := core_arithmetic_eq_lem_18086 g L hL k' hcop
  have hε : ∀ c : CoreArithmeticNs3768 g L, IsSumLtPred22 L k' c ≠ 0 := fun c => exp_ne_zero _
  obtain ⟨T, hT, hχ⟩ := core_arithmetic_eq_lem_3090 g L hL core_arithmetic_le_lem_3474 τ hτ
  have hχ' : ∀ c ∈ T, matrixDef_668 L τ c ≠ 0 := by
    rw [mvpolyPolyProdDef_52, map_prod, Finset.prod_ne_zero_iff] at hχ
    exact fun c hc => by simpa [matrixDef_484] using hχ c hc
  obtain ⟨τ', hτ', s, e⟩ := (polynomial_rings_eq_lem_6816 g).2 L hL hd
    (fun c => σ (matrixDef_668 L τ (w.symm c)) / IsSumLtPred22 L k' (w.symm c))
    (fun P hP => by
      have := polynomial_rings_eq_lem_2792 g L hL σ k' hcop h_step_hyp_24042 w hw τ hτ 0 (rename Sum.inl P) (by
        rintro _ ⟨ρ, hρ, z, s, r, rfl⟩
        have := hP _ ⟨ρ, hρ, s, rfl⟩
        rw [aeval_rename]
        exact this)
      rw [eval_rename] at this
      exact this)
    ⟨_, core_arithmetic_eq_lem_8952 g L hL k' core_arithmetic_le_lem_3474 hcop w hw T hT, by
      rw [mvpolyPolyProdDef_52, map_prod, Finset.prod_map, Finset.prod_ne_zero_iff]
      intro c hc
      simpa [hε] using hχ' c hc⟩
  have e' : ∀ c, σ (matrixDef_668 L τ c) = IsSumLtPred22 L k' c * (s * matrixDef_668 L τ' (w c)) := by
    intro c
    have := congrFun e (w c)
    simp only [Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul, matrixDef_484] at this
    rw [← this, mul_div_cancel₀ _ (hε c)]
  refine ⟨τ', hτ', s, fun h0 => ?_, fun y => ?_⟩
  · obtain ⟨c, hc, -⟩ := hT.2.2.2 (show ((0, 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈ _ from fun j => by simp)
    have := e' c
    rw [h0, zero_mul, mul_zero, map_eq_zero] at this
    exact hχ' c hc this
  · choose a p hp using fun j => polynomial_rings_exists_lem_402 hL (-y (.inr j))
    choose b q hq using fun j => polynomial_rings_exists_lem_402 hL (y (.inl j))
    have hp' : ∀ j, -(y (.inr j) : ℂ) = (a j : ℕ) + L * p j := fun j => by exact_mod_cast hp j
    have hq' : ∀ j, (y (.inl j) : ℂ) = (b j : ℕ) + L * q j := fun j => by exact_mod_cast hq j
    have h_step_hyp_43356 : ∀ j, ((fromBlocks (k • 1) 0 0 1 : AbelianHeightsNs14 g ℤ) *ᵥ y) (.inl j) = k * y (.inl j) := by
      intro j; simp [fromBlocks_mulVec, smul_mulVec]
    have yr : ∀ j, ((fromBlocks (k • 1) 0 0 1 : AbelianHeightsNs14 g ℤ) *ᵥ y) (.inr j) = y (.inr j) := by
      intro j; simp [fromBlocks_mulVec]
    have hdm : ∀ j, ((k' * (b j : ℕ) % L : ℕ) : ℂ) + L * ((k' * (b j : ℕ) / L : ℕ) : ℂ) = k' * (b j : ℕ) :=
      fun j => by exact_mod_cast Nat.mod_add_div (k' * (b j : ℕ)) L
    rw [sum_eq_lem_1106 τ _ (a, b) p q (fun j => by push_cast; field_simp; linear_combination hp' j)
        (fun j => by push_cast; field_simp; linear_combination hq' j),
      sum_eq_lem_1106 τ' _ (w (a, b)) p (fun j => ((k' * (b j : ℕ) / L : ℕ) : ℤ) + 2 * L * t * (b j : ℕ) + k * q j)
        (fun j => by
          rw [hw, yr]; show _ = ((a j : ℕ) : ℂ) / L + _
          push_cast; field_simp; linear_combination hp' j)
        (fun j => by
          rw [hw, h_step_hyp_43356]; show _ = ((k' * (b j : ℕ) % L : ℕ) : ℂ) / L + _
          have := hdm j
          generalize (k' * (b j : ℕ) % L : ℕ) = u at this ⊢
          generalize (k' * (b j : ℕ) / L : ℕ) = v at this ⊢
          push_cast; field_simp
          linear_combination (k : ℂ) * hq' j - this + ((b j : ℕ) : ℂ) * h_eq_hyp_6690),
      map_mul, e']
    have e1 : ∑ j, (((((y (.inr j) : ℚ) / L : ℚ)) : ℂ) * ((((y (.inl j) : ℚ) / L : ℚ)) : ℂ) / 2 +
        ((a j : ℕ) : ℂ) / L * q j) =
        ((∑ j, (y (.inr j) * y (.inl j) + 2 * L * (a j : ℕ) * q j) : ℤ) : ℂ) / (2 * L ^ 2) := by
      push_cast
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    rw [e1, hσ, ← mul_assoc, mul_left_comm]
    congr 2
    rw [IsSumLtPred22, ex, ex, ← exp_add, exp_eq_exp_iff_exists_int]
    refine ⟨-∑ j, 2 * t * (a j : ℕ) * (b j : ℕ), ?_⟩
    simp only [h_step_hyp_43356, yr, hw, polynomialRingsDef_1190]
    rw [← mul_add, mul_comm _ (2 * (Real.pi : ℂ) * I), ← mul_add]
    congr 1
    rw [Int.cast_neg, Int.cast_sum, Int.cast_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib,
      ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    generalize (k' * (b j : ℕ) / L : ℕ) = v
    push_cast; field_simp; ring

end MatrixLinearNs2372.N
