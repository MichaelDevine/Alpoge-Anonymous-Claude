import Proofs.PolynomialRings.SchemeSettingLevelPolynomialRingsEq

set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.SchemeSetting
open Arithmetic2.AbelianHeights Matrix Complex MvPolynomial

theorem polynomial_rings_eq_lem_2792 (g M : ℕ) (hM : 0 < M) : IsMatrixCoprimeEqZeroPred g M hM := by
  obtain ⟨hdesc, h_step_hyp_26878⟩ := core_arithmetic_lt_lem_756 matrix_linear_eq_lem_8836
    polynomial_rings_eq_lem_3014 polynomial_rings_eq_lem_1430 matrix_linear_eq_lem_2120
    inj_eq_lem_40 ideal_eq_lem_102
    (fun g M => core_arithmetic_eq_lem_12016 (g := g) (M := M)) matrix_linear_eq_lem_2664
    fourier_eq_lem (fun g M => abs_eq_lem_1494 (g := g) (M := M))
    submodule_eq_lem_86 polynomial_rings_eq_lem_7190 mvpoly_poly_abs_eq_lem_38
  exact matrix_linear_eq_lem_6644 core_arithmetic_eq_lem_22248 g M hM (hdesc g M) (h_step_hyp_26878 g M hM)

theorem polynomial_rings_exists_lem_402 {L : ℕ} (hL : 0 < L) (y : ℤ) : ∃ (a : Fin L) (p : ℤ), y = (a : ℕ) + L * p := by
  have hz : (0 : ℤ) < L := by exact_mod_cast hL
  have h1 := Int.emod_lt_of_pos y hz
  have h2 := Int.emod_nonneg y hz.ne'
  refine ⟨⟨(y % L).toNat, by omega⟩, y / L, ?_⟩
  show y = ((y % L).toNat : ℤ) + _
  rw [Int.toNat_of_nonneg h2, Int.emod_add_mul_ediv]

theorem polynomial_rings_eq_lem_4698 : IsCoreArithmeticExistsPred100 := by
  intro g
  obtain ⟨M₂, p₂, h₂⟩ := polynomial_rings_eq_lem_2856 g
  refine ⟨4 * M₂, by positivity, fun L hL hd σ k hk τ hτ => ?_⟩
  have core_arithmetic_le_lem_3474 : 4 ∣ L := dvd_trans ⟨M₂, rfl⟩ hd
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
  obtain ⟨τ', hτ', s, e⟩ := h₂ L hL (dvd_trans ⟨4, by ring⟩ hd)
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

end MatrixLinearNs2372.SchemeSetting
