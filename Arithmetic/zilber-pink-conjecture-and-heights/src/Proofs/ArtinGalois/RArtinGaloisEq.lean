import Proofs.ArtinGalois.CoreArithmeticNs328ArtinGalois1368

set_option autoImplicit false
open PureShimuraBounds.CoreArithmeticNs328 (CoreArithmeticNs3504 MatrixLinearNs996 sumDef_204 artin_galois_le_lem_2522 artin_galois_le_lem_472 mvpoly_poly_tot_deg_eq_lem_10 mvpoly_poly_tot_deg_eq_lem_16)
variable {R₀ : ℕ} (B₀ : PureShimuraBounds.ContainsSpecialLinear R₀)

section

set_option autoImplicit false
noncomputable section
namespace PureShimura.R
open Matrix MatrixLinearNs2372
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}
theorem artin_galois_eq_lem_6006 {κ : Type} [Fintype κ] [DecidableEq κ] {c C : ℝ} (H : PureShimuraBounds.CoreArithmeticNs328.coreArithmeticDef_2870 κ c C) : PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_1368 κ c C := by
  intro Q A P P' χ ν e w d s h0 t
  have e1 : matrixMatrixDef_80 P * matrixMatrixDef_80 P' = 1 := by rw [← matrix_det_abs_exists_lem, e]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e2 : ∀ X, matrixMatrixDef_80 P * (matrixMatrixDef_80 P' * X) = X := fun X => by rw [← mul_assoc, e1, one_mul]
  have matrix_linear_eq_lem_9940 : ∀ X, (matrixMatrixDef_80 P')ᵀ * ((matrixMatrixDef_80 P)ᵀ * X) = X := fun X => by rw [← mul_assoc, ← transpose_mul, e1, transpose_one, one_mul]
  have u : IsUnit ((matrixMatrixDef_80 P)ᵀ * Q * matrixMatrixDef_80 P).det := by
    have := isUnit_det_of_right_inverse e1
    rw [det_mul, det_mul, det_transpose]; exact (this.mul d.isUnit).mul this
  have s' : (matrixMatrixDef_80 (P' * A * P))ᵀ * ((matrixMatrixDef_80 P)ᵀ * Q * matrixMatrixDef_80 P) = (matrixMatrixDef_80 P)ᵀ * Q * matrixMatrixDef_80 P * matrixMatrixDef_80 (P' * A * P) := by
    simp only [matrix_det_abs_exists_lem, transpose_mul, mul_assoc, e2, matrix_linear_eq_lem_9940]
    rw [← mul_assoc _ Q, s, mul_assoc]
  refine H _ χ ν {P' * A * P} w h0 (fun _ h => ?_) _ rfl (Submodule.subset_span ⟨_, rfl, ?_⟩)
  · rw [h, s', trace_mul_comm, mul_assoc _ _ (matrixMatrixDef_80 (P' * A * P)), nonsing_inv_mul_cancel_left _ _ u]
    simp only [matrix_det_abs_exists_lem, mul_assoc, e2]
    rwa [trace_mul_comm, mul_assoc, mul_assoc, e1, mul_one]
  · rw [mul_assoc _⁻¹, s', nonsing_inv_mul_cancel_left _ _ u]
end PureShimura.R
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270
open Matrix Complex MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1854 IntermediateField
variable {g : ℕ}
open MatrixLinearNs790 in
theorem artin_galois_exists_lem_468 (sqrtNormIntegralDef : ArtinGaloisNs94) (polynomial_rings_le_lem_1128 : IsArtinGaloisMemPred24) (d : IsArtinGaloisMemPred32) (c2 : MatrixLinearNs790.MatrixStruct112) {g M : ℕ} {c₁ : ℝ} {𝒯 : _} (hM : 0 < M) (val_fld_1812 : 4 ∣ M) (B : Base g M c₁ 𝒯)
    (a1 : IsMatrixLinearExistsPred524 g M) : ∀ (τ : ArtinGaloisNs1088 g) k σ, ArtinGaloisNs846 M k τ → ConvexMeasureConeNs2 k σ → ∃ u, SchemesCurvesNs244 σ τ τ u ∧ MatrixLinearNs2372.TensorLiouvilleNs68 M (u M) 1 := by
  intro τ k σ hk hσ
  obtain ⟨τ', u, mk, l, hu, hl⟩ := a1 σ τ hk.1
  have z : IsPrimitiveRoot (ex (1 / (2 * M ^ 2))) (2 * M ^ 2) := by
    exact_mod_cast artin_galois_eq_lem_9808 (n := 2 * M ^ 2) (by positivity)
  rw [hσ _ (linear_recurrence_mem_of_coeff_val_lem hM hk.2.2.1 ((z.pow_eq_one_iff_dvd _).2 ⟨4, by ring⟩)), matrix_linear_eq_lem_6084] at hl
  have dl := (z.zpow_eq_one_iff_dvd (l - 1)).1 (by
    rw [zpow_sub_one₀ (z.ne_zero (by positivity)), ← hl, mul_inv_cancel₀ (z.ne_zero (by positivity))])
  have u1 : MatrixLinearNs2372.TensorLiouvilleNs68 (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [hu, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · exact (dl.mul_right ((1 : Matrix _ _ ℤ) i j)).trans (dvd_of_eq (sub_one_mul _ _))
    all_goals simp [-fromBlocks_one]
  obtain ⟨κ, h_ne_zero_hyp_520, h⟩ := mk.val
  replace h : ∀ c, σ (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c) = κ * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ' c := fun c => by
    have p := (c2 _ _ _ _ ((d g).2 τ' mk.tgt).1).1 M hM 0
    rw [matrix_linear_eq_zero_lem_934] at p
    rw [matrix_linear_eq_lem_14048 d hk.1, matrix_linear_eq_lem_14048 d mk.tgt, ← matrix_linear_eq_lem_10000 d hk.1, h M _ (by positivity) dvd_rfl, matrix_linear_eq_lem_10000 d mk.tgt, ← p, ← p]
    obtain ⟨m, hm⟩ := MatrixLinearNs790.matrix_eq_lem_1104.1 u1
    congr 2
    ext i
    rw [hm, add_mulVec, smul_mulVec, one_mulVec, zmodZmodDef, zmodZmodDef, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨T, hT, MatrixLinearNs2180⟩ := B.polynomial_rings_prop_of_mvpoly_poly_lem_412 τ hk.1
  obtain ⟨c₀, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
  have n0 := Finset.prod_ne_zero_iff.1 MatrixLinearNs2180 c₀ hc
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ' mk.tgt τ hk.1 ⟨κ * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ / σ (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀), div_ne_zero (mul_ne_zero h_ne_zero_hyp_520 n0) n1, funext fun c => by
    have := hσ _ (hk.2.2.2 c₀ c)
    rw [artin_galois_eq_lem_56, map_div₀, h c, div_eq_div_iff n1 n0] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  have h_eq_hyp_5336 := (B.polynomial_rings_prop_of_mvpoly_poly_lem_702 γ hγ).imp (matrix_linear_eq_lem_9064 (val_fld_1812.mul_left 2)) (matrix_linear_eq_lem_9064 (val_fld_1812.mul_left 2))
  have core_arithmetic_le_lem_3474 : M ∣ 2 * M ^ 2 := (dvd_pow_self M two_ne_zero).mul_left 2
  have u4 := (matrix_zmod_iff_lem_8.1 (mk.core_arithmetic_ne_zero_lem_468 M _ (by positivity) core_arithmetic_le_lem_3474)).trans (matrix_zmod_iff_lem_8.1 (matrix_linear_eq_lem_9064 core_arithmetic_le_lem_3474 u1))
  have m1 := (polynomial_rings_le_lem_1128 g).1 σ _ _ _ _ _ _ mk ((polynomial_rings_le_lem_1128 g).2 γ τ' mk.tgt h_eq_hyp_5336)
  obtain e | e := (B.polynomial_rings_prop_of_mvpoly_poly_lem_702 γ hγ).imp (matrix_linear_eq_lem_9064 (Dvd.intro_left 2 rfl)) (matrix_linear_eq_lem_9064 (Dvd.intro_left 2 rfl))
  · exact ⟨_, m1, by simpa only [matrix_zmod_iff_lem_8, map_mul, u4, map_one, mul_one] using e⟩
  · have log_sum_prod_exists_lem := (polynomial_rings_le_lem_1128 g).2 ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩ _ hk.1 (.inr (matrix_zmod_iff_lem_8.2 rfl))
    rw [(sqrtNormIntegralDef g).1 (Subtype.val (⟨-1, _⟩ : IsMultiplicativeSpectrumPoint g)), show combinatoricsGraphDef_32 (-1 : AbelianHeightsNs14 g ℤ) = -1 from (matrix_eq_lem_1848 _).trans (congrArg _ matrix_eq_lem_88),
      ((sqrtNormIntegralDef g).2.2.1 _).2] at log_sum_prod_exists_lem
    exact ⟨_, (polynomial_rings_le_lem_1128 g).1 σ _ _ _ _ _ _ m1 log_sum_prod_exists_lem, by
      simp only [matrix_zmod_iff_lem_8, map_mul, u4, matrix_zmod_iff_lem_8.1 e, map_one, map_neg, mul_one, neg_mul_neg]⟩
end PureShimura.MatrixLinearNs1270
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270.ArtinGaloisNs1112
open Matrix
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 artinGaloisDef_1040 ex combinatoricsGraphDef_32)
theorem artin_galois_ne_zero_lem_622 {g M : ℕ} (hM : 0 < M) (d3 : 3 ∣ M) (H : MatrixLinearNs2372.IsMatrixLinearExistsPred524 g M) : PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_736 g (ex (1 / (2 * M ^ 2))) := by
  have n0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  refine ⟨IsIntegral.of_pow (n := 2 * M ^ 2) (by positivity) ?_, fun σ s τ t => ?_⟩
  · have : ((2 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (1 / (2 * M ^ 2))) = 2 * Real.pi * Complex.I := by
      push_cast; field_simp
    rw [ex, ← Complex.exp_nat_mul, this, Complex.exp_two_pi_mul_I]; exact isIntegral_one
  obtain ⟨τ', v, m, k, e1, e2⟩ := H σ τ t
  rw [s, ex, ex, Complex.exp_eq_exp_iff_exists_int] at e2
  obtain ⟨j, e2⟩ := e2
  have matrix_linear_eq_lem_9940 : (1 : ℂ) = k + j * (2 * M ^ 2) := by
    have := mul_left_cancel₀ Complex.two_pi_I_ne_zero
      (e2.trans (show _ = 2 * Real.pi * Complex.I * (k / (2 * M ^ 2) + j) by ring))
    field_simp at this; linear_combination this
  have matrix_linear_eq_lem_662 : (1 : ℤ) = k + j * (2 * M ^ 2) := by exact_mod_cast matrix_linear_eq_lem_9940
  refine ⟨τ', v, m, fun a b => ?_⟩
  have c := m.core_arithmetic_ne_zero_lem_468 3 (2 * M ^ 2) (by positivity) (Dvd.dvd.mul_left (dvd_pow d3 two_ne_zero) 2) a b
  obtain ⟨r, rfl⟩ := d3
  have d : (3 : ℤ) ∣ k - 1 := ⟨-(j * 6 * r ^ 2), by push_cast at matrix_linear_eq_lem_662; linear_combination -matrix_linear_eq_lem_662⟩
  have : ((3 : ℕ) : ℤ) ∣ (fromBlocks (k • 1) 0 0 1 - 1 : AbelianHeightsNs14 g ℤ) a b := by
    rcases a with a | a <;> rcases b with b | b
    · by_cases h : a = b
      · subst h; simpa only [Matrix.sub_apply, fromBlocks_apply₁₁, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Nat.cast_ofNat] using d
      · simp only [Matrix.sub_apply, fromBlocks_apply₁₁, Matrix.smul_apply, one_apply_ne h, one_apply_ne (Sum.inl_injective.ne h), smul_zero, sub_zero, dvd_zero]
    all_goals simp [one_apply]
  rw [e1] at c
  simpa only [Matrix.sub_apply, sub_add_sub_cancel] using dvd_add c this
end PureShimura.MatrixLinearNs1270.ArtinGaloisNs1112
end
end
include B₀
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270
open Matrix MatrixLinearNs2372 MatrixLinearNs2372.CoreArithmeticNs4000
open scoped Kronecker
variable {g : ℕ}
theorem artin_galois_eq_lem_6800 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (witt_subspace_eq_lem_2272 : MatrixLinearNs2454) {g : ℕ} (z₀ : PureShimuraBounds.CoreArithmeticNs328.MatrixLinearNs1282 g R₀) : CoreArithmeticNs3504 20 R₀ (PureShimuraBounds.CoreArithmeticNs328.IsCardAbsExistsPred12 g) := by
  obtain ⟨c₀, c₁, c₂, C, ⟨c0, red⟩, ⟨c1, witt_subspace_eq_lem_3180⟩, ⟨c2, s1⟩, polynomialRingsDef_692, hA⟩ := z₀.red
  have matrix_linear_eq_lem_12938 := lt_min c1 c2
  replace polynomialRingsDef_692 := PureShimura.R.artin_galois_eq_lem_6006 polynomialRingsDef_692
  have io := z₀.io
  obtain ⟨A, hA, matrixLinearDef_978⟩ : ∃ A : ℕ, C ≤ A ∧ A ≤ R₀ := ⟨_, hA, le_rfl⟩
  obtain ⟨c, hc, IsCoreArithmeticLtPred24⟩ : ∃ c, (∀ x : ℕ, ((2 * (A * (x * (x * Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g)) + 1)) + 1) ^ Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g)) ^
      Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g) ≤ (x + 2) ^ c) ∧ c ≤ PureShimuraBounds.A 20 R₀ :=
    ⟨_, fun x => artin_galois_le_lem_472 (artin_galois_le_lem_472 (sumDef_204 (artin_galois_le_lem_2522 (mvpoly_poly_tot_deg_eq_lem_16 2) (artin_galois_le_lem_2522 (mvpoly_poly_tot_deg_eq_lem_16 A) (sumDef_204 (artin_galois_le_lem_2522 mvpoly_poly_tot_deg_eq_lem_10 (artin_galois_le_lem_2522 mvpoly_poly_tot_deg_eq_lem_10 (mvpoly_poly_tot_deg_eq_lem_16 _))) (mvpoly_poly_tot_deg_eq_lem_16 1)))) (mvpoly_poly_tot_deg_eq_lem_16 1)) _) _, by
      rw [Fintype.card_prod]; exact (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | with_reducible (first | apply PureShimuraBounds.ArtinGaloisNs2270.ad B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B₀ | apply PureShimuraBounds.CoreArithmeticNs328.IsPolynomialRingsExistsPred10) | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 B₀ (by decide))⟩
  refine ⟨c, IsCoreArithmeticLtPred24, fun δ d0 τ₁ h₁ => ?_⟩
  obtain ⟨γ₁, r₁⟩ := red τ₁ h₁
  suffices H : ConvexMeasureNs1758 _ fun τ => CombinatoricsGraphNs10 c₀ τ ∧ MatrixLinearNs1120 δ (MatrixLinearNs2372.arithmeticAction γ₁.1 τ₁) τ by
    obtain ⟨F, a, b⟩ := H
    exact ⟨F, a.trans (hc δ), fun τ₂ h₂ i => (red τ₂ h₂).imp fun γ r => b _ ⟨r, i.arithmeticAction sqrtNormIntegralDef h₁ h₂ _ _⟩⟩
  generalize MatrixLinearNs2372.arithmeticAction γ₁.1 τ₁ = τ₁ at r₁
  generalize hX : A * (δ * (δ * Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g)) + 1) = X
  have : ∀ τ, CombinatoricsGraphNs10 c₀ τ ∧ MatrixLinearNs1120 δ τ₁ τ → ∃ M : Matrix (artinGaloisDef_1040 g × artinGaloisDef_1040 g) (artinGaloisDef_1040 g × artinGaloisDef_1040 g) ℤ, (∀ p q, M p q ∈ Finset.Icc (-X : ℤ) X) ∧
      (∀ T w, matrixMatrixDef_80 M *ᵥ w = polynomial_rings_eq_lem_2610 T → T * artinGaloisDef_132 τ₁ = artinGaloisDef_132 τ * T) ∧ ∃ φ w, IsUnit φ ∧ matrixMatrixDef_80 M *ᵥ w = polynomial_rings_eq_lem_2610 φ := by
    rintro τ ⟨r, 𝔞, ⟨φ₀, a, u⟩, b, e⟩
    choose φ e1 e2 matrix_linear_eq_lem_9940 using fun q : artinGaloisDef_1040 g × artinGaloisDef_1040 g => e (matrixMatrixDef_208 (single q.1 q.2 1)) (matrix_exists_lem_32 _)
    choose Z IsConvexMeasureExistsPred82 using fun q => (e2 q).ex
    obtain ⟨P, hP⟩ : ∃ P : Matrix (artinGaloisDef_1040 g × artinGaloisDef_1040 g) (artinGaloisDef_1040 g × artinGaloisDef_1040 g) ℝ, P = Matrix.of fun p q => polynomial_rings_eq_lem_2610 (matrix_linear_prop_lem_860 ℝ (φ q)) p := ⟨_, rfl⟩
    have m1 : matrixMatrixDef_80 (Matrix.of fun p q : artinGaloisDef_1040 g × artinGaloisDef_1040 g => Z q p.1 p.2) = (δ : ℝ) • P := by
      ext p q
      simpa [matrixMatrixDef_80, matrixMatrixDef_208, hP, polynomial_rings_eq_lem_2610] using congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun (IsConvexMeasureExistsPred82 q) p.1) p.2)
    have p1 := ((l1 g).1 _ r₁.1).2.2.1
    have w := ((witt_subspace_eq_lem_2272 _ (artinGaloisDef_1040 g) _ _ _ matrix_linear_eq_lem_12938 ((witt_subspace_eq_lem_2272 _ (artinGaloisDef_1040 g) _ _ _ c1 (witt_subspace_eq_lem_3180 τ r).1).1 _ matrix_linear_eq_lem_12938 (min_le_left _ _))).2 _ _
      ((witt_subspace_eq_lem_2272 _ (artinGaloisDef_1040 g) _ _ _ c2 (s1 _ _ (witt_subspace_eq_lem_3180 τ₁ r₁).1).2).1 _ matrix_linear_eq_lem_12938 (min_le_right _ _))).1
    have mvpoly_poly_eq_lem_222 := ((l1 g).1 _ r.1).2.2.1.kronecker p1.inv
    have k : ∀ ψ ∈ 𝔞, polynomial_rings_eq_lem_2610 (matrix_linear_prop_lem_860 ℝ ψ) ᵥ* (matrixMatrixDef_250 τ ⊗ₖ (matrixMatrixDef_250 τ₁)⁻¹ * P) = polynomial_rings_eq_lem_2610 (matrix_linear_prop_lem_860 ℝ ψ) ᵥ* (matrixMatrixDef_250 τ ⊗ₖ (matrixMatrixDef_250 τ₁)⁻¹) := fun ψ m => funext fun q => by
      have := matrix_linear_eq_of_matrix_lem_1428 p1 (matrix_linear_eq_lem_5886 l1 r₁.1 r.1 (b ψ m))
      rw [hP]
      refine (this (matrix_linear_prop_lem_860 ℝ (φ q))).trans ?_
      rw [← matrix_mem_lem_208, ← map_mul, matrix_eq_lem_108, matrix_linear_eq_lem_9940 q ψ m, ← matrix_eq_lem_108, map_mul, matrix_mem_lem_208, ← this,
        show polynomial_rings_eq_lem_2610 (matrix_linear_prop_lem_860 ℝ (matrixMatrixDef_208 (single q.1 q.2 1))) = Pi.single q 1 by
          ext p
          by_cases o : q = p
          · subst o; simp [polynomial_rings_eq_lem_2610, matrixMatrixDef_208]
          · have n : ¬(q.1 = p.1 ∧ q.2 = p.2) := fun k => o (Prod.ext k.1 k.2)
            simp [polynomial_rings_eq_lem_2610, matrixMatrixDef_208, single_apply, n, Pi.single_eq_of_ne' o], mulVec_single_one]
      rfl
    generalize matrixMatrixDef_250 τ ⊗ₖ (matrixMatrixDef_250 τ₁)⁻¹ = G at w mvpoly_poly_eq_lem_222 k
    have s : Gᵀ = G := mvpoly_poly_eq_lem_222.1
    have linear_recurrence_eq_lem_486 : Pᵀ * (G * P) = Pᵀ * G := Matrix.ext fun p q => by
      have := congrFun (k _ (e1 p)) q
      rw [hP] at this ⊢; exact this
    have linear_recurrence_eq_lem_500 : Pᵀ * G = G * P := by
      have := congrArg transpose linear_recurrence_eq_lem_486
      rwa [transpose_mul, transpose_mul, transpose_transpose, s, mul_assoc, linear_recurrence_eq_lem_486, transpose_mul, s, transpose_transpose] at this
    obtain ⟨j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := PureShimura.R.card_le_of_matrix_lem_4 (mvpoly_poly_eq_lem_222.isUnit.mul_left_cancel (by rw [← mul_assoc, ← linear_recurrence_eq_lem_500, mul_assoc, linear_recurrence_eq_lem_486]) : P * P = P)
    have linear_recurrence_eq_lem_320 : P * P = P := mvpoly_poly_eq_lem_222.isUnit.mul_left_cancel (by rw [← mul_assoc, ← linear_recurrence_eq_lem_500, mul_assoc, linear_recurrence_eq_lem_486])
    have d1 : (δ : ℝ) ≠ 0 := by positivity
    refine ⟨Matrix.of fun p q => Z q p.1 p.2, fun p q => Finset.mem_Icc.2 (abs_le.1 ?_), fun T v h => ?_, _,
      (δ : ℝ)⁻¹ • polynomial_rings_eq_lem_2610 (matrix_linear_prop_lem_860 ℝ φ₀), u.map (matrix_linear_prop_lem_860 ℝ), ?_⟩
    · have := polynomialRingsDef_692 G _ 1 1 _ (δ * (δ * Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g)) + 1) (one_mul 1) (by simpa [matrixMatrixDef_80] using w) mvpoly_poly_eq_lem_222.det_pos.ne'
        (by rw [m1, transpose_smul, smul_mul_assoc, linear_recurrence_eq_lem_500, mul_smul_comm]) (by positivity) (by
          rw [m1, smul_mul_assoc, mul_smul_comm, linear_recurrence_eq_lem_320, trace_smul, trace_smul, core_arithmetic_eq_lem_9840, smul_eq_mul, smul_eq_mul]
          refine le_trans ?_ (le_add_of_nonneg_right zero_le_one); gcongr) p q
      rw [one_mul, mul_one] at this
      rw [← hX]
      exact_mod_cast this.trans (mul_le_mul_of_nonneg_right hA (by positivity))
    · have : T = ∑ q, (δ * v q) • matrix_linear_prop_lem_860 ℝ (φ q) := Matrix.ext fun a b => (congrFun h (a, b)).symm.trans (by
        simp only [m1, hP, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, of_apply, polynomial_rings_eq_lem_2610, smul_eq_mul, mul_right_comm])
      simp only [this, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, b _ (e1 _)]
    · rw [m1, smul_mulVec, mulVec_smul, smul_inv_smul₀ d1]
      have := k φ₀ a
      rw [← linear_recurrence_eq_lem_500, ← vecMul_vecMul, vecMul_transpose] at this
      exact vecMul_injective_of_isUnit mvpoly_poly_eq_lem_222.isUnit this
  choose! f f1 f2 linear_recurrence_eq_lem_228 using this
  refine matrix_linear_prop_lem_1556 (matrix_linear_eq_of_card_lem_12 fun _ => matrix_linear_eq_of_card_lem_12 fun _ => ⟨Finset.Icc (-X : ℤ) X, by rw [Int.card_Icc]; omega, fun _ => id⟩) f f1
    fun τ τ' a b e => (l1 g).2.1 a.1.1 b.1.1 ?_
  obtain ⟨φ, w, u, k⟩ := linear_recurrence_eq_lem_228 τ a
  exact u.mul_right_cancel ((f2 τ a φ w k).symm.trans (f2 τ' b φ w (e ▸ k)))
end PureShimura.MatrixLinearNs1270
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270
open Matrix Complex MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1854 IntermediateField
variable {g : ℕ}
open MatrixLinearNs2372.MatrixLinearNs1854.T in
theorem artin_galois_prop_of_card_lem_40 (h2 : ArtinGaloisNs94) (d1 : IsArtinGaloisMemPred32) (f1 : MatrixLinearNs790.PolynomialRingsNs1186) {M : ℕ} {c : ℝ} {𝒯 : _} (b : Base g M c 𝒯) (hM : 0 < M) (m₀ : M ≤ R₀)
    (io : Fintype.card (artinGaloisDef_1040 g) ≤ R₀) : CoreArithmeticNs3504 9 R₀ (PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_1430 g M) := by
  classical
  have SchemesCurvesNs582 : 0 < 8 * M ^ 2 := by positivity
  let F := (Finset.univ : Finset (MatrixLinearNs1568 g M → MatrixLinearNs1568 g M)) ×ˢ
    Fintype.piFinset fun _ : MatrixLinearNs1568 g M => Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ)
  refine ⟨F.card, by
    simp only [F, Finset.card_product, Finset.card_univ, Fintype.card_piFinset, Finset.prod_const, Fintype.card_fun,
      Fintype.card_fin, (artin_galois_eq_lem_1596 hM).card_nthRootsFinset]
    exact (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | with_reducible (first | apply PureShimuraBounds.ArtinGaloisNs2270.ad B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B₀ | apply PureShimuraBounds.CoreArithmeticNs328.IsPolynomialRingsExistsPred10) | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 B₀ (by decide)), fun τ k S hk hζ H => ?_⟩
  obtain ⟨_, _, -, m, -⟩ := H (RingEquiv.refl ℂ) fun _ _ => rfl
  obtain ⟨k₁, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := f1 k (MatrixLinearNs1568 g M × MatrixLinearNs1568 g M) (fun p => artin_galois_eq_lem_56 M p.1 τ p.2) ((F ×ˢ S).image
    fun w p => w.1.2 p.2 * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M w.2 (w.1.1 p.2) / (w.1.2 p.1 * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M w.2 (w.1.1 p.1))) fun σ hσ => by
      obtain ⟨τ', u, γ, m, hS⟩ := H σ hσ
      obtain ⟨κ, h_ne_zero_hyp_520, v⟩ := m.val
      obtain ⟨π, ζ, matrix_linear_mem_lem_1776, -, matrix_linear_ne_zero_lem_38⟩ := b.mono γ
      obtain ⟨s, s1, s2⟩ := matrix_linear_ne_zero_lem_38 τ' m.tgt
      have s0 : s ≠ 0 := fun h => (((h2 g).2.1 γ).2 τ' m.tgt).1 (pow_eq_zero_iff SchemesCurvesNs582.ne' |>.1 (by
        rw [← s1, h, zero_pow (by positivity)]))
      choose f ξ x1 core_arithmetic_le_lem_5742 using fun c : MatrixLinearNs1568 g M => shift d1 hM m.tgt (u (2 * M ^ 2) *ᵥ fun i => (c i : ℕ))
      have k : ∀ c, σ (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c) = κ / s * (ξ c / ζ (f c) * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (MatrixLinearNs2372.arithmeticAction γ.1 τ') (π (f c))) := fun c => by
        have := v M _ (by positivity) dvd_rfl fun i => (c i : ℕ)
        have z0 : ζ (f c) ≠ 0 := fun h => by simpa [h, hM.ne'] using matrix_linear_mem_lem_1776 (f c)
        rw [core_arithmetic_le_lem_5742] at this
        rw [s2, show σ (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c) = _ from this]
        field_simp
      refine Finset.mem_image.2 ⟨((fun c => π (f c), fun c => ξ c / ζ (f c)), MatrixLinearNs2372.arithmeticAction γ.1 τ'),
        Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 fun c =>
          (Polynomial.mem_nthRootsFinset SchemesCurvesNs582 _).2 (by rw [div_pow, x1, matrix_linear_mem_lem_1776, div_one])⟩, hS⟩,
        funext fun p => ?_⟩
      rw [artin_galois_eq_lem_56, map_div₀, k, k, mul_div_mul_left _ _ (div_ne_zero h_ne_zero_hyp_520 s0)]
  exact ⟨k₁, a2, ⟨m.src, a1, a2 hζ, fun c₀ c => polynomial_rings_le_lem_1128 (c₀, c)⟩, a3.trans (Nat.mul_le_mul_left _
    (Finset.card_image_le.trans (Finset.card_product _ _).le))⟩
end PureShimura.MatrixLinearNs1270
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270
open Matrix Complex MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1854 IntermediateField
variable {g : ℕ}
theorem artin_galois_eq_lem_3834 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (cont_sum_eq_lem_2 : IsArtinGaloisMemPred32) (c2 : MatrixLinearNs790.MatrixStruct112) (f1 : MatrixLinearNs790.PolynomialRingsNs1186) {g : ℕ} (z₀ : PureShimuraBounds.CoreArithmeticNs328.MatrixLinearNs1282 g R₀) : CoreArithmeticNs3504 10 R₀ (PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_592 g) := by
  obtain ⟨M, m₀, hM, d, ⟨_, 𝒯, b⟩, a1, -⟩ := z₀.core_arithmetic_eq_of_matrix_lem_476
  have d3 : 3 ∣ M := dvd_trans ⟨4, rfl⟩ d
  have coreArithmeticDef_2204 := artin_galois_exists_lem_468 sqrtNormIntegralDef (CoreArithmeticNs4000.core_arithmetic_eq_lem_4188 l1 sqrtNormIntegralDef) cont_sum_eq_lem_2 c2 hM (dvd_trans ⟨3, rfl⟩ d) b a1
  obtain ⟨C, IsCoreArithmeticLtPred24, matrix_linear_lt_lem_352⟩ := artin_galois_prop_of_card_lem_40 B₀ sqrtNormIntegralDef cont_sum_eq_lem_2 f1 b hM m₀ z₀.io
  have core_arithmetic_eq_of_matrix_lem_184 : IsIntegral ℚ _ := ((artin_galois_eq_lem_1596 hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional core_arithmetic_eq_of_matrix_lem_184
  refine ⟨Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C, PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 B₀ ((PureShimuraBounds.CoreArithmeticNs328.matrix_linear_exists_lem (artin_galois_eq_lem_1596 hM) (by positivity)).trans (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | with_reducible (first | apply PureShimuraBounds.ArtinGaloisNs2270.ad B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B₀ | apply PureShimuraBounds.CoreArithmeticNs328.IsPolynomialRingsExistsPred10) | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 B₀ (by decide))) IsCoreArithmeticLtPred24,
    fun k τ S f h => ?_⟩
  obtain ⟨k₁, a, b, c⟩ := matrix_linear_lt_lem_352 τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) S inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => h σ fun a m => s a (le_sup_right (b := k) m)
  refine ⟨k₁, le_sup_right.trans a, b.2.1, c.trans ?_, fun σ s => ?_⟩
  · exact (Nat.mul_le_mul_right _ (finrank_sup_le _ k)).trans (le_of_eq (by ring))
  · obtain ⟨v, x, y⟩ := coreArithmeticDef_2204 τ k₁ σ b s
    exact ⟨v, x, matrix_zmod_iff_lem_8.2 ((matrix_zmod_iff_lem_8.1 (x.core_arithmetic_ne_zero_lem_468 3 M hM d3)).trans (matrix_zmod_iff_lem_8.1 (matrix_linear_eq_lem_9064 d3 y)))⟩
end PureShimura.MatrixLinearNs1270
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270
open Matrix Complex MatrixLinearNs2372 MatrixLinearNs2372.CoreArithmeticNs4000 IntermediateField
open MatrixLinearNs2372.MatrixLinearNs1854 (AlgClosureLoc10 ArtinGaloisNs846 PolynomialRingsNs736 matrix_linear_eq_lem_3854 artin_galois_eq_lem_1596)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem card_eq_lem_412 {g M : ℕ} (hM : 0 < M) (m₀ : M ≤ R₀) (matrix_linear_lt_lem_352 : CoreArithmeticNs3504 9 R₀ (PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_1430 g M)) : CoreArithmeticNs3504 10 R₀ fun C => ∀ (k : AlgClosureLoc10) (τ : ArtinGaloisNs1088 g),
    FiniteDimensional ℚ k → (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → IsArtinGaloisExistsPred186 σ τ) →
      ∃ k₁, ArtinGaloisNs846 M k₁ τ ∧ Module.finrank ℚ k₁ ≤ C * Module.finrank ℚ k := by
  obtain ⟨C, IsCoreArithmeticLtPred24, matrix_linear_lt_lem_352⟩ := matrix_linear_lt_lem_352
  have core_arithmetic_eq_of_matrix_lem_184 : IsIntegral ℚ _ := ((artin_galois_eq_lem_1596 hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional core_arithmetic_eq_of_matrix_lem_184
  refine ⟨Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C, PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 B₀ ((PureShimuraBounds.CoreArithmeticNs328.matrix_linear_exists_lem (artin_galois_eq_lem_1596 hM) (by positivity)).trans (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | with_reducible (first | apply PureShimuraBounds.ArtinGaloisNs2270.ad B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B₀ | apply PureShimuraBounds.CoreArithmeticNs328.IsPolynomialRingsExistsPred10) | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 B₀ (by decide))) IsCoreArithmeticLtPred24,
    fun k τ f h => ?_⟩
  obtain ⟨k₁, -, a, b⟩ := matrix_linear_lt_lem_352 τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) {τ} inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => by
      obtain ⟨τ', u, γ, x, y⟩ := h σ fun a m => s a (le_sup_right (b := k) m)
      exact ⟨τ', u, γ, x, Finset.mem_singleton.2 y⟩
  refine ⟨k₁, a, b.trans ?_⟩
  rw [Finset.card_singleton, mul_one, mul_right_comm]
  exact Nat.mul_le_mul_right _ (finrank_sup_le _ _)
end PureShimura.MatrixLinearNs1270
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270
open Matrix Complex MatrixLinearNs2372 MatrixLinearNs2372.CoreArithmeticNs4000 IntermediateField
open MatrixLinearNs2372.MatrixLinearNs1854 (AlgClosureLoc10 ArtinGaloisNs846 PolynomialRingsNs736 matrix_linear_eq_lem_3854 artin_galois_eq_lem_1596)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem matrix_linear_exists_of_abs_lem_4 (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (val_fld_3436 : MatrixLinearNs2856) (val_fld_3346 : PolynomialRingsNs1912) (val_fld_5530 : ArtinGaloisNs2432) (cont_sum_eq_lem_2 : MatrixLinearNs1854.IsArtinGaloisMemPred32) (f1 : MatrixLinearNs790.PolynomialRingsNs1186) {g : ℕ} (z₀ : PureShimuraBounds.CoreArithmeticNs328.MatrixLinearNs1282 g R₀) :
    CoreArithmeticNs3504 25 R₀ (PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_100 g) := by
  obtain ⟨M, m₀, hM, -, ⟨_, 𝒯, matrix_det_ne_zero_of_lin_indep_lem_4⟩, -, a, a₀, b, b₀, IsCoreArithmeticLtPred24⟩ := z₀.core_arithmetic_eq_of_matrix_lem_476
  obtain ⟨C, c₀, dg⟩ := card_eq_lem_412 B₀ hM m₀ (artin_galois_prop_of_card_lem_40 B₀ sqrtNormIntegralDef cont_sum_eq_lem_2 f1 matrix_det_ne_zero_of_lin_indep_lem_4 hM m₀ z₀.io)
  obtain ⟨e, e₀, polyIdealPrimeDef⟩ := z₀.polyIdealPrimeDef
  obtain ⟨c, hc, c₁⟩ : ∃ c, (∀ x : ℕ, ((a * (C * x) ^ b + 2) ^ e + 2) ^ e ≤ (x + 2) ^ c) ∧ c ≤ PureShimuraBounds.A 25 R₀ :=
    ⟨_, fun x => artin_galois_le_lem_472 (sumDef_204 (artin_galois_le_lem_472 (sumDef_204 (artin_galois_le_lem_2522 (mvpoly_poly_tot_deg_eq_lem_16 a) (artin_galois_le_lem_472 (artin_galois_le_lem_2522 (mvpoly_poly_tot_deg_eq_lem_16 C) mvpoly_poly_tot_deg_eq_lem_10) b)) (mvpoly_poly_tot_deg_eq_lem_16 2)) e) (mvpoly_poly_tot_deg_eq_lem_16 2)) e, (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | with_reducible (first | apply PureShimuraBounds.ArtinGaloisNs2270.ad B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B₀ | apply PureShimuraBounds.CoreArithmeticNs328.IsPolynomialRingsExistsPred10) | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 B₀ (by decide))⟩
  refine ⟨c, c₁, fun k τ 𝔩 f s t m => ?_⟩
  obtain ⟨k₁, i, d⟩ := dg k τ f s
  obtain ⟨𝔥, N, h1, h2, h3, h4⟩ := IsCoreArithmeticLtPred24 _ τ i.1 (finrank_eq_lem_66 i)
  obtain ⟨m1, log_sum_prod_exists_lem⟩ := (core_arithmetic_le_lem_2090 g).2.2.2.2 τ i.1
  have n1 := ((val_fld_5530 g τ).2.1 _ h1).1
  have polynomial_rings_not_lem_24 := ((val_fld_5530 g τ).2.1 _ m1).1
  have mono : ∀ {x y : Lie g}, x ≤ y → submoduleAbsDef x τ ⊆ submoduleAbsDef y τ := fun l _ p =>
    ⟨p.1, Submodule.span_mono (Set.image_mono l) p.2⟩
  have w : submoduleAbsDef (MatrixLinearNs2372.submoduleDef_14 τ) τ = submoduleAbsDef 𝔥 τ := ((((val_fld_3436 g _ τ polynomial_rings_not_lem_24).2.2.2.1 _ n1).2 (mono (log_sum_prod_exists_lem _ h1.2.2))).2 h2.le)
  obtain ⟨h_step_hyp_23472, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, core_arithmetic_le_lem_2942⟩ := (val_fld_3346 g 𝔥 τ).1 n1
  obtain ⟨-, p1, p2⟩ := (val_fld_3346 g h_step_hyp_23472 τ).2 polynomial_rings_le_lem_1078
  obtain ⟨-, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := (val_fld_3346 g 𝔩 τ).2 t
  obtain ⟨N₁, r1, r2⟩ := polyIdealPrimeDef 𝔥 h_step_hyp_23472 τ N n1 polynomial_rings_le_lem_1078.1 matrix_linear_le_lem_2040 core_arithmetic_le_lem_2942 p1 h3
  obtain ⟨N₂, matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ := polyIdealPrimeDef h_step_hyp_23472 𝔩 τ N₁ polynomial_rings_le_lem_1078.1 t.1 (core_arithmetic_exists_lem_182 _ τ polynomial_rings_le_lem_1078.1 (by rw [core_arithmetic_le_lem_1400, ← w]; exact mono m))
    ((p2 _ τ polynomial_rings_not_lem_24 (by rw [core_arithmetic_le_lem_1400, w])).trans (log_sum_prod_exists_lem _ (((core_arithmetic_le_lem_2090 g).2.2.1 𝔩 _).2 t.1.2.2))) witt_subspace_eq_lem_336 r2
  refine ⟨N₂, matrix_linear_le_lem_238.trans (le_trans ?_ (hc _)), matrix_linear_le_lem_1950⟩
  gcongr
  refine r1.trans ?_
  gcongr
  refine h4.trans ?_
  gcongr
end PureShimura.MatrixLinearNs1270
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270
open Matrix Complex MatrixLinearNs2372 MatrixLinearNs2372.CoreArithmeticNs4000
open MatrixLinearNs2372.MatrixLinearNs1854 (AlgClosureLoc10 PolynomialRingsNs736 IsArtinGaloisMemPred32 matrix_linear_eq_zero_lem_812 matrix_linear_eq_lem_3854)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} (k : AlgClosureLoc10) (τ : ArtinGaloisNs1088 g) {N N' : ℕ}
variable {k τ}
theorem artin_galois_prop_lem_1492 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (val_fld_3436 : MatrixLinearNs2856) (val_fld_3346 : PolynomialRingsNs1912) (val_fld_5530 : ArtinGaloisNs2432) (complex_analytic_eq_lem_634 : PolynomialRingsNs2336) (a1 : IsArtinGaloisExistsPred268) (cont_sum_eq_lem_2 : IsArtinGaloisMemPred32)
    (c2 : MatrixLinearNs790.MatrixStruct112) (f1 : MatrixLinearNs790.PolynomialRingsNs1186) {g : ℕ} (z₀ : PureShimuraBounds.CoreArithmeticNs328.MatrixLinearNs1282 g R₀) (z₁ : PureShimuraBounds.CoreArithmeticNs328.MatrixLinearNs1282 (CoreArithmeticNs4008 g) R₀) : CoreArithmeticNs3504 30 R₀ (PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_764 g) := by
  obtain ⟨c, c₀, d1⟩ := matrix_linear_exists_of_abs_lem_4 B₀ sqrtNormIntegralDef core_arithmetic_le_lem_2090 val_fld_3436 val_fld_3346 val_fld_5530 cont_sum_eq_lem_2 f1 z₀
  obtain ⟨e, e₀, d2⟩ := matrix_linear_exists_of_abs_lem_4 B₀ sqrtNormIntegralDef core_arithmetic_le_lem_2090 val_fld_3436 val_fld_3346 val_fld_5530 cont_sum_eq_lem_2 f1 z₁
  obtain ⟨C, C₀, d3⟩ := artin_galois_eq_lem_3834 B₀ l1 sqrtNormIntegralDef cont_sum_eq_lem_2 c2 f1 z₀
  obtain ⟨c', hc, c₁⟩ : ∃ c, (∀ x : ℕ, (C * x + 2) ^ e ≤ (x + 2) ^ c) ∧ c ≤ PureShimuraBounds.A 29 R₀ :=
    ⟨_, fun x => artin_galois_le_lem_472 (sumDef_204 (artin_galois_le_lem_2522 (mvpoly_poly_tot_deg_eq_lem_16 C) mvpoly_poly_tot_deg_eq_lem_10) (mvpoly_poly_tot_deg_eq_lem_16 2)) e, (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | with_reducible (first | apply PureShimuraBounds.ArtinGaloisNs2270.ad B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B₀ | apply PureShimuraBounds.CoreArithmeticNs328.IsPolynomialRingsExistsPred10) | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 B₀ (by decide))⟩
  refine ⟨c' + c, (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | with_reducible (first | apply PureShimuraBounds.ArtinGaloisNs2270.ad B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B₀ | apply PureShimuraBounds.CoreArithmeticNs328.IsPolynomialRingsExistsPred10) | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 B₀ (by decide)), fun k τ 𝔩 ⟨f, o⟩ t m => ?_⟩
  have sf : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → IsArtinGaloisExistsPred186 σ τ := fun σ s => by
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := o σ s
    exact ⟨τ, v, 1, core_arithmetic_eq_lem_15176, by rw [(sqrtNormIntegralDef g).1, show combinatoricsGraphDef_32 (1 : IsMultiplicativeSpectrumPoint g).1 = 1 from matrix_eq_lem_88, ((sqrtNormIntegralDef g).2.2.1 τ).1]⟩
  obtain ⟨n, n1, n0, polynomial_rings_not_lem_24⟩ := d1 k τ 𝔩 f sf t m
  obtain ⟨k', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, o'⟩ := d3 k τ {τ} f fun σ s => by simpa only [Finset.mem_singleton, IsArtinGaloisExistsPred186] using sf σ s
  rw [Finset.card_singleton, mul_one] at linear_recurrence_eq_lem_320
  obtain ⟨b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ : ∃ b, 0 < b ∧ b ≤ (Module.finrank ℚ k + 2) ^ c' ∧
      ∀ N, 0 < N → ∀ A, combinatoricsGraphDef_32 A ∈ 𝔩 → b • A ∈ CoreArithmeticNs1678 k τ N := by
    by_contra! hn
    choose! F artinGaloisDef_144 A hA hF using hn
    have p : 0 < ∏ b ∈ Finset.Icc 1 ((Module.finrank ℚ k + 2) ^ c'), F b :=
      Finset.prod_pos fun b h => artinGaloisDef_144 b (Finset.mem_Icc.1 h).1 (Finset.mem_Icc.1 h).2
    obtain ⟨b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrix_linear_eq_lem_192 l1 sqrtNormIntegralDef core_arithmetic_le_lem_2090 core_arithmetic_le_lem_6338 complex_analytic_eq_lem_634 a1 linear_recurrence_eq_lem_486 (fun τ 𝔩 => d2 k' τ 𝔩 linear_recurrence_eq_lem_500) o' t m p
    replace mvpoly_poly_eq_lem_1986 := mvpoly_poly_eq_lem_1986.trans ((Nat.pow_le_pow_left (Nat.add_le_add_right linear_recurrence_eq_lem_320 2) e).trans (hc _))
    exact hF b matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986 (combinatorics_graph_le_lem_600 p (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.2 ⟨matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986⟩)) (polynomial_rings_eq_lem_4406 _ (hA b matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986)))
  refine ⟨b * n, by rw [pow_add]; exact Nat.mul_le_mul mvpoly_poly_eq_lem_1986 n1, ⟨by positivity, fun A => ?_⟩, fun A a N h0 =>
    combinatorics_graph_exists_lem_244 l1 sqrtNormIntegralDef t.1.1 ?_⟩
  · obtain ⟨B, p, q⟩ := polynomial_rings_not_lem_24 (b • A)
    refine ⟨B, p, fun Y y => ?_⟩
    rw [← q Y y, show combinatoricsGraphDef_32 (b • A) = _ from matrix_eq_lem_1084 b A, smul_smul, Nat.cast_mul, mul_comm (b : ℚ)]; rfl
  · rw [mul_comm, mul_smul]; exact nsmul_mem (polynomial_rings_eq_lem_4406 N h0 A a) _
end PureShimura.MatrixLinearNs1270
end
end
section

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270.ArtinGaloisNs1112
open Matrix BinaryPolynomial Filter Topology IntermediateField
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 artinGaloisDef_1040 artinGaloisDef_132 combinatoricsGraphDef_32)
theorem artin_galois_prop_lem_1244 (a3 : MatrixLinearNs2372.IsArtinGaloisExistsPred34) (matrix_linear_lt_lem_352 : MatrixLinearNs806.PolynomialRingsNs736) (polynomial_rings_eq_lem_3886 : IsZetaLseriesExistsPred) (mkPlacedTensor : MatrixLinearNs806.IsMatrixLinearEqPred1416) (separable_eq_lem_16 : IsMatrixLinearEqPred1190) (S : WittSubspaceNs1120) (D : PolynomialRingsNs280) {g : ℕ} (z₀ : PureShimuraBounds.CoreArithmeticNs328.MatrixLinearNs1282 g R₀) :
    CoreArithmeticNs3504 9 R₀ (PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_742 S D g) := by
  obtain ⟨M, m₀, hM, d₀, -, a1, -⟩ := z₀.core_arithmetic_eq_of_matrix_lem_476
  obtain ⟨ζ, ⟨core_arithmetic_eq_of_matrix_lem_184, mk⟩, z₁⟩ : ∃ ζ, PureShimuraBounds.CoreArithmeticNs328.artinGaloisDef_736 g ζ ∧ Module.finrank ℚ ℚ⟮ζ⟯ ≤ 2 * M ^ 2 := ⟨_, artin_galois_ne_zero_lem_622 hM (dvd_trans ⟨4, rfl⟩ d₀) a1,
    PureShimuraBounds.CoreArithmeticNs328.matrix_linear_exists_lem (by exact_mod_cast MatrixLinearNs2372.MatrixLinearNs1854.artin_galois_eq_lem_9808 (n := 2 * M ^ 2) (by positivity)) (by positivity)⟩
  obtain ⟨_, separable_eq_lem_16⟩ := separable_eq_lem_16 D g
  have := adjoin.finiteDimensional core_arithmetic_eq_of_matrix_lem_184
  refine ⟨Module.finrank ℚ ℚ⟮ζ⟯, z₁.trans (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | with_reducible (first | apply PureShimuraBounds.ArtinGaloisNs2270.ad B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower B₀ | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B₀ | apply PureShimuraBounds.CoreArithmeticNs328.IsPolynomialRingsExistsPred10) | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 B₀ (by decide)), fun y U ρ τ i un k hk => ?_⟩
  have := hk.2.1
  refine ⟨ℚ⟮ζ⟯ ⊔ k, le_sup_right, inferInstance, finrank_sup_le _ k, fun σ s => ?_⟩
  obtain ⟨u, mu⟩ := (matrix_linear_lt_lem_352 D _ k y hk).2.1 σ fun a m => s a (le_sup_right (b := k) m)
  obtain ⟨τ', v, mv, matrix_linear_eq_lem_12938⟩ := mk σ (s _ (le_sup_left (b := k) (mem_adjoin_simple_self _ _))) τ un.re.2.1
  obtain ⟨U', ρ', re, matrix_deriv_coeff_eq_lem, d, p, H⟩ := polynomial_rings_eq_lem_3886 S D g U ρ σ y y u τ τ' v un.re mu mv matrix_linear_eq_lem_12938
  obtain ⟨u', mu', val_eq_of_prime_lem_22⟩ := (S.C D).inv _ _ _ _ mu
  obtain ⟨⟨v', h_step_hyp_63414, core_arithmetic_iff_lem_206⟩, en⟩ := a3 g σ τ τ' v mv
  choose V PolynomialRingsNs1990 MatrixLinearNs1474 _ using fun (l : ℕ) (_ : Fact l.Prime) => matrix_mem_lem_196 l mv.core_arithmetic_ne_zero_lem_468 h_step_hyp_63414.core_arithmetic_ne_zero_lem_468 core_arithmetic_iff_lem_206
  choose w abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_128 using fun (l : ℕ) (_ : Fact l.Prime) =>
    matrix_mem_lem_196 l ((S.C D).wf _ _ _ _ mu).2.2.2.1 ((S.C D).wf _ _ _ _ mu').2.2.2.1 val_eq_of_prime_lem_22
  have c1 := mkPlacedTensor _ _ _ _ _ _ mu un.re.1
  have c2 := mkPlacedTensor _ _ _ _ _ _ mu' un.re.1
  have f := Nat.fact_prime_two
  have le : U ≤ U' := fun x m => submodule_mem_lem_396 (K := ℚ_[2]) (by
    have := matrix_linear_le_lem_378 (complexAnalyticDef_38 2 f) matrix_deriv_coeff_eq_lem _ (matrix_linear_le_lem_378 (complexAnalyticDef_128 2 f) c2 _ (Submodule.subset_span ⟨x, m, rfl⟩))
    rwa [mulVec_mulVec, Units.mul_inv, one_mulVec] at this)
  obtain ⟨γ, hγ⟩ := linear_recurrence_le_lem (V 2 f)
  have k : ∀ b ∈ MatrixLinearNs1248 U ρ i, (∀ l h, (V l h).1 * matrix_linear_prop_lem_860 _ b = matrix_linear_prop_lem_860 _ (γ.1 * b * γ⁻¹.1) * (V l h).1) ∧
      matrix_linear_prop_lem_860 ℝ (γ.1 * b * γ⁻¹.1) * artinGaloisDef_132 τ' = artinGaloisDef_132 τ' * matrix_linear_prop_lem_860 ℝ (γ.1 * b * γ⁻¹.1) := fun b m => by
    obtain ⟨b', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := en b ((separable_eq_lem_16 y U ρ τ i un).artinGaloisDef_92 b m).1.symm
    rw [hγ b b' (abs_exists_lem_148 (MatrixLinearNs1474 2 f) linear_recurrence_eq_lem_486)]
    exact ⟨fun l h => abs_exists_lem_148 (MatrixLinearNs1474 l h) linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500.symm⟩
  refine ⟨⟨τ', ρ', γ, fun l h => V l h, fun l h => w l h, ⟨un.re.1, re.2.1, re.2.2.1.mono le,
    fun x m => ⟨(re.2.2.2.1 x (le m)).1, fun x' m' => (re.2.2.2.1 x (le m)).2 x' (le m')⟩,
    re.2.2.2.2.imp fun r h => ⟨h.1, fun x m => h.2 x (Submodule.span_mono (Set.image_mono le) m)⟩⟩,
    fun b m => ⟨(k b m).2, (hγ _ _ ?_).symm⟩, fun l h => ⟨PolynomialRingsNs1990 l h, abelianHeightsDef_260 l h⟩, fun l h b m => (k b m).1 l h,
    fun l h x m => ⟨⟨matrix_linear_le_lem_378 (complexAnalyticDef_38 l h) c1 x m, matrix_linear_le_lem_378 (complexAnalyticDef_128 l h) c2 x m⟩, valDef_38 (complexAnalyticDef_38 l h) (MatrixLinearNs1474 l h) matrix_deriv_coeff_eq_lem p H x m⟩⟩, v, mv⟩
  have e : matrix_linear_le_lem_12 (V 2 f)⁻¹.1 * matrix_linear_le_lem_12 (V 2 f).1 = 1 := by rw [← zmod_eq_lem_358, Units.mul_inv, polynomial_rings_lt_lem_178]
  rw [matrix_mem_lem_208, matrix_mem_lem_208, ← one_mul ((V 2 f).1 * _), ← one_mul (matrix_linear_le_lem_12 _ * (V 2 f).1), ← e, mul_assoc, mul_assoc, ← mul_assoc (matrix_linear_le_lem_12 (V 2 f).1),
    cen mv (MatrixLinearNs1474 2 f), ← mul_assoc (matrix_linear_le_lem_12 (V 2 f).1), matrix_linear_eq_lem_2252 ((k b m).1 2 f) rfl rfl, mul_assoc]
end PureShimura.MatrixLinearNs1270.ArtinGaloisNs1112
end
end
