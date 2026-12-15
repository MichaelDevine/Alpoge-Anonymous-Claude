import Proofs.MatrixLinear.TMatrix710

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1854.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

open Kronecker

section
variable {R : Type} [CommRing R]

theorem matrix_linear_eq_lem_12602 (a b : PlacedSiteTensor g R) (Y : AbelianHeightsNs14 g R) : matrix_linear_exists_lem_20 (a * b) Y = matrix_linear_exists_lem_20 a (matrix_linear_exists_lem_20 b Y) := by
  ext i j
  simp only [matrix_linear_exists_lem_20, of_apply, mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem matrix_linear_eq_lem_474 (P Q Y : AbelianHeightsNs14 g R) : matrix_linear_exists_lem_20 (P ⊗ₖ Q) Y = P * Y * Qᵀ := by
  ext i j
  simp only [matrix_linear_exists_lem_20, of_apply, mul_apply, kroneckerMap_apply, transpose_apply, Finset.sum_mul,
    Fintype.sum_prod_type, mul_right_comm _ (Q _ _)]
  exact Finset.sum_comm

theorem matrix_linear_eq_lem_8856 (v : PlacedSiteTensor g R) (p q : artinGaloisDef_1040 g × artinGaloisDef_1040 g) : matrix_linear_exists_lem_20 v (single q.1 q.2 1) p.1 p.2 = v p q := by
  simp only [matrix_linear_exists_lem_20, of_apply]
  rw [Finset.sum_eq_single q (fun r _ h => by
    rw [single_apply_of_ne _ _ _ _ _ fun e => h (Prod.ext e.1.symm e.2.symm), mul_zero]) (by simp),
    single_apply_same, mul_one]

theorem matrix_linear_eq_lem_330 {a b : PlacedSiteTensor g R} (h : ∀ Y Z : AbelianHeightsNs14 g R, (Yᵀ * matrix_linear_exists_lem_20 a Z).trace = (Zᵀ * matrix_linear_exists_lem_20 b Y).trace) :
    a = bᵀ := Matrix.ext fun p q => by
  have := h (single p.1 p.2 1) (single q.1 q.2 1)
  rwa [transpose_single, transpose_single, trace_single_mul, trace_single_mul, one_smul, one_smul,
    matrix_linear_eq_lem_8856, matrix_linear_eq_lem_8856] at this

end

section
variable {κ : Type} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
theorem matrix_eq_lem_2440 (A B : Matrix κ κ ℤ) : matrixMatrixDef_80 (A * B) = matrixMatrixDef_80 A * matrixMatrixDef_80 B :=
  Matrix.map_mul (f := Int.castRingHom ℝ)

theorem finrank_submodule_matrix_exists_lem {P : Matrix κ κ ℝ} (h : P * P = P) : P.trace ≤ Fintype.card κ := by
  rw [← trace_toLin'_eq, ((LinearMap.isProj_range_iff_isIdempotentElem _).2
    (show toLin' P ∘ₗ toLin' P = toLin' P by rw [← toLin'_mul, h])).trace]
  exact_mod_cast (Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℝ).le

theorem matrix_abs_le_lem_4 (s1 : ArtinGaloisNs46) (witt_subspace_le_lem_560 : MatrixLinearNs1934) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, ∀ (Q : Matrix κ κ ℝ) χ
    (A : Matrix κ κ ℤ) (ε ν : ℝ), ConvexMeasureNs1494 c Q χ → 0 < ν → (matrixMatrixDef_80 A)ᵀ * Q = ε • (Q * matrixMatrixDef_80 A) →
    ε * (matrixMatrixDef_80 A * matrixMatrixDef_80 A).trace ≤ ν → ∀ i j, |(A i j : ℝ)| ≤ C * ν := by
  obtain ⟨C, H⟩ := witt_subspace_le_lem_560 κ c hc
  obtain ⟨_, -, H'⟩ := s1 κ c hc
  refine ⟨C, fun Q χ A ε ν w hν h1 h2 => ?_⟩
  have u := (isUnit_iff_isUnit_det _).1 (H' Q χ w).1.isUnit
  refine H Q χ ν {A} w hν (fun B hB => ?_) A rfl ?_
  · rwa [hB, h1, trace_mul_comm, smul_mul_assoc, mul_smul_comm, mul_assoc,
      nonsing_inv_mul_cancel_left _ _ u, trace_smul]
  · rw [mul_assoc, h1, mul_smul_comm, nonsing_inv_mul_cancel_left _ _ u]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, rfl, rfl⟩)

theorem mvpoly_poly_eq_lem_28 (s1 : ArtinGaloisNs46) (witt_subspace_eq_lem_2272 : MatrixLinearNs2454) (witt_subspace_le_lem_560 : MatrixLinearNs1934) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, ∀ (Q Q' : Matrix κ κ ℝ) χ χ'
    (B B' : Matrix κ κ ℤ) (ν : ℝ), ConvexMeasureNs1494 c Q χ → ConvexMeasureNs1494 c Q' χ' → 0 < ν → Q * matrixMatrixDef_80 B' = (Q' * matrixMatrixDef_80 B)ᵀ →
    2 * (matrixMatrixDef_80 B' * matrixMatrixDef_80 B).trace ≤ ν → ∀ i j, |(B i j : ℝ)| ≤ C * ν := by
  obtain ⟨C, H⟩ := matrix_abs_le_lem_4 (κ := κ ⊕ κ) s1 witt_subspace_le_lem_560 hc
  refine ⟨C, fun Q Q' χ χ' B B' ν w w' hν h1 h2 i j => ?_⟩
  have e : matrixMatrixDef_80 (fromBlocks 0 B' B 0) = fromBlocks 0 (matrixMatrixDef_80 B') (matrixMatrixDef_80 B) 0 := by
    simp [matrixMatrixDef_80, fromBlocks_map]
  have h3 := congrArg transpose h1
  rw [transpose_transpose, transpose_mul, w.1.eq] at h3
  rw [transpose_mul, w'.1.eq] at h1
  refine H _ _ (fromBlocks 0 B' B 0) 1 ν ((witt_subspace_eq_lem_2272 κ κ c Q χ hc w).2 Q' χ' w').2 hν
    (by simp [e, fromBlocks_transpose, fromBlocks_multiply, h1, h3]) ?_ (.inr i) (.inl j)
  rw [e, fromBlocks_multiply, show ∀ a b c d : Matrix κ κ ℝ, (fromBlocks a b c d).trace =
    a.trace + d.trace from fun _ _ _ _ => Fintype.sum_sum_type _]
  simpa [trace_mul_comm (matrixMatrixDef_80 B), two_mul] using h2

end

theorem wt (s1 : ArtinGaloisNs46) (witt_subspace_eq_lem_2272 : MatrixLinearNs2454) (witt_subspace_eq_lem_3180 : PolynomialRingsNs136) {c : ℝ} (hc : 0 < c) : ∃ c' : ℝ, 0 < c' ∧ ∀ τ : ArtinGaloisNs1088 g,
    CombinatoricsGraphNs10 c τ → ∃ χ, ConvexMeasureNs1494 c' (matrixMatrixDef_250 τ ⊗ₖ (matrixMatrixDef_250 τ)⁻¹) χ := by
  obtain ⟨a, ha, H⟩ := witt_subspace_eq_lem_3180 g c hc
  obtain ⟨b, hb, H'⟩ := s1 (artinGaloisDef_1040 g) a ha
  have := lt_min ha hb
  exact ⟨_, pow_pos this 2, fun τ h => ⟨_, ((witt_subspace_eq_lem_2272 _ _ _ _ _ this ((witt_subspace_eq_lem_2272 _ Unit _ _ _ ha (H τ h).1).1 _ this
    (min_le_left _ _))).2 _ _ ((witt_subspace_eq_lem_2272 _ Unit _ _ _ hb (H' _ _ (H τ h).1).2).1 _ this (min_le_right _ _))).1⟩⟩

theorem matrix_mem_lem_2 (γ : IsMultiplicativeSpectrumPoint g) : matrixMatrixDef_80 γ⁻¹.1 * matrixMatrixDef_80 γ.1 = 1 := by
  rw [← matrix_eq_lem_2440, core_arithmetic_eq_lem_44]
  exact Matrix.map_one _ (by simp) (by simp)

theorem matrix_linear_eq_lem_13876 (h2 : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) :
    artinGaloisDef_132 (arithmeticAction γ.1 τ) = matrixMatrixDef_80 γ.1 * artinGaloisDef_132 τ * matrixMatrixDef_80 γ⁻¹.1 := by
  rw [(h2 g).1, (((h2 g).2.2.2 _ ((h2 g).2.1 γ).1).2 τ h).2.1, core_arithmetic_eq_lem_9436, inv_eq_left_inv (matrix_mem_lem_2 γ)]

theorem matrix_linear_eq_lem_10682 (γ : IsMultiplicativeSpectrumPoint g) {W : AbelianHeightsNs14 g ℝ} (h : PolynomialRingsNs660 W) : PolynomialRingsNs660 (matrixMatrixDef_80 γ.1 * W * matrixMatrixDef_80 γ⁻¹.1) := by
  have k : ∀ γ : IsMultiplicativeSpectrumPoint g, (matrixMatrixDef_80 γ.1)ᵀ * J (Fin g) ℝ = J (Fin g) ℝ * matrixMatrixDef_80 γ⁻¹.1 := fun γ => by
    have : γ.1ᵀ * J (Fin g) ℤ = J (Fin g) ℤ * γ⁻¹.1 := by
      rw [SymplecticGroup.coe_inv]
      simp [← mul_assoc, J_squared]
    have := congrArg matrixMatrixDef_80 this
    rwa [matrix_eq_lem_2440, matrix_eq_lem_2440, ← core_arithmetic_eq_lem_9436 (J _ _), abs_lt_lem_476, matrix_abs_lt_lem_42] at this
  have linear_recurrence_eq_lem_486 := k γ⁻¹
  rw [inv_inv] at linear_recurrence_eq_lem_486
  rw [PolynomialRingsNs660] at h ⊢
  rw [transpose_mul, transpose_mul]
  linear_combination (norm := noncomm_ring) (matrixMatrixDef_80 γ⁻¹.1)ᵀ * (h * matrixMatrixDef_80 γ⁻¹.1 + Wᵀ * k γ) -
    linear_recurrence_eq_lem_486 * (W * matrixMatrixDef_80 γ⁻¹.1)

theorem matrix_linear_eventually_lem_2 (h1 : coefficientNorm) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) {W : AbelianHeightsNs14 g ℝ} (hW : PolynomialRingsNs660 W) (Y : AbelianHeightsNs14 g ℝ) :
    (Yᵀ * (matrixMatrixDef_250 τ * W * (matrixMatrixDef_250 τ)⁻¹ᵀ)).trace = (artinGaloisDef_132 τ * W * artinGaloisDef_132 τ * Y).trace := by
  obtain ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, -⟩ := (h1 g).1 τ h
  have w := J_squared (Fin g) ℝ
  have w' : ∀ x : AbelianHeightsNs14 g ℝ, x * J (Fin g) ℝ * J (Fin g) ℝ = -x := fun x => by
    rw [mul_assoc, w, mul_neg_one]
  have k : ∀ A : AbelianHeightsNs14 g ℝ, PolynomialRingsNs660 A → Aᵀ = J (Fin g) ℝ * A * J (Fin g) ℝ := fun A (h : _ = _) => by
    linear_combination (norm := noncomm_ring) Aᵀ * w - h * J (Fin g) ℝ
  rw [← trace_transpose (_ * Y), transpose_mul, inv_eq_right_inv (B := -(artinGaloisDef_132 τ * J (Fin g) ℝ)) (by
    rw [matrixMatrixDef_250]
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * mvpolyPolyDef_950 * J (Fin g) ℝ - w), matrixMatrixDef_250]
  simp only [transpose_mul, transpose_neg, J_transpose, k _ core_arithmetic_eq_lem_9840, k _ hW, ← mul_assoc, mul_neg, neg_mul,
    neg_neg, w, w', one_mul]

theorem matrix_linear_prop_lem_494 (h1 : coefficientNorm) (h2 : ArtinGaloisNs94) (h_step_hyp_16030 : ArtinGaloisNs1838) (h5 : MatrixLinearNs992) (s1 : ArtinGaloisNs46) (witt_subspace_eq_lem_2272 : MatrixLinearNs2454) (witt_subspace_eq_lem_3180 : PolynomialRingsNs136) (witt_subspace_le_lem_560 : MatrixLinearNs1934)
    (h_step_hyp_28996 : ArtinGaloisNs3142) : IsArtinGaloisExistsPred314 := fun g c hc => by
  obtain ⟨c', hc', w⟩ := wt (g := g) s1 witt_subspace_eq_lem_2272 witt_subspace_eq_lem_3180 hc
  obtain ⟨C, H⟩ := mvpoly_poly_eq_lem_28 (κ := artinGaloisDef_1040 g × artinGaloisDef_1040 g) s1 witt_subspace_eq_lem_2272 witt_subspace_le_lem_560 hc'
  refine ⟨C * (2 * (Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g) + 1)),
    fun 𝔫 𝔷 τ τ' γ D v r hn hz hc hw r' p a b i j => ?_⟩
  obtain ⟨χ, abelianHeightsDef_260⟩ := w τ r
  obtain ⟨χ', complexAnalyticDef_38⟩ := w _ r'
  obtain ⟨q0, -, -, -, -, q⟩ := h5 g 𝔷 τ hz
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, -⟩ : (∀ Y, matrix_linear_exists_lem_20 (matrixMatrixDef_80 v) Y ∈ matrixLinearDef_666 𝔷) ∧ (∀ Y ∈ matrixLinearDef_666 𝔷, matrix_linear_exists_lem_20 (matrixMatrixDef_80 v) Y = (D : ℝ) • Y) ∧
    (∀ Y Z, (matrix_linear_exists_lem_20 (matrixMatrixDef_80 v) Y * Z).trace = (Y * matrix_linear_exists_lem_20 (matrixMatrixDef_80 v) Z).trace) ∧ _ := q D v p
  have CoreArithmeticNs646 : (0 : ℝ) < D := Nat.cast_pos.2 p.1
  have tensorKronecker : ∀ P Q : AbelianHeightsNs14 g ℤ, matrixMatrixDef_80 (P ⊗ₖ Qᵀ) = matrixMatrixDef_80 P ⊗ₖ (matrixMatrixDef_80 Q)ᵀ := fun P Q =>
    Matrix.ext fun _ _ => Int.cast_mul _ _
  have core_arithmetic_le_lem_4728 := matrix_mem_lem_2 γ
  have := H _ _ χ χ' (γ.1 ⊗ₖ γ⁻¹.1ᵀ * v) (v * γ⁻¹.1 ⊗ₖ γ.1ᵀ)
    (2 * (Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g) + 1) * D ^ 2) abelianHeightsDef_260 complexAnalyticDef_38 (by positivity) (matrix_linear_eq_lem_330 fun Y Z => ?_) ?_
    (i, j) (a, b)
  · rwa [← matrix_linear_eq_lem_8856 (γ.1 ⊗ₖ γ⁻¹.1ᵀ * v), matrix_linear_eq_lem_12602, matrix_linear_eq_lem_474, transpose_transpose, ← mul_assoc C] at this
  · simp only [matrix_eq_lem_2440, tensorKronecker, matrix_linear_eq_lem_12602, matrix_linear_eq_lem_474, transpose_transpose]
    rw [matrix_linear_eventually_lem_2 h1 r.1 (matrix_linear_eq_lem_11096 hz.2.1 (witt_subspace_eq_lem_336 _)), matrix_linear_eventually_lem_2 h1 r'.1 (matrix_linear_eq_lem_10682 γ (matrix_linear_eq_lem_11096 hz.2.1 (witt_subspace_eq_lem_336 _))), matrix_linear_eq_lem_13876 h2 γ hw.1]
    have k : ∀ W ∈ matrixLinearDef_666 𝔷, (artinGaloisDef_132 τ' - artinGaloisDef_132 τ) * W = W * (artinGaloisDef_132 τ' - artinGaloisDef_132 τ) := fun W hW => matrix_linear_eq_lem_8956 (fun B hB =>
      (matrix_linear_eq_lem_8956 (fun A hA => by rw [← matrix_eq_lem_766, ← matrix_eq_lem_766, hc A hA B hB]) hw.2).symm) hW
    have linear_recurrence_eq_lem_486 : ∀ W ∈ matrixLinearDef_666 𝔷, artinGaloisDef_132 τ' * W * artinGaloisDef_132 τ' = artinGaloisDef_132 τ * W * artinGaloisDef_132 τ := fun W hW => by
      have j := ((h1 g).1 τ r.1).1
      have j' := ((h1 g).1 τ' hw.1).1
      refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
      simp only [two_smul]
      linear_combination (norm := noncomm_ring) (j' - j) * W + W * (j' - j) - artinGaloisDef_132 τ' * k W hW +
        k W hW * artinGaloisDef_132 τ' - k _ (matrix_linear_mem_lem_1070 hz hW)
    have linear_recurrence_eq_lem_500 : ∀ Y Z, D * (artinGaloisDef_132 τ * matrix_linear_exists_lem_20 (matrixMatrixDef_80 v) Y * artinGaloisDef_132 τ * Z).trace =
        (artinGaloisDef_132 τ * matrix_linear_exists_lem_20 (matrixMatrixDef_80 v) Y * (artinGaloisDef_132 τ * matrix_linear_exists_lem_20 (matrixMatrixDef_80 v) Z)).trace := fun Y Z => by
      rw [← mul_assoc, ← matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_182 _ (q0 _ (witt_subspace_eq_lem_336 Y)), smul_mul_assoc, trace_smul, smul_eq_mul]
    refine mul_left_cancel₀ CoreArithmeticNs646.ne' ?_
    rw [linear_recurrence_eq_lem_500, trace_mul_comm, ← linear_recurrence_eq_lem_500, ← linear_recurrence_eq_lem_486 _ (witt_subspace_eq_lem_336 Y), ← mul_assoc _ _ (matrixMatrixDef_80 γ.1), trace_mul_comm]
    simp only [← mul_assoc, show ∀ x, x * matrixMatrixDef_80 γ⁻¹.1 * matrixMatrixDef_80 γ.1 = x from fun x => by
      rw [mul_assoc, core_arithmetic_le_lem_4728, mul_one]]
  · have e : matrixMatrixDef_80 v * matrixMatrixDef_80 v = (D : ℝ) • matrixMatrixDef_80 v := Matrix.ext fun p q => by
      rw [← matrix_linear_eq_lem_8856 (matrixMatrixDef_80 v * matrixMatrixDef_80 v), matrix_linear_eq_lem_12602, core_arithmetic_exists_lem_182 _ (witt_subspace_eq_lem_336 _), Matrix.smul_apply, matrix_linear_eq_lem_8856, Matrix.smul_apply]
    have := finrank_submodule_matrix_exists_lem (P := (D : ℝ)⁻¹ • matrixMatrixDef_80 v) (by
      rw [smul_mul_assoc, mul_smul_comm, e, inv_smul_smul₀ CoreArithmeticNs646.ne'])
    rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ CoreArithmeticNs646] at this
    rw [matrix_eq_lem_2440, matrix_eq_lem_2440, tensorKronecker, tensorKronecker, mul_assoc (matrixMatrixDef_80 v), ← mul_assoc _ _ (matrixMatrixDef_80 v), ← mul_kronecker_mul,
      ← transpose_mul, core_arithmetic_le_lem_4728, transpose_one, one_kronecker_one, one_mul, e, trace_smul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left this CoreArithmeticNs646.le]

end MatrixLinearNs2372.MatrixLinearNs1854.T
