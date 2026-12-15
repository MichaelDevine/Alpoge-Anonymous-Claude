import Proofs.CoreArithmetic.MatrixLinearNs1854CoreArithmeticExists
import Proofs.ArtinGalois.MatrixLinearNs790SubmoduleMatrixCard
import Proofs.CombinatoricsGraph.MatrixLinearNs2372CombinatoricsGraphEq
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearEqPart7
import Proofs.MatrixLinear.TStatementTypeBridge

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1854.T
open Matrix Complex Filter Topology Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section
variable {κ : Type} [Fintype κ] [DecidableEq κ]


theorem matrix_abs_le_of_card_lem {c : ℝ} (hc : 0 < c) {R₀ : ℕ} (hR : CoreArithmeticNs1418.ContainsSpecialLinear R₀) (hκ : Fintype.card κ ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ C : ℝ, C ≤ CoreArithmeticNs1418.E 5 R₀ ∧ ∀ (Q : Matrix κ κ ℝ) χ
    (A : Matrix κ κ ℤ) (ε ν : ℝ), ConvexMeasureNs1494 c Q χ → 0 < ν → (matrixMatrixDef_80 A)ᵀ * Q = ε • (Q * matrixMatrixDef_80 A) →
    ε * (matrixMatrixDef_80 A * matrixMatrixDef_80 A).trace ≤ ν → ∀ i j, |(A i j : ℝ)| ≤ C * ν := by
  obtain ⟨C, mvpoly_poly_eq_lem_1986, H⟩ := matrix_linear_eq_lem_5724 κ c hc R₀ hR hκ hcR
  obtain ⟨_, -, -, H'⟩ := tensor_liouville_eq_lem_382 κ c hc R₀ hR hκ hcR
  refine ⟨C, mvpoly_poly_eq_lem_1986, fun Q χ A ε ν w hν h1 h2 => ?_⟩
  have u := (isUnit_iff_isUnit_det _).1 (H' Q χ w).1.isUnit
  refine H Q χ ν {A} w hν (fun B hB => ?_) A rfl ?_
  · rwa [hB, h1, trace_mul_comm, smul_mul_assoc, mul_smul_comm, mul_assoc,
      nonsing_inv_mul_cancel_left _ _ u, trace_smul]
  · rw [mul_assoc, h1, mul_smul_comm, nonsing_inv_mul_cancel_left _ _ u]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, rfl, rfl⟩)

theorem matrix_abs_le_of_card_lem_2 (witt_subspace_eq_lem_2272 : MatrixLinearNs2454) {c : ℝ} (hc : 0 < c) {R₀ : ℕ} (hR : CoreArithmeticNs1418.ContainsSpecialLinear R₀) (hκ : Fintype.card (κ ⊕ κ) ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ C : ℝ, C ≤ CoreArithmeticNs1418.E 5 R₀ ∧ ∀ (Q Q' : Matrix κ κ ℝ) χ χ'
    (B B' : Matrix κ κ ℤ) (ν : ℝ), ConvexMeasureNs1494 c Q χ → ConvexMeasureNs1494 c Q' χ' → 0 < ν → Q * matrixMatrixDef_80 B' = (Q' * matrixMatrixDef_80 B)ᵀ →
    2 * (matrixMatrixDef_80 B' * matrixMatrixDef_80 B).trace ≤ ν → ∀ i j, |(B i j : ℝ)| ≤ C * ν := by
  obtain ⟨C, mvpoly_poly_eq_lem_1986, H⟩ := matrix_abs_le_of_card_lem (κ := κ ⊕ κ) hc hR hκ hcR
  refine ⟨C, mvpoly_poly_eq_lem_1986, fun Q Q' χ χ' B B' ν w w' hν h1 h2 i j => ?_⟩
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

theorem combinatorics_graph_exists_lem_34 (witt_subspace_eq_lem_2272 : MatrixLinearNs2454) {c : ℝ} (hc : 0 < c) {R₀ : ℕ} (hR : CoreArithmeticNs1418.ContainsSpecialLinear R₀) (hκ : g ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ c' : ℝ, c'⁻¹ ≤ CoreArithmeticNs1418.E 4 R₀ ∧ 0 < c' ∧ ∀ τ : ArtinGaloisNs1088 g,
    CombinatoricsGraphNs10 c τ → ∃ χ, ConvexMeasureNs1494 c' (matrixMatrixDef_250 τ ⊗ₖ (matrixMatrixDef_250 τ)⁻¹) χ := by
  obtain ⟨a, mvpoly_poly_eq_lem_1986, ha, H⟩ := combinatorics_graph_eq_lem_3918 g c hc R₀ hR hκ hcR
  obtain ⟨b, polynomial_rings_eq_lem_4406, hb, H'⟩ := tensor_liouville_eq_lem_382 (artinGaloisDef_1040 g) a ha _ (hR.E 2) (CoreArithmeticNs1418.up (CoreArithmeticNs1418.card_abs_le_lem_14 hR hκ)) mvpoly_poly_eq_lem_1986
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at polynomial_rings_eq_lem_4406
  have := lt_min ha hb
  exact ⟨_, CoreArithmeticNs1418.core_arithmetic_le_lem_968 (k := 3) hR (by have := CoreArithmeticNs1418.abs_le_lem_1526 (CoreArithmeticNs1418.core_arithmetic_le_lem_6560 (k := 3) mvpoly_poly_eq_lem_1986) (CoreArithmeticNs1418.core_arithmetic_le_lem_6560 polynomial_rings_eq_lem_4406); repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | exact CoreArithmeticNs1418.CoreArithmeticNs580.log_sqrt_eq_lem (by with_reducible assumption) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14),
    pow_pos this 2, fun τ h => ⟨_, ((witt_subspace_eq_lem_2272 _ _ _ _ _ this ((witt_subspace_eq_lem_2272 _ Unit _ _ _ ha (H τ h).1).1 _ this
    (min_le_left _ _))).2 _ _ ((witt_subspace_eq_lem_2272 _ Unit _ _ _ hb (H' _ _ (H τ h).1).2).1 _ this (min_le_right _ _))).1⟩⟩

theorem combinatorics_graph_eq_lem_1656 (h1 : coefficientNorm) (h2 : ArtinGaloisNs94) (h5 : MatrixLinearNs992) (witt_subspace_eq_lem_2272 : MatrixLinearNs2454) : IsAbsExistsPred312 := fun g c hc R₀ hR hκ hcR => by
  obtain ⟨c', mvpoly_poly_eq_lem_1986, hc', w⟩ := combinatorics_graph_exists_lem_34 (g := g) witt_subspace_eq_lem_2272 hc hR hκ hcR
  obtain ⟨C, polynomial_rings_eq_lem_4406, H⟩ := matrix_abs_le_of_card_lem_2 (κ := artinGaloisDef_1040 g × artinGaloisDef_1040 g) witt_subspace_eq_lem_2272 hc' (hR.E 4) (CoreArithmeticNs1418.up (CoreArithmeticNs1418.card_abs_le_lem_10 hR hκ)) mvpoly_poly_eq_lem_1986
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at polynomial_rings_eq_lem_4406
  refine ⟨C * (2 * (Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g) + 1)), CoreArithmeticNs1418.core_arithmetic_le_lem_5758 (k := 11) hR (CoreArithmeticNs1418.core_arithmetic_le_lem_6560 polynomial_rings_eq_lem_4406) (by positivity) (by have := CoreArithmeticNs1418.up (k := 11) (CoreArithmeticNs1418.card_abs_le_lem_42 hR hκ); repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | exact CoreArithmeticNs1418.CoreArithmeticNs580.log_sqrt_eq_lem (by with_reducible assumption) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14),
    fun 𝔫 𝔷 τ τ' γ D v r hn hz hc hw r' p a b i j => ?_⟩
  clear mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 hcR hκ hR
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

theorem combinatorics_graph_exists_lem_88 (h1 : coefficientNorm) (h3 : ArtinGaloisNs1838) (h4 : ConvexMeasureNs386) (d1 : IsArtinGaloisMemPred32) (matrix_linear_ne_zero_lem_38 : MatrixLinearNs790.SubmoduleMatrixCardStruct14) (artin_galois_eq_lem_4184 : IsCoreArithmeticExistsPred248) {c : ℝ} (hc : 0 < c)
    {R₀ : ℕ} (hR : CoreArithmeticNs1418.ContainsSpecialLinear R₀) (hκ : g ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ a : ℕ, a ≤ CoreArithmeticNs1418.E 14 R₀ ∧ ∀ (𝔫 : Lie g) τ (X : ℕ) (x : ℝ), X + 2 ≤ x → CombinatoricsGraphNs10 c τ → ArtinGaloisNs1668 𝔫 τ → SchemesCurvesNs30 (matrix_linear_le_lem_32 𝔫) X →
    ∃ (𝔷 : Lie g) (D : ℕ), ArtinGaloisNs1668 𝔷 τ ∧ (∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A) ∧
      (∀ Y, PolynomialRingsNs660 Y → (∀ A ∈ 𝔫, Y * toR A = toR A * Y) → Y ∈ matrixLinearDef_666 𝔷) ∧ SchemesCurvesNs30 (matrix_linear_le_lem_32 𝔷) D ∧ D ≤ x ^ a := by
  obtain ⟨κ, h_le_hyp_11092, H⟩ := artin_galois_eq_lem_4184 g c hc R₀ hR hκ hcR
  obtain ⟨b, h_le_hyp_1686, Z⟩ := matrix_linear_ne_zero_lem_38 (artinGaloisDef_1040 g) _ (hR.E 1) (CoreArithmeticNs1418.card_abs_le_lem_14 hR hκ)
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at h_le_hyp_1686
  obtain ⟨-, ⟨𝔰, s1, s2⟩, -, witt_subspace_eq_lem_2272, -⟩ := h4 g
  refine ⟨(((κ + 2) * b + 2) * b + 2) * κ, CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 13) hR (by have := CoreArithmeticNs1418.up (k := 13) h_le_hyp_1686; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | exact CoreArithmeticNs1418.CoreArithmeticNs580.log_sqrt_eq_lem (by with_reducible assumption) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14),
    fun 𝔫 τ X x hx r n d => ?_⟩
  clear h_le_hyp_11092 h_le_hyp_1686 hcR hκ hR
  obtain ⟨𝔷, matrix_linear_mem_lem_1776, matrix_linear_mem_lem_616⟩ := witt_subspace_eq_lem_2272 (matrix_linear_le_lem_32 𝔫)
  have n' : ArtinGaloisNs1668 (𝔰 ⊓ 𝔷) τ := ⟨r.1, fun A hA => (s1 A).1 hA.1, fun A hA => (submodule_eq_lem_226 h4 _ _).ge
    ⟨((h3 g).2.2 𝔰).2.2.1 _ ((s2 _).2 ((h1 g).1 τ r.1).2.1) _ (matrix_linear_iff_lem_1258 hA.1), (matrix_linear_mem_lem_616 _).2 fun B hB => by
      have k := (matrix_linear_mem_lem_616 _).1 (matrix_linear_iff_lem_1258 hA.2)
      linear_combination (norm := noncomm_ring) artinGaloisDef_132 τ * k B hB - k B hB * artinGaloisDef_132 τ -
        matrix_linear_eq_lem_8956 k (n.2.2 B hB)⟩⟩
  obtain ⟨-, a1, a2⟩ := Z ((X + 2) ^ κ) (by positivity)
  obtain ⟨D, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (H _ τ n').2 _ (by positivity) ((Z (((X + 2) ^ κ + 2) ^ b)
    (by positivity)).2.2 𝔰.toSubmodule 𝔷.toSubmodule (by
      convert a1 _ (d1 g).1 using 1
      refine Set.ext fun A => (s1 A).trans ?_
      change _ ↔ Aᵀ * combinatoricsGraphDef_32 _ + combinatoricsGraphDef_32 _ * A = 0
      rw [← zero_sub, matrix_linear_eq_lem_9496, abs_lt_lem_476, show combinatoricsGraphDef_32 (0 : AbelianHeightsNs14 g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
        zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, PolynomialRingsNs660]) (by
      convert (a2 𝔫.toSubmodule ⊥ ((H 𝔫 τ n).1 X r d) fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
      exact Set.ext fun A => (matrix_linear_mem_lem_1776 A).trans (forall₂_congr fun B _ => sub_eq_zero.symm))).2.1
  have core_arithmetic_le_lem_5742 : 2 ≤ x := le_trans (le_add_of_nonneg_left X.cast_nonneg) hx
  exact ⟨_, D, n', fun A hA B hB => ((matrix_linear_mem_lem_1776 B).1 hB.2 A hA).symm, fun Y core_arithmetic_le_lem_1694 y2 => (submodule_eq_lem_226 h4 _ _).ge
    ⟨(s2 Y).2 core_arithmetic_le_lem_1694, (matrix_linear_mem_lem_616 Y).2 y2⟩, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406.trans (up core_arithmetic_le_lem_5742 (by positivity) (up core_arithmetic_le_lem_5742 (by positivity)
      (up core_arithmetic_le_lem_5742 (by positivity) (pow_le_pow_left₀ (by positivity) hx κ) b) b) κ)⟩

theorem combinatorics_graph_prop_lem_350 (h1 : coefficientNorm) (h2 : ArtinGaloisNs94) (h3 : ArtinGaloisNs1838) (h4 : ConvexMeasureNs386) (h5 : MatrixLinearNs992) (h_eq_hyp_32 : MatrixLinearNs2856) (h_step_hyp_48100 : PolynomialRingsNs1912) (h12 : PolynomialRingsNs2336)
    (artin_galois_le_lem_820 : CoreArithmeticNs1418.IsAbelianHeightsLePred70) (d1 : IsArtinGaloisMemPred32) (matrix_linear_ne_zero_lem_38 : MatrixLinearNs790.SubmoduleMatrixCardStruct14) (artin_galois_eq_lem_4184 : IsCoreArithmeticExistsPred248) (ta : IsAbsExistsPred312) (tb : IsArtinGaloisExistsPred344) : IsCardAbsExistsPred16 :=
    fun g c hc R₀ hR hκ hcR => by
  obtain ⟨a, h_ne_zero_hyp_1158, Ha⟩ := combinatorics_graph_exists_lem_88 (g := g) h1 h3 h4 d1 matrix_linear_ne_zero_lem_38 artin_galois_eq_lem_4184 hc hR hκ hcR
  obtain ⟨C1, h_le_hyp_11092, H1⟩ := ta g c hc R₀ hR hκ hcR
  obtain ⟨ArtinGaloisNs674, h_le_hyp_1686, H2⟩ : ∃ C : ℝ, C ≤ CoreArithmeticNs1418.E 12 R₀ ∧ CoreArithmeticNs1418.MatrixLinearNs1524 g c C := ⟨_, le_rfl, artin_galois_le_lem_820 g c R₀ hR hκ hc hcR⟩
  obtain ⟨c', h_card_le_hyp_254, hc', w⟩ := combinatorics_graph_eq_lem_3918 g c hc R₀ hR hκ hcR
  obtain ⟨MatrixLinearNs1582, h_finrank_hyp_72, MatrixLinearNs1458⟩ := matrix_linear_eq_lem_5724 (artinGaloisDef_1040 g) c' hc' _ (hR.E 2) (CoreArithmeticNs1418.up (CoreArithmeticNs1418.card_abs_le_lem_14 hR hκ)) h_card_le_hyp_254
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at h_finrank_hyp_72
  obtain ⟨k, h_le_hyp_7128, hk⟩ : ∃ k : ℕ, k ≤ CoreArithmeticNs1418.E 12 R₀ ∧ max (max C1 ArtinGaloisNs674) (max MatrixLinearNs1582 1) < 2 ^ k := ⟨_, le_rfl,
    CoreArithmeticNs1418.card_le_lem_830 (max_le (max_le h_le_hyp_11092 h_le_hyp_1686) (max_le (CoreArithmeticNs1418.core_arithmetic_le_lem_6560 h_finrank_hyp_72) (inv_one.symm.trans_le (hR.E 12).core_arithmetic_le_lem_116)))⟩
  simp only [max_lt_iff] at hk
  let ι := Option ((artinGaloisDef_1040 g × artinGaloisDef_1040 g) × artinGaloisDef_1040 g × artinGaloisDef_1040 g ⊕ (artinGaloisDef_1040 g × artinGaloisDef_1040 g) × artinGaloisDef_1040 g × artinGaloisDef_1040 g ⊕ artinGaloisDef_1040 g × artinGaloisDef_1040 g)
  refine ⟨(k + (a + 1) * 2 + 2) * Fintype.card ι, CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 14) hR (by
    simp only [ι, Fintype.card_option, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; have := CoreArithmeticNs1418.up (k := 14) h_le_hyp_7128; have := CoreArithmeticNs1418.core_arithmetic_le_lem_5026 14 hκ; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | exact CoreArithmeticNs1418.CoreArithmeticNs580.log_sqrt_eq_lem (by with_reducible assumption) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14), fun τ X Y r => ?_⟩
  clear h_ne_zero_hyp_1158 h_le_hyp_11092 h_le_hyp_1686 h_card_le_hyp_254 h_finrank_hyp_72 h_le_hyp_7128 hcR hκ hR
  obtain ⟨S, S1, CoreArithmeticNs2740⟩ := count_2 ((X + Y + 2) ^ (k + (a + 1) * 2)) (fun (d : ι → ℤ) (p : ArtinGaloisNs1088 g) =>
    ∃ 𝔩, ArtinGaloisNs1668 𝔩 p ∧ MatrixLinearNs80 𝔩 X (of fun i j => d (some (.inr (.inl (i, j))))) ∧
      MatrixLinearNs946 𝔩 (of fun i j => d (some (.inr (.inr (i, j))))) p ∧ (d none : ℝ) ≠ 0 ∧
      (d none : ℝ) • artinGaloisDef_132 p - matrix_linear_exists_lem_20 (matrixMatrixDef_80 (of fun i j => d (some (.inl (i, j))))) (artinGaloisDef_132 τ) ∈ matrixLinearDef_666 𝔩) (by
    rintro d p q ⟨𝔩, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736⟩ ⟨h_step_hyp_27536, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, -, polynomial_rings_eq_lem_2634⟩
    obtain rfl := le_antisymm (tensor_liouville_le_lem_108 h3 h5 p1 witt_subspace_eq_lem_336 p2 core_arithmetic_exists_lem_182) (tensor_liouville_le_lem_108 h3 h5 witt_subspace_eq_lem_336 p1 core_arithmetic_exists_lem_182 p2)
    refine tb g 𝔩 _ q p witt_subspace_eq_lem_336 ⟨p1.1, ((matrixLinearDef_666 𝔩).smul_mem_iff matrix_linear_le_lem_512).1 ?_⟩ matrix_linear_ne_zero_lem_334 core_arithmetic_ne_zero_lem_70
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem core_arithmetic_iff_lem_736 polynomial_rings_eq_lem_2634)
  refine ⟨S, S1.trans ?_, fun 𝔫 t τ' γ h d hw p hY r' => ?_⟩
  · rw [pow_mul _ (_ + 2), pow_add _ _ 2]
    refine Nat.pow_le_pow_left ?_ _
    have := Nat.one_le_pow (k + (a + 1) * 2) (X + Y + 2) (by omega)
    have := Nat.mul_le_mul_left ((X + Y + 2) ^ (k + (a + 1) * 2))
      (Nat.pow_le_pow_left (Nat.le_add_left 2 (X + Y)) 2)
    omega
  have MatrixLinearNs766 : (0 : ℝ) ≤ X := X.cast_nonneg
  have IsPolynomialRingsExistsPred146 : (0 : ℝ) ≤ Y := Y.cast_nonneg
  obtain ⟨𝔷, D, matrix_linear_mem_lem_1776, matrix_linear_mem_lem_616, polynomialRingsDef_754, h_step_hyp_15942, h_norm_hyp_106⟩ := Ha 𝔫 τ X (X + Y + 2) (by linarith) r h.1 d
  obtain ⟨v, coreArithmeticDef_584⟩ := ((h5 g 𝔷 τ matrix_linear_mem_lem_1776).2.2.2.1 D).1 h_step_hyp_15942
  obtain ⟨a1, -, a2⟩ := h12 g _ ((h2 g).2.1 γ).1
  obtain ⟨𝔩, val_lt_lem_128⟩ := a1 𝔫
  obtain ⟨-, a3, polynomial_rings_le_lem_1128⟩ := a2 _ _ val_lt_lem_128
  have n' := (polynomial_rings_le_lem_1128 τ' hw.1).1 ((h_eq_hyp_32 g 𝔫 τ h.1).2.1 τ' hw).1
  rw [← (h2 g).1] at n'
  obtain ⟨v', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := H2 𝔩 _ X r' n' (a3 γ rfl X d)
  have p' := matrix_linear_prop_lem_784 h2 val_lt_lem_128 hw.1 p
  refine CoreArithmeticNs2740 (fun o => o.elim D (Sum.elim (fun i => (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ * v) i.1 i.2)
    (Sum.elim (fun i => v' i.1 i.2) fun i => (γ.1 * t * γ⁻¹.1) i.1 i.2))) _ ?_
    ⟨𝔩, n', ⟨d.1, polynomial_rings_eq_lem_4406⟩, p', by simpa using h_step_hyp_15942.1.ne', ?_⟩
  · have x1 : (1 : ℝ) ≤ X + Y + 2 := by linarith
    have e1 := le_self_pow₀ x1 a.succ_ne_zero
    have e2 := h_norm_hyp_106.trans (pow_le_pow_right₀ x1 a.le_succ)
    have matrix_linear_eq_lem_9940 := le_self_pow₀ (x1.trans e1) two_ne_zero
    have fin : ∀ {s C y : ℝ}, s ≤ C * y → C < 2 ^ k → 0 ≤ y → y ≤ ((X + Y + 2) ^ (a + 1)) ^ 2 →
        s ≤ ((X + Y + 2) ^ (k + (a + 1) * 2) : ℕ) := fun h0 h1 h2 h3 => h0.trans (by
      push_cast
      rw [pow_add _ k, pow_mul]
      exact mul_le_mul (h1.le.trans (pow_le_pow_left₀ zero_le_two (by linarith) k)) h3 h2
        (by positivity))
    rintro (_ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩)
    · exact fin (by simp) hk.2.2 D.cast_nonneg (e2.trans matrix_linear_eq_lem_9940)
    · refine fin ?_ hk.1.1 (sq_nonneg _) (pow_le_pow_left₀ D.cast_nonneg e2 2)
      have := H1 𝔫 𝔷 τ τ' γ D v r h.1 matrix_linear_mem_lem_1776 matrix_linear_mem_lem_616 hw r' coreArithmeticDef_584 j.1 j.2 i.1 i.2
      rwa [← transpose_transpose γ⁻¹.1, ← matrix_linear_eq_lem_474, ← matrix_linear_eq_lem_12602, matrix_linear_eq_lem_8856] at this
    · exact fin (mvpoly_poly_eq_lem_1986 i j) hk.1.2 (sq_nonneg _) (pow_le_pow_left₀ MatrixLinearNs766 (le_trans (by linarith) e1) 2)
    · have u := (isUnit_iff_isUnit_det _).1 ((h1 g).1 _ r'.1).2.2.1.isUnit
      have s : _ = _ := matrix_linear_eq_lem_11096 n'.2.1 (matrix_linear_iff_lem_1258 p'.1)
      have s' := p'.2 _ p'.1 rfl
      rw [core_arithmetic_eq_lem_9436] at s s'
      have e : (matrixMatrixDef_80 (γ.1 * t * γ⁻¹.1))ᵀ * matrixMatrixDef_250 (arithmeticAction γ.1 τ') =
          -(matrixMatrixDef_250 (arithmeticAction γ.1 τ') * matrixMatrixDef_80 (γ.1 * t * γ⁻¹.1)) := by
        rw [matrixMatrixDef_250]
        linear_combination (norm := noncomm_ring) -(s * artinGaloisDef_132 (arithmeticAction γ.1 τ')) - J (Fin g) ℝ * s'
      refine fin (MatrixLinearNs1458 _ _ (Y + 1) {γ.1 * t * γ⁻¹.1} (w _ r').1 (by linarith) (fun B hB => ?_) _ rfl ?_ i j)
        hk.2.1 (by linarith) (le_trans (by linarith) (e1.trans matrix_linear_eq_lem_9940))
      · rw [hB, e, trace_mul_comm, neg_mul, mul_neg, mul_assoc (matrixMatrixDef_250 _), nonsing_inv_mul_cancel_left _ _ u,
          ← matrix_eq_lem_2440, trace_neg, ← core_arithmetic_eq_lem_9436, matrix_linear_mem_lem_1104, matrix_linear_eq_lem_4956, ← mul_assoc, trace_mul_comm]
        simp only [← mul_assoc, core_arithmetic_eq_lem_44, one_mul, show ∀ x, x * γ⁻¹.1 * γ.1 = x from fun x => by
          rw [mul_assoc, core_arithmetic_eq_lem_44, mul_one]]
        exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl)
      · rw [mul_assoc _ _ (matrixMatrixDef_250 _), e, mul_neg, nonsing_inv_mul_cancel_left _ _ u]
        exact neg_mem (Submodule.subset_span ⟨_, rfl, rfl⟩)
  · change ((D : ℤ) : ℝ) • _ - matrix_linear_exists_lem_20 (matrixMatrixDef_80 (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ * v)) _ ∈ _
    rw [matrix_eq_lem_2440, matrix_linear_eq_lem_12602, show matrixMatrixDef_80 (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ) = kroneckerMap (· * ·) (matrixMatrixDef_80 γ.1)
      (matrixMatrixDef_80 γ⁻¹.1)ᵀ from Matrix.ext fun _ _ => Int.cast_mul _ _, matrix_linear_eq_lem_474, transpose_transpose,
      matrix_linear_eq_lem_13876 h2 γ hw.1, ← smul_mul_assoc, ← mul_smul_comm, ← sub_mul, ← mul_sub, Int.cast_natCast]
    refine matrix_linear_mem_lem_2134 val_lt_lem_128 ?_
    simpa only [smul_sub, sub_add_sub_cancel] using add_mem (Submodule.smul_mem _ (D : ℝ) hw.2)
      (IsTensorLiouvilleLtPred h1 h5 h_step_hyp_48100 h matrix_linear_mem_lem_1776 matrix_linear_mem_lem_616 polynomialRingsDef_754 coreArithmeticDef_584)

theorem combinatorics_graph_exists_lem_96 (h4 : ConvexMeasureNs386) (h_eq_hyp_32 : MatrixLinearNs2856) (h_step_hyp_13094 : ArtinGaloisNs2432) (matrix_linear_ne_zero_lem_38 : MatrixLinearNs790.SubmoduleMatrixCardStruct14) (artin_galois_eq_lem_4184 : IsCoreArithmeticExistsPred248) {c : ℝ} (hc : 0 < c)
    {R₀ : ℕ} (hR : CoreArithmeticNs1418.ContainsSpecialLinear R₀) (hκ : g ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ κ : ℕ, κ ≤ CoreArithmeticNs1418.E 14 R₀ ∧ ∀ (𝔫 : Lie g) τ τ₁ X N₁, CombinatoricsGraphNs10 c τ₁ → ArtinGaloisNs1668 𝔫 τ → 𝔫 ≤ submoduleDef_14 τ → τ₁ ∈ submoduleAbsDef 𝔫 τ → SchemesCurvesNs30 (matrix_linear_le_lem_32 𝔫) X →
      CoreArithmeticNs2664 τ₁ N₁ → ∃ N, CoreArithmeticNs2664 τ N ∧ N ≤ (X + N₁ + 2) ^ κ := by
  obtain ⟨κ, h_le_hyp_11092, H⟩ := artin_galois_eq_lem_4184 g c hc R₀ hR hκ hcR
  obtain ⟨b, h_le_hyp_1686, Z⟩ := matrix_linear_ne_zero_lem_38 (artinGaloisDef_1040 g) _ (hR.E 1) (CoreArithmeticNs1418.card_abs_le_lem_14 hR hκ)
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at h_le_hyp_1686
  refine ⟨(((κ + 2) * b + κ + 2) * b + κ + 2) * κ, CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 13) hR (by have := CoreArithmeticNs1418.up (k := 13) h_le_hyp_1686; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | exact CoreArithmeticNs1418.CoreArithmeticNs580.log_sqrt_eq_lem (by with_reducible assumption) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14),
    fun 𝔫 τ τ₁ X N₁ r n hm hw d ⟨𝔨, ⟨a1, a2⟩, d'⟩ => ?_⟩
  clear h_le_hyp_11092 h_le_hyp_1686 hcR hκ hR
  have n1 := ((h_eq_hyp_32 g 𝔫 τ n).2.1 τ₁ hw).1
  have key : ∀ x ∈ 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule,
      ∀ y ∈ 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule, ∃ a ∈ 𝔫, ∃ b ∈ 𝔨 ⊓ 𝔫.normalizer,
        ∃ b' ∈ 𝔨 ⊓ 𝔫.normalizer, x * y - y * x = a + (b * b' - b' * b) := fun x hx y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
    refine ⟨_, sub_mem (add_mem (𝔫.lie_mem ha ha') ((𝔫.mem_normalizer_iff b).1 hb.2 a' ha'))
      ((𝔫.mem_normalizer_iff b').1 hb'.2 a ha), b, hb, b', hb', ?_⟩
    simp only [Ring.lie_def]
    noncomm_ring
  let 𝔥 : Lie g := { 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule with
    lie_mem' := fun {x y} hx hy => by
      obtain ⟨a, ha, b, hb, b', hb', e⟩ := key x hx y hy
      exact Submodule.mem_sup.2 ⟨a, ha, _, (𝔨 ⊓ 𝔫.normalizer).lie_mem hb hb', e.symm⟩ }
  have ad : ConvexMeasureNs1540 𝔥 τ := ⟨n.1, fun x hx => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    have s1 : _ = _ := n.2.1 a ha
    have s2 : _ = _ := a1.2.1 b hb.1
    rw [PolynomialRingsNs660, transpose_add]
    linear_combination (norm := noncomm_ring) s1 + s2, sub_sub_cancel (artinGaloisDef_132 τ₁) (artinGaloisDef_132 τ) ▸ sub_mem
      (submodule_iff_lem_134 (h_step_hyp_27536 := 𝔥) (fun _ h => Submodule.mem_sup_right h) ((submodule_eq_lem_226 h4 _ _).ge
        ⟨a1.2.2, ((h4 g).2.2.1 𝔫 _).2 n1.2.2⟩))
      (submodule_iff_lem_134 (h_step_hyp_27536 := 𝔥) (fun _ h => Submodule.mem_sup_left h) hw.2)⟩
  have MatrixLinearNs766 : (0 : ℝ) ≤ X := X.cast_nonneg
  have MatrixLinearNs996 : (0 : ℝ) ≤ N₁ := N₁.cast_nonneg
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = X + N₁ + 2 := ⟨_, rfl⟩
  have core_arithmetic_le_lem_5742 : 2 ≤ x := by linarith
  have x1 := one_le_two.trans core_arithmetic_le_lem_5742
  have tensorLiouvilleDef_130 := fun a => pow_nonneg (zero_le_one.trans x1) a
  have mvpolyPolyDef_182 : ∀ {U : Set (AbelianHeightsNs14 g ℚ)} {y : ℝ} {e a a' : ℕ}, MatrixLinearNs790.ConvexMeasurePermNs U ((y + 2) ^ e) → 0 ≤ y →
      (y + 2) ^ e ≤ x ^ a → a ≤ a' → MatrixLinearNs790.ConvexMeasurePermNs U (x ^ a') := fun h h0 h1 h2 =>
    (Z _ (by positivity)).1 _ _ (h1.trans (pow_le_pow_right₀ x1 h2)) h
  have s1 := fun a => mvpolyPolyDef_182 (a' := a + κ) ((H 𝔫 τ₁ n1).1 X r d) MatrixLinearNs766
    (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ a)
  have s2 := mvpolyPolyDef_182 ((H 𝔨 τ₁ ((h_step_hyp_13094 g τ₁).2.1 𝔨 a1).1).1 N₁ r d') MatrixLinearNs996
    (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ ((κ + 2) * b))
  have witt_subspace_eq_lem_2272 := mvpolyPolyDef_182 ((Z _ (tensorLiouvilleDef_130 _)).2.2 𝔫.toSubmodule 𝔫.toSubmodule (s1 0) (s1 0)).2.2 (tensorLiouvilleDef_130 _)
    (up core_arithmetic_le_lem_5742 (tensorLiouvilleDef_130 _) (by rw [zero_add]) b) (Nat.le_add_right _ κ)
  have witt_subspace_eq_lem_3180 := mvpolyPolyDef_182 ((Z _ (tensorLiouvilleDef_130 _)).2.2 𝔨.toSubmodule 𝔫.normalizer.toSubmodule s2 (by
    convert witt_subspace_eq_lem_2272 using 1
    exact Set.ext fun A => 𝔫.mem_normalizer_iff A)).2.1 (tensorLiouvilleDef_130 _) (up core_arithmetic_le_lem_5742 (tensorLiouvilleDef_130 _) le_rfl b)
      (Nat.le_add_right _ κ)
  obtain ⟨N, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (H 𝔥 τ ((h_step_hyp_13094 g τ).2.1 𝔥 ad).1).2 _ (tensorLiouvilleDef_130 _)
    ((Z _ (tensorLiouvilleDef_130 _)).2.2 𝔫.toSubmodule (𝔨 ⊓ 𝔫.normalizer).toSubmodule (s1 _) witt_subspace_eq_lem_3180).1
  refine ⟨N, ⟨𝔥, ⟨ad, fun x hx y hy => ?_⟩, mvpoly_poly_eq_lem_1986⟩, ?_⟩
  · obtain ⟨a, ha, b, hb, b', hb', e⟩ := key x hx y hy
    exact e ▸ add_mem (hm ha) (((h4 g).2.2.2.2 τ₁ hw.1).2 _ (sub_add_cancel (artinGaloisDef_132 τ₁) (artinGaloisDef_132 τ) ▸ add_mem
      (submodule_iff_lem_134 hm hw.2) ((h4 g).2.2.2.2 τ n.1).1.2.2) (a2 b hb.1 b' hb'.1))
  · exact_mod_cast hx ▸ polynomial_rings_eq_lem_4406.trans (up core_arithmetic_le_lem_5742 (tensorLiouvilleDef_130 _) le_rfl κ)

theorem combinatorics_graph_exists_lem_446 (h2 : ArtinGaloisNs94) (h4 : ConvexMeasureNs386) (h_eq_hyp_32 : MatrixLinearNs2856) (h_step_hyp_13094 : ArtinGaloisNs2432) (h12 : PolynomialRingsNs2336) (matrix_linear_ne_zero_lem_38 : MatrixLinearNs790.SubmoduleMatrixCardStruct14) (artin_galois_eq_lem_10278 : ArtinGaloisNs678)
    (artin_galois_eq_lem_4184 : IsCoreArithmeticExistsPred248) {c : ℝ} (hc : 0 < c) (R : ∀ τ ∈ absDef_314 g, ∃ γ : IsMultiplicativeSpectrumPoint g, CombinatoricsGraphNs10 c (arithmeticAction γ.1 τ))
    {R₀ : ℕ} (hR : CoreArithmeticNs1418.ContainsSpecialLinear R₀) (hκ : g ≤ R₀) (hcR : c⁻¹ ≤ R₀) : ∃ κ : ℕ, κ ≤ CoreArithmeticNs1418.E 14 R₀ ∧
    ∀ (𝔫 : Lie g) τ τ₁ X N₁, ArtinGaloisNs1668 𝔫 τ → 𝔫 ≤ submoduleDef_14 τ → τ₁ ∈ submoduleAbsDef 𝔫 τ → SchemesCurvesNs30 (matrix_linear_le_lem_32 𝔫) X →
      CoreArithmeticNs2664 τ₁ N₁ → ∃ N, CoreArithmeticNs2664 τ N ∧ N ≤ (X + N₁ + 2) ^ κ := by
  obtain ⟨κ, β, H⟩ := combinatorics_graph_exists_lem_96 (g := g) h4 h_eq_hyp_32 h_step_hyp_13094 matrix_linear_ne_zero_lem_38 artin_galois_eq_lem_4184 hc hR hκ hcR
  refine ⟨κ, β, fun 𝔫 τ τ₁ X N₁ n hm hw d x => ?_⟩
  obtain ⟨γ, r⟩ := R τ₁ hw.1
  have s := ((h2 g).2.1 γ).1
  obtain ⟨a1, a0, a2⟩ := h12 g _ s
  obtain ⟨𝔩, val_lt_lem_128⟩ := a1 𝔫
  obtain ⟨-, a3, polynomial_rings_le_lem_1128⟩ := a2 _ _ val_lt_lem_128
  obtain ⟨polynomial_rings_le_lem_1056, -, -, polynomial_rings_exists_lem_148, -⟩ := polynomial_rings_le_lem_1128 τ n.1
  have u : IsUnit (combinatoricsGraphDef_32 γ.1).det := SymplecticGroup.symplectic_det s
  obtain ⟨N, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := H 𝔩 _ _ X N₁ r (polynomial_rings_le_lem_1056 n) (fun A hA => by
    have e : combinatoricsGraphDef_32 γ.1 * ((combinatoricsGraphDef_32 γ.1)⁻¹ * (A * combinatoricsGraphDef_32 γ.1)) * (combinatoricsGraphDef_32 γ.1)⁻¹ = A := by
      rw [mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv_cancel_right _ _ u]
    exact e ▸ ((a0 τ n.1).1 _).1 (hm ((val_lt_lem_128 _).2 (e.symm ▸ hA)))) (polynomial_rings_exists_lem_148.subset ⟨τ₁, hw, ((h2 g).1 _ _).symm⟩)
    (a3 γ rfl X d) ((artin_galois_eq_lem_10278 g γ τ₁).1 N₁ x)
  have := (artin_galois_eq_lem_10278 g γ⁻¹ _).1 N mvpoly_poly_eq_lem_1986
  rw [(h2 g).1, ← (((h2 g).2.2.2 _ s).2 τ n.1).2.2 _ ((h2 g).2.1 γ⁻¹).1, ← matrix_eq_lem_772, core_arithmetic_eq_lem_44, matrix_eq_lem_1702,
    ((h2 g).2.2.1 τ).1] at this
  exact ⟨N, this, polynomial_rings_eq_lem_4406⟩

theorem combinatorics_graph_eq_lem_3276 (h4 : ConvexMeasureNs386) (h_step_hyp_13094 : ArtinGaloisNs2432) (d1 : IsArtinGaloisMemPred32) (matrix_linear_ne_zero_lem_38 : MatrixLinearNs790.SubmoduleMatrixCardStruct14) (artin_galois_eq_lem_4184 : IsCoreArithmeticExistsPred248) (matrix_linear_eq_lem_266 : CombinatoricsGraphNs1000) : IsCoreArithmeticExistsPred64 :=
    fun g c hc R₀ hR hκ hcR => by
  obtain ⟨κ, h_le_hyp_11092, H⟩ := artin_galois_eq_lem_4184 g c hc R₀ hR hκ hcR
  obtain ⟨b, h_le_hyp_1686, Z⟩ := matrix_linear_ne_zero_lem_38 (artinGaloisDef_1040 g) _ (hR.E 1) (CoreArithmeticNs1418.card_abs_le_lem_14 hR hκ)
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at h_le_hyp_1686
  obtain ⟨-, ⟨𝔰, s1, -⟩, -, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := h4 g
  refine ⟨(((b + 1 + 2) * b + b + 2) * b + κ + 2) * κ, CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 13) hR (by have := CoreArithmeticNs1418.up (k := 13) h_le_hyp_1686; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | exact CoreArithmeticNs1418.CoreArithmeticNs580.log_sqrt_eq_lem (by with_reducible assumption) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14),
    fun 𝔩 τ N X r h d hX matrix_linear_le_lem_2338 => ?_⟩
  clear h_le_hyp_11092 h_le_hyp_1686 hcR hκ hR
  obtain ⟨𝔢, e1, -⟩ := witt_subspace_eq_lem_2272 (matrix_linear_le_lem_32 (submoduleDef_14 τ))
  obtain ⟨𝔷, matrix_linear_mem_lem_1776, -⟩ := witt_subspace_eq_lem_2272 (matrix_linear_le_lem_32 𝔢)
  obtain ⟨m1, -⟩ := witt_subspace_eq_lem_3180 τ r.1
  have e2 : ∀ A, A ∈ 𝔢 ↔ artinGaloisDef_132 τ * toR A = toR A * artinGaloisDef_132 τ := fun A => (e1 A).trans
    ⟨fun h => (matrix_linear_eq_lem_8956 (fun B hB => by rw [← matrix_eq_lem_766, h B hB, matrix_eq_lem_766]) m1.2.2).symm,
      fun h B hB => (matrix_linear_eq_lem_1962 h4 r.1 h hB).symm⟩
  have key : ∀ x ∈ 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule,
      ∀ y ∈ 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule, x * y - y * x ∈ 𝔩 := fun x hx y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
    rw [show (a + b) * (a' + b') - (a' + b') * (a + b) = a * a' - a' * a by
      linear_combination (norm := noncomm_ring) (e1 b).1 hb.2.1 a' (h.2.1 ha') -
        (e1 b').1 hb'.2.1 a (h.2.1 ha) + (matrix_linear_mem_lem_1776 b).1 hb.2.2 b' hb'.2.1]
    exact 𝔩.lie_mem ha ha'
  let 𝔥 : Lie g := { 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule with
    lie_mem' := fun {x y} hx hy => Submodule.mem_sup_left (key x hx y hy) }
  have ad : ConvexMeasureNs1540 𝔥 τ := ⟨r.1, fun x hx => (s1 x).1 (sup_le (a := 𝔩.toSubmodule)
    (b := (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule) (c := 𝔰.toSubmodule) (fun A hA => (s1 A).2 (h.1.1.2.1 A hA)) (fun A hA => hA.1) hx), submodule_iff_lem_134 (h_step_hyp_27536 := 𝔥) (fun A hA => by
      obtain ⟨B, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (matrix_linear_eq_lem_266 g τ r.1).2.2.2.1 𝔩 h A hA
      have := sub_mem hA (h.2.1 mvpoly_poly_eq_lem_1986)
      exact Submodule.mem_sup.2 ⟨B, mvpoly_poly_eq_lem_1986, A - B, ⟨(s1 _).2 (m1.2.1 _ this), (e2 _).2 polynomial_rings_eq_lem_4406, (matrix_linear_mem_lem_1776 _).2
        fun C hC => ((e1 C).1 hC _ this).symm⟩, add_sub_cancel _ _⟩) m1.2.2⟩
  have MatrixLinearNs766 := N.cast_nonneg.trans hX
  have core_arithmetic_le_lem_5742 : 2 ≤ X + 2 := by linarith
  have x1 := one_le_two.trans core_arithmetic_le_lem_5742
  have tensorLiouvilleDef_130 := fun a => pow_nonneg (zero_le_one.trans x1) a
  have mvpolyPolyDef_182 : ∀ {U : Set (AbelianHeightsNs14 g ℚ)} {y : ℝ} {a a' : ℕ}, MatrixLinearNs790.ConvexMeasurePermNs U y → 0 ≤ y →
      y ≤ (X + 2) ^ a → a ≤ a' → MatrixLinearNs790.ConvexMeasurePermNs U ((X + 2) ^ a') := fun h h0 h1 h2 =>
    (Z _ h0).1 _ _ (h1.trans (pow_le_pow_right₀ x1 h2)) h
  replace matrix_linear_le_lem_2338 : MatrixLinearNs790.ConvexMeasurePermNs (matrix_linear_le_lem_32 𝔢) X := by
    convert matrix_linear_le_lem_2338 using 1
    refine Set.ext fun A => (e2 A).trans ?_
    change _ ↔ -artinGaloisDef_132 τ * toR A = toR A * -artinGaloisDef_132 τ
    rw [neg_mul, mul_neg, neg_inj]
  have t1 : MatrixLinearNs790.ConvexMeasurePermNs (matrix_linear_le_lem_32 𝔷) ((X + 2) ^ b) := by
    convert ((Z X MatrixLinearNs766).2.2 𝔢.toSubmodule ⊥ matrix_linear_le_lem_2338 fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
    exact Set.ext fun A => (matrix_linear_mem_lem_1776 A).trans (forall₂_congr fun B _ => sub_eq_zero.symm)
  have t2 : MatrixLinearNs790.ConvexMeasurePermNs (matrix_linear_le_lem_32 𝔰) ((X + 2) ^ b) := by
    convert (Z X MatrixLinearNs766).2.1 _ (d1 g).1 using 1
    refine Set.ext fun A => (s1 A).trans ?_
    change _ ↔ Aᵀ * combinatoricsGraphDef_32 _ + combinatoricsGraphDef_32 _ * A = 0
    rw [← zero_sub, matrix_linear_eq_lem_9496, abs_lt_lem_476, show combinatoricsGraphDef_32 (0 : AbelianHeightsNs14 g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
      zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, PolynomialRingsNs660]
  have matrix_linear_le_lem_2088 := mvpolyPolyDef_182 ((Z _ (tensorLiouvilleDef_130 _)).2.2 𝔢.toSubmodule 𝔷.toSubmodule (mvpolyPolyDef_182 (a := 1) matrix_linear_le_lem_2338 MatrixLinearNs766 (by linarith)
    (Nat.le_add_left 1 b)) (mvpolyPolyDef_182 t1 (tensorLiouvilleDef_130 _) le_rfl b.le_succ)).2.1 (by positivity) (up core_arithmetic_le_lem_5742 (tensorLiouvilleDef_130 _) le_rfl b)
    (Nat.le_add_right _ b)
  have matrix_linear_lt_lem_352 := mvpolyPolyDef_182 ((Z _ (tensorLiouvilleDef_130 _)).2.2 𝔰.toSubmodule (𝔢 ⊓ 𝔷).toSubmodule (mvpolyPolyDef_182 t2 (tensorLiouvilleDef_130 _) le_rfl
    (Nat.le_add_left b _)) matrix_linear_le_lem_2088).2.1 (by positivity) (up core_arithmetic_le_lem_5742 (tensorLiouvilleDef_130 _) le_rfl b) (Nat.le_add_right _ κ)
  obtain ⟨N', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (H 𝔥 τ ((h_step_hyp_13094 g τ).2.1 𝔥 ad).1).2 _ (tensorLiouvilleDef_130 _) ((Z _ (tensorLiouvilleDef_130 _)).2.2 𝔩.toSubmodule
    (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule (mvpolyPolyDef_182 ((H 𝔩 τ h.1.1).1 N r d) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ _)) matrix_linear_lt_lem_352).1
  exact ⟨N', ⟨𝔥, ⟨ad, fun x hx y hy => h.2.1 (key x hx y hy)⟩, mvpoly_poly_eq_lem_1986⟩, polynomial_rings_eq_lem_4406.trans (up core_arithmetic_le_lem_5742 (tensorLiouvilleDef_130 _) le_rfl κ)⟩

theorem combinatorics_graph_lt_lem_716 (h2 : ArtinGaloisNs94) (d1 : IsArtinGaloisMemPred32) (f1 : MatrixLinearNs790.PolynomialRingsNs1186) : IsFinrankCardExistsPred16 := fun g M c 𝒯 b hM R₀ hR h_le_hyp_11092 h_le_hyp_1686 => by
  classical
  have SchemesCurvesNs582 : 0 < 8 * M ^ 2 := by positivity
  let F := (Finset.univ : Finset (MatrixLinearNs1568 g M → MatrixLinearNs1568 g M)) ×ˢ
    Fintype.piFinset fun _ : MatrixLinearNs1568 g M => Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ)
  have h_card_le_hyp_254 : F.card ≤ (M ^ (2 * g)) ^ M ^ (2 * g) * (8 * M ^ 2) ^ M ^ (2 * g) := by
    simp only [F, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_piFinset, Finset.prod_const,
      Fintype.card_fin, Fintype.card_sum, ← two_mul]
    gcongr
    rw [Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  refine ⟨F.card, h_card_le_hyp_254.trans (CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 hR (by repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | exact CoreArithmeticNs1418.CoreArithmeticNs580.log_sqrt_eq_lem (by with_reducible assumption) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14)), fun τ k S hk hζ H => ?_⟩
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
      have k : ∀ c, σ (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c) = κ / s * (ξ c / ζ (f c) * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ') (π (f c))) := fun c => by
        have := v M _ (by positivity) dvd_rfl fun i => (c i : ℕ)
        have z0 : ζ (f c) ≠ 0 := fun h => by simpa [h, hM.ne'] using matrix_linear_mem_lem_1776 (f c)
        rw [core_arithmetic_le_lem_5742] at this
        rw [s2, show σ (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c) = _ from this]
        field_simp
      refine Finset.mem_image.2 ⟨((fun c => π (f c), fun c => ξ c / ζ (f c)), arithmeticAction γ.1 τ'),
        Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 fun c =>
          (Polynomial.mem_nthRootsFinset SchemesCurvesNs582 _).2 (by rw [div_pow, x1, matrix_linear_mem_lem_1776, div_one])⟩, hS⟩,
        funext fun p => ?_⟩
      rw [artin_galois_eq_lem_56, map_div₀, k, k, mul_div_mul_left _ _ (div_ne_zero h_ne_zero_hyp_520 s0)]
  exact ⟨k₁, ⟨m.src, a1, a2 hζ, fun c₀ c => polynomial_rings_le_lem_1128 (c₀, c)⟩, a3.trans (Nat.mul_le_mul_left _
    (Finset.card_image_le.trans (Finset.card_product _ _).le))⟩

end MatrixLinearNs2372.MatrixLinearNs1854.T
