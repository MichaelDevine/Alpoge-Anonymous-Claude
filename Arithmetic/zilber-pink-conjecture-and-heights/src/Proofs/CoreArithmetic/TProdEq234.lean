import Proofs.CombinatoricsGraph.TNormLe1096
import Proofs.LinearRecurrence.TSumProdEq
import Proofs.MatrixLinear.MatrixLinearNs1270Matrix2
import Proofs.MatrixLinear.TMatrixEq766

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.T
open Matrix Complex MatrixLinearNs2372
open MatrixLinearNs2372.CoreArithmeticNs4000 hiding polynomial_rings_eq_of_matrix_lem_166 artin_galois_iff_lem_86 submoduleDef_248
open W (CombinatoricsGraphNs186 CoreArithmeticNs86)
open W.MatrixLinearNs852 MatrixLinearNs1270
open Polynomial (aeval)
variable {g G r : ℕ} {τ τ' : ArtinGaloisNs1088 g} (ε : Fin G ≃ Fin g × Fin r)

theorem prod_eq_lem_234 (hτ : τ ∈ absDef_314 g) (y : artinGaloisDef_1040 G → ℂ) : artinGaloisDef_1422 (matrixDef_2 ε ℂ τ) y = ∏ k, artinGaloisDef_1422 τ (core_arithmetic_eq_lem_154 (complexAnalyticDef_42 ε) y k) := by
  let e : (Fin G → ℤ) ≃ (Fin r → Fin g → ℤ) := ⟨core_arithmetic_eq_lem_154 ε, fun n i => n (ε i).2 (ε i).1, fun n => by ext; simp [core_arithmetic_eq_lem_154],
    fun n => by ext; simp [core_arithmetic_eq_lem_154]⟩
  simp only [artinGaloisDef_1422]
  rw [← (sum_prod_eq_of_norm_lem_12 _ fun k => diff_norm_eq_lem_6 hτ (core_arithmetic_eq_lem_154 (complexAnalyticDef_42 ε) y k)).2, ← e.tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [term, ← matrix_sum_prod_eq_lem, matrix_sum_eq_lem_114 ε, sum_eq_of_matrix_lem_308, Finset.sum_add_distrib, Finset.sum_div]
  rfl
theorem matrix_prod_eq_lem_6 (hτ : τ ∈ absDef_314 g) (M : ℕ) (c : MatrixLinearNs1568 G M) : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (matrixDef_2 ε ℂ τ) c = ∏ k, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ (core_arithmetic_eq_lem_154 (complexAnalyticDef_42 ε) c k) := by
  simp only [matrix_linear_eq_zero_of_mvpoly_poly_lem_124, sum_eq_lem_1106, prod_eq_lem_234 ε hτ]
  rfl
theorem core_arithmetic_eq_of_matrix_lem_56 {ι κ μ R : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] [CommRing R]
    (e : μ ≃ ι × κ) (A : Matrix ι ι R) : matrixDef_2 e R A = matrixLinearDef_486 e R (diagonal fun _ => A) := by
  ext i j
  rw [matrix_eq_zero_lem_184, matrix_eq_lem_1482, diagonal_apply]
  split_ifs <;> rfl
theorem det_eq_lem_58 (A : ArtinGaloisNs1088 g) : (matrixDef_2 ε ℂ A).det = A.det ^ r := by
  rw [matrix_eq_lem_1230, det_submatrix_equiv_self, det_kronecker]
  simp

def idealSumDef (τ : ArtinGaloisNs1088 g) : AbelianHeightsNs14 g ℂ := fromBlocks 0 τ 0 1
theorem matrix_eq_lem_1412 {X : AbelianHeightsNs14 g ℂ} {W : ArtinGaloisNs1088 g} (h : X * matrixDef_106 τ = matrixDef_106 τ' * W) : X * idealSumDef τ = idealSumDef τ' * fromBlocks 0 0 0 W := by
  rw [idealSumDef, ← fromCols_fromRows_eq_fromBlocks, mul_fromCols, ← matrixDef_106, h, matrixDef_106, fromRows_mul, fromRows_zero, Matrix.mul_zero,
    ← fromRows_zero, fromCols_fromRows_eq_fromBlocks, idealSumDef, fromBlocks_multiply]
  simp
theorem core_arithmetic_eq_lem_16092 {X Y : AbelianHeightsNs14 g ℂ} (h : X * idealSumDef τ = idealSumDef τ' * Y) : X * matrixDef_106 τ = matrixDef_106 τ' * Y.toBlocks₂₂ := by
  rw [idealSumDef, ← fromCols_fromRows_eq_fromBlocks, mul_fromCols, ← matrixDef_106, ← fromBlocks_toBlocks Y, idealSumDef, fromBlocks_multiply,
    ← fromCols_fromRows_eq_fromBlocks, fromCols_ext_iff] at h
  rw [h.2, matrixDef_106, fromRows_mul]
  simp
theorem core_arithmetic_eq_lem_20476 (τ : ArtinGaloisNs1088 g) : matrixDef_2 (complexAnalyticDef_42 ε) ℂ (idealSumDef τ) = idealSumDef (matrixDef_2 ε ℂ τ) := by rw [idealSumDef, matrix_linear_eq_of_matrix_lem_1422, map_zero, map_one, idealSumDef]
theorem core_arithmetic_eq_lem_4354 {X : AbelianHeightsNs14 g ℂ} {W : ArtinGaloisNs1088 g} (h : X * matrixDef_106 τ = matrixDef_106 τ' * W) :
    matrixDef_2 (complexAnalyticDef_42 ε) ℂ X * matrixDef_106 (matrixDef_2 ε ℂ τ) = matrixDef_106 (matrixDef_2 ε ℂ τ') * matrixDef_2 ε ℂ W := by
  have := congrArg (matrixDef_2 (complexAnalyticDef_42 ε) ℂ) (matrix_eq_lem_1412 h)
  rw [map_mul, map_mul, core_arithmetic_eq_lem_20476, core_arithmetic_eq_lem_20476, matrix_linear_eq_of_matrix_lem_1422] at this
  exact core_arithmetic_eq_lem_16092 this
theorem det_ne_zero_lem_96 {W W' : ArtinGaloisNs1088 g} (h : matrixDef_106 τ * W = matrixDef_106 τ * W') : W = W' := by
  simpa [matrixDef_106, fromRows_mul] using congrArg toRows₂ h
theorem core_arithmetic_eq_lem_24658 {α : AbelianHeightsNs14 g ℚ} {Δ : ArtinGaloisNs1088 g} (h : polynomial_rings_eq_of_matrix_lem_166 α * matrixDef_106 τ = matrixDef_106 τ' * Δ) (h0 : Δ.det ≠ 0) :
    artinGaloisDef_1512 α τ = τ' ∧ (polynomial_rings_eq_of_matrix_lem_166 α).toBlocks₂₁ * τ + (polynomial_rings_eq_of_matrix_lem_166 α).toBlocks₂₂ = Δ := by
  rw [← fromBlocks_toBlocks (polynomial_rings_eq_of_matrix_lem_166 α), matrixDef_106, matrixDef_106, fromBlocks_mul_fromRows, fromRows_mul, fromRows_ext_iff, Matrix.mul_one,
    Matrix.mul_one, Matrix.one_mul] at h
  refine ⟨?_, h.2⟩
  change ((polynomial_rings_eq_of_matrix_lem_166 α).toBlocks₁₁ * τ + (polynomial_rings_eq_of_matrix_lem_166 α).toBlocks₁₂) * ((polynomial_rings_eq_of_matrix_lem_166 α).toBlocks₂₁ * τ + (polynomial_rings_eq_of_matrix_lem_166 α).toBlocks₂₂)⁻¹ = _
  rw [h.1, h.2, mul_nonsing_inv_cancel_right _ _ h0.isUnit]
theorem core_arithmetic_eq_lem_16664 (h : τ.IsSymm) (h' : τ'.IsSymm) {X : AbelianHeightsNs14 g ℂ} {Λ : ArtinGaloisNs1088 g} (e : matrixDef_792 τ' * X = Λ * matrixDef_792 τ) :
    -(J (Fin g) ℂ * Xᵀ * J (Fin g) ℂ) * matrixDef_106 τ' = matrixDef_106 τ * Λᵀ ∧ ∃ W : ArtinGaloisNs1088 g, X * matrixDef_106 τ = matrixDef_106 τ' * W := by
  have k : ∀ σ : ArtinGaloisNs1088 g, σ.IsSymm → J (Fin g) ℂ * (matrixDef_792 σ)ᵀ = matrixDef_106 σ := fun σ h => by
    rw [matrixDef_792, transpose_fromCols, J, fromBlocks_mul_fromRows, matrixDef_106, transpose_neg, h.eq]
    simp
  refine ⟨?_, (X * matrixDef_106 τ).toRows₂, ?_⟩
  · rw [← k _ h', ← Matrix.mul_assoc, neg_mul, mul_assoc, J_squared, mul_neg, neg_neg, mul_one, Matrix.mul_assoc,
      ← transpose_mul, e, transpose_mul, ← Matrix.mul_assoc, k _ h]
  · have : matrixDef_792 τ' * (X * matrixDef_106 τ) = 0 := by
      rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, matrixDef_792, matrixDef_106, fromCols_mul_fromRows]
      simp
    generalize X * matrixDef_106 τ = Y at this ⊢
    rw [← fromRows_toRows Y, matrixDef_792, fromCols_mul_fromRows, Matrix.one_mul, neg_mul, add_neg_eq_zero] at this
    refine Eq.trans ?_ (fromRows_mul _ _ _).symm
    rw [Matrix.one_mul, ← this, fromRows_toRows]

theorem matrix_linear_prop_of_matrix_lem (F F' : AbelianHeightsNs14 g ℤ) (hF : F' = -(J (Fin g) ℤ * Fᵀ * J (Fin g) ℤ)) (d0 : F'.det ≠ 0) {Λ W : ArtinGaloisNs1088 g}
    (h1 : CoreArithmeticNs4000.polynomial_rings_eq_of_matrix_lem_166 F' * matrixDef_106 τ' = matrixDef_106 τ * Λ) (h2 : CoreArithmeticNs4000.polynomial_rings_eq_of_matrix_lem_166 F * matrixDef_106 τ = matrixDef_106 τ' * W) (h3 : (Λ * W).det ≠ 0)
    (T : CoreArithmeticNs1920 r (Polynomial ℤ)) {q : ℕ} (hq : 0 < q) (t1 : Tᵀ = T) (t2 : (T * T).map (aeval (F' * F)) = diagonal fun _ => q ^ 2 • (F' * F)) :
    ∃ α ∈ symplecticGroup (Fin G) ℚ, (∀ i j, (α i j).den ∣ q * F'.det.natAbs) ∧ artinGaloisDef_1512 α (matrixDef_2 ε ℂ τ) = matrixDef_2 ε ℂ τ' ∧
      (Λ.det ^ r * ((polynomial_rings_eq_of_matrix_lem_166 α).toBlocks₂₁ * matrixDef_2 ε ℂ τ + (polynomial_rings_eq_of_matrix_lem_166 α).toBlocks₂₂).det) ^ 2 = (Λ * W).det ^ r := by
  have mvpoly_poly_eq_lem_1986 : CoreArithmeticNs4000.polynomial_rings_eq_of_matrix_lem_166 (F' * F) * matrixDef_106 τ = matrixDef_106 τ * (Λ * W) := by
    rw [map_mul, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc]
  have f1 : F * J (Fin g) ℤ = J (Fin g) ℤ * F'ᵀ := by
    simp only [hF, transpose_neg, transpose_mul, J_transpose, transpose_transpose, mul_neg, neg_mul, neg_neg, ← mul_assoc,
      J_squared, one_mul]
  have polynomial_rings_eq_lem_4406 : F' * F * J (Fin g) ℤ = J (Fin g) ℤ * (F' * F)ᵀ := by
    rw [transpose_mul, mul_assoc, f1, ← mul_assoc, ← mul_assoc, hF, neg_mul, mul_assoc _ (J _ _), J_squared, mul_neg, neg_neg,
      mul_one]
  obtain ⟨U, hU⟩ : ∃ U, U = matrixLinearDef_486 (complexAnalyticDef_42 ε) ℤ (T.map (aeval (F' * F))) := ⟨_, rfl⟩
  have u1 : U * U = (q : ℤ) ^ 2 • matrixDef_2 (complexAnalyticDef_42 ε) ℤ (F' * F) := by
    rw [hU, ← map_mul, ← Matrix.map_mul, t2, ← core_arithmetic_eq_of_matrix_lem_56, ← map_smul, ← Nat.cast_pow, natCast_zsmul]
  have core_arithmetic_eq_lem_20322 : J (Fin G) ℤ * Uᵀ = U * J (Fin G) ℤ := by
    have : Uᵀ = matrixLinearDef_486 (complexAnalyticDef_42 ε) ℤ (T.map (aeval (F' * F)ᵀ)) := by
      ext i j
      rw [hU, transpose_apply, matrix_eq_lem_1482, matrix_eq_lem_1482, map_apply, map_apply, ← inj_eq_lem_84, transpose_apply, ← transpose_apply T, t1]
    rw [this, hU, ← matrix_linear_mem_lem_1696 ε, core_arithmetic_eq_of_matrix_lem_56, ← map_mul, ← map_mul]
    congr 1
    ext1 k l
    rw [diagonal_mul, mul_diagonal, map_apply, map_apply, mvpoly_poly_eq_lem_416 polynomial_rings_eq_lem_4406]
  obtain ⟨Y, wittMvpolyPolyDef_84⟩ : ∃ Y : ArtinGaloisNs1088 G, CoreArithmeticNs4000.polynomial_rings_eq_of_matrix_lem_166 U * matrixDef_106 (matrixDef_2 ε ℂ τ) = matrixDef_106 (matrixDef_2 ε ℂ τ) * Y := by
    refine ⟨_, core_arithmetic_eq_lem_16092 (Y := matrixLinearDef_486 (complexAnalyticDef_42 ε) ℂ (T.map (aeval (fromBlocks 0 0 0 (Λ * W))))) ?_⟩
    have : CoreArithmeticNs4000.polynomial_rings_eq_of_matrix_lem_166 U = matrixLinearDef_486 (complexAnalyticDef_42 ε) ℂ (T.map (aeval (CoreArithmeticNs4000.polynomial_rings_eq_of_matrix_lem_166 (F' * F)))) := by
      ext i j
      rw [hU, CoreArithmeticNs4000.matrix_eq_lem_2764, matrix_eq_lem_1482, matrix_eq_lem_1482, map_apply, map_apply, ← CoreArithmeticNs4000.matrix_eq_lem_2764, artin_galois_eq_lem_5788]
    rw [this, ← core_arithmetic_eq_lem_20476, core_arithmetic_eq_of_matrix_lem_56, ← map_mul, ← map_mul]
    congr 1
    ext1 k l
    rw [diagonal_mul, mul_diagonal, map_apply, map_apply, mvpoly_poly_eq_lem_416 (matrix_eq_lem_1412 mvpoly_poly_eq_lem_1986)]
  have u4 : Y * Y = (q : ℂ) ^ 2 • matrixDef_2 ε ℂ (Λ * W) := det_ne_zero_lem_96 (τ := matrixDef_2 ε ℂ τ) (by
    rw [← Matrix.mul_assoc, ← wittMvpolyPolyDef_84, Matrix.mul_assoc, ← wittMvpolyPolyDef_84, ← Matrix.mul_assoc, ← map_mul, u1, CoreArithmeticNs4000.matrix_eq_lem_2880, matrix_eq_lem_1358, Matrix.smul_mul,
      core_arithmetic_eq_lem_4354 ε mvpoly_poly_eq_lem_1986, Matrix.mul_smul]
    norm_cast)
  have q0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have d1 : (F'.det : ℂ) ≠ 0 := by exact_mod_cast d0
  have convexMeasureDef_642 : (matrixDef_2 ε ℂ Λ).det ≠ 0 := by rw [det_eq_lem_58]; exact pow_ne_zero _ (left_ne_zero_of_mul (det_mul Λ W ▸ h3))
  have e1 : (Λ.det ^ r * ((q : ℂ)⁻¹ • ((matrixDef_2 ε ℂ Λ)⁻¹ * Y)).det) ^ 2 = (Λ * W).det ^ r := by
    rw [← det_eq_lem_58 ε, ← det_mul, mul_smul_comm, mul_nonsing_inv_cancel_left _ _ convexMeasureDef_642.isUnit, sq, ← det_mul, smul_mul_smul_comm, u4,
      smul_smul, ← det_eq_lem_58 ε]
    congr 1
    convert one_smul ℂ _
    field_simp
  obtain ⟨a1, a2⟩ := core_arithmetic_eq_lem_24658 (α := ((q * F'.det : ℤ) : ℚ)⁻¹ • combinatoricsGraphDef_32 (matrixDef_2 (complexAnalyticDef_42 ε) ℤ F'.adjugate * U)) (τ := matrixDef_2 ε ℂ τ)
    (τ' := matrixDef_2 ε ℂ τ') (Δ := (q : ℂ)⁻¹ • ((matrixDef_2 ε ℂ Λ)⁻¹ * Y)) (by
      rw [matrix_eq_lem_2880, combinatorics_graph_exists_lem_160, map_mul, Matrix.smul_mul, Matrix.mul_assoc, wittMvpolyPolyDef_84, ← mul_nonsing_inv_cancel_left _ Y convexMeasureDef_642.isUnit,
        ← Matrix.mul_assoc (matrixDef_106 _), ← core_arithmetic_eq_lem_4354 ε h1, ← matrix_eq_lem_1358, ← Matrix.mul_assoc, ← Matrix.mul_assoc (CoreArithmeticNs4000.polynomial_rings_eq_of_matrix_lem_166 _), ← map_mul, ← map_mul,
        adjugate_mul, map_smul, map_one, CoreArithmeticNs4000.matrix_eq_lem_2880, map_one, nonsing_inv_mul_cancel_left _ _ convexMeasureDef_642.isUnit, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, smul_smul]
      congr 1
      generalize F'.det = d at d1
      push_cast
      field_simp) (fun h0 => pow_ne_zero r h3 (by rw [← e1, h0]; simp))
  refine ⟨_, SymplecticGroup.mem_iff.2 ?_, fun i j => ?_, a1, a2 ▸ e1⟩
  · have : matrixDef_2 (complexAnalyticDef_42 ε) ℤ F'.adjugate * U * J (Fin G) ℤ * (matrixDef_2 (complexAnalyticDef_42 ε) ℤ F'.adjugate * U)ᵀ = (q * F'.det : ℤ) ^ 2 • J (Fin G) ℤ := by
      rw [transpose_mul, ← mul_assoc, mul_assoc _ _ Uᵀ, core_arithmetic_eq_lem_20322, ← mul_assoc, mul_assoc _ U U, u1, ← matrix_linear_mem_lem_1696 ε, matrix_card_eq_lem_4, ← map_smul, ← map_mul,
        ← map_mul, ← map_mul, ← map_smul, mul_smul_comm, ← mul_assoc, adjugate_mul, smul_mul_assoc, smul_mul_assoc,
        smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, one_mul, f1, mul_assoc, ← transpose_mul, adjugate_mul, transpose_smul,
        transpose_one, mul_smul_comm, mul_one, smul_smul, smul_smul]
      congr 2
      ring
    have n0 : ((q * F'.det : ℤ) : ℚ) ≠ 0 := by exact_mod_cast mul_ne_zero (Int.natCast_ne_zero.2 hq.ne') d0
    rw [transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← abs_lt_lem_476, ← core_arithmetic_eq_lem_12340, ← matrix_eq_lem_772, ← matrix_eq_lem_772, this, matrix_eq_lem_1510,
      smul_smul, smul_smul, Int.cast_pow]
    convert one_smul ℚ _
    field_simp
  · rw [Matrix.smul_apply, combinatoricsGraphDef_32, map_apply, smul_eq_mul, ← div_eq_inv_mul, Rat.intCast_div_eq_divInt]
    simpa [Int.natAbs_mul] using Int.natCast_dvd.1 (Rat.den_dvd _ (q * F'.det))

theorem prime_spectrum_ideal_norm_ideal_le_lem_2 : IsMatrixLinearEqPred1750 := fun mvpolyPolyDef_720 cf g => by
  obtain ⟨c₀, r, abelianHeightsDef_526, cf⟩ := cf (g + g)
  obtain ⟨M₀, m0, mvpolyPolyDef_720⟩ := mvpolyPolyDef_720 (g * r)
  refine ⟨M₀, m0, fun M hM hd => ?_⟩
  obtain ⟨c₁, mvpolyPolyDef_720⟩ := mvpolyPolyDef_720 M hM hd
  refine ⟨g * r + 1 + ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁ + 3), fun τ hτ τ' hτ' φ N B Λ hB ⟨schemesCurvesDef_408, ⟨q₀, q0, h_step_hyp_17726, hq⟩, convexMeasureDef_652, val_fld_1126⟩ hΛ
    ⟨n0, s, s0, hs⟩ => ?_⟩
  let ε : Fin (g * r) ≃ Fin g × Fin r := finProdFinEquiv.symm
  obtain ⟨F, hF : combinatoricsGraphDef_32 F = _⟩ := clear hq
  obtain ⟨F', hF'⟩ : ∃ F', F' = -(J (Fin g) ℤ * Fᵀ * J (Fin g) ℤ) := ⟨_, rfl⟩
  obtain ⟨h1, W, h2⟩ := core_arithmetic_eq_lem_16664 hτ.1 hτ'.1 (X := CoreArithmeticNs4000.polynomial_rings_eq_of_matrix_lem_166 F) (Λ := (q₀ : ℂ) • Λ) (by
    rw [← combinatorics_graph_exists_lem_160, hF, matrix_eq_lem_2880, Matrix.mul_smul, hΛ, Matrix.smul_mul, Rat.cast_natCast])
  rw [← Matrix.map_J _ (Int.castRingHom ℂ)] at h1
  replace h1 : CoreArithmeticNs4000.polynomial_rings_eq_of_matrix_lem_166 F' * matrixDef_106 τ' = matrixDef_106 τ * ((q₀ : ℂ) • Λ)ᵀ := by rw [hF', map_neg, map_mul, map_mul]; exact h1
  have sp : ∀ x ∈ spectrum ℂ ((F' * F).map (Int.cast : ℤ → ℂ)), x.im = 0 ∧ 0 < x.re ∧ x.re ≤ (N ^ 3 : ℕ) := fun x hx => by
    obtain ⟨-, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, -⟩ := (matrix_linear_eq_lem_7998 g).1 τ hτ
    obtain ⟨-, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, -⟩ := (matrix_linear_eq_lem_7998 g).1 τ' hτ'
    have c1 : CoreArithmeticNs4000.artin_galois_iff_lem_86 F * artinGaloisDef_132 τ = artinGaloisDef_132 τ' * CoreArithmeticNs4000.artin_galois_iff_lem_86 F := by rw [← matrix_linear_eq_lem_7458, hF, matrix_linear_eq_zero_lem_526, smul_mul_assoc, mul_smul_comm, val_fld_1126]
    have c2 : matrixMatrixDef_250 τ * CoreArithmeticNs4000.artin_galois_iff_lem_86 (F' * F) = (CoreArithmeticNs4000.artin_galois_iff_lem_86 F)ᴴ * matrixMatrixDef_250 τ' * CoreArithmeticNs4000.artin_galois_iff_lem_86 F := by
      rw [matrixMatrixDef_250, matrixMatrixDef_250, ← eq_neg_of_add_eq_zero_left core_arithmetic_le_lem_4728, ← eq_neg_of_add_eq_zero_left mvpolyPolyDef_950, conjTranspose_eq_transpose_of_trivial,
        ← mul_assoc, ← transpose_mul, ← c1, transpose_mul, hF', map_mul, map_neg, map_mul, map_mul, abs_lt_lem_494, matrix_eq_lem_1882]
      simp only [mul_assoc, neg_mul, mul_neg, ← mul_assoc (J (Fin g) ℝ) (J _ _), J_squared, neg_neg, one_mul]
    have linear_recurrence_eq_lem_96 : (CoreArithmeticNs4000.artin_galois_iff_lem_86 F).det ≠ 0 := by
      rw [← matrix_linear_eq_lem_7458, hF, matrix_linear_eq_zero_lem_526, det_smul, show (toR φ).det = φ.det from ((Rat.castHom ℝ).map_det φ).symm]
      simp [schemesCurvesDef_408, q0.ne']
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := spec core_arithmetic_le_lem_2850 (c2 ▸ core_arithmetic_eq_lem_9840.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2
      ((isUnit_iff_isUnit_det _).2 linear_recurrence_eq_lem_96.isUnit))) x (by convert hx using 2; exact matrix_eq_lem_2388 _)
    refine ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320.trans ?_⟩
    have : (combinatoricsGraphDef_32 (F' * F)).trace = q₀ ^ 2 * matrixDef_582 φ := by
      rw [hF', neg_mul, ← neg_one_smul ℤ, matrix_eq_lem_1510, matrix_eq_lem_772, matrix_eq_lem_772, matrix_eq_lem_772, core_arithmetic_eq_lem_12340, abs_lt_lem_476, hF, matrixDef_582]
      simp
      ring
    rw [← matrix_linear_eq_lem_7458, MatrixLinearNs1854.T.matrix_linear_mem_lem_1104, this]
    have : (q₀ : ℚ) ^ 2 * matrixDef_582 φ ≤ N ^ 2 * N := (mul_le_mul_of_nonneg_left convexMeasureDef_652 (by positivity)).trans (by gcongr)
    exact_mod_cast this
  have linear_recurrence_exists_of_matrix_lem_4 : ∀ x ∈ spectrum ℂ ((F' * F).map (Int.cast : ℤ → ℂ)), x ≠ 0 ∧ ‖x‖ ≤ (N ^ 3 : ℕ) := fun x hx => by
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := sp x hx
    exact ⟨fun h => by simp [h] at linear_recurrence_eq_lem_500, by rwa [← abs_re_eq_norm.2 linear_recurrence_eq_lem_486, abs_of_pos linear_recurrence_eq_lem_500]⟩
  obtain ⟨d1, -, d2⟩ := matrix_det_eq_lem_378 _ _ linear_recurrence_exists_of_matrix_lem_4 subset_rfl
  obtain ⟨e1, e2, matrix_linear_eq_lem_9940⟩ := matrix_det_eq_lem_378 _ (((q₀ : ℂ) • Λ)ᵀ * W) linear_recurrence_exists_of_matrix_lem_4 fun x hx => by
    obtain ⟨v, v0, core_arithmetic_eq_lem_15176⟩ := norm_le_of_matrix_abs_lem_2.1 hx
    refine norm_le_of_matrix_abs_lem_2.2 ⟨matrixDef_106 τ *ᵥ v, fun h => v0 (funext fun i => by simpa [matrixDef_106] using congrFun h (.inr i)), ?_⟩
    change CoreArithmeticNs4000.polynomial_rings_eq_of_matrix_lem_166 (F' * F) *ᵥ _ = _
    rw [mulVec_mulVec, map_mul, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, ← mulVec_mulVec, core_arithmetic_eq_lem_15176, mulVec_smul]
  replace d2 := d2 (RingEquiv.refl ℂ)
  rw [← Int.cast_det, det_mul] at d1 d2
  have d3 : F'.det.natAbs ≤ (N ^ 3) ^ (g + g) := by
    refine (Int.natAbs_le_of_dvd_ne_zero (dvd_mul_right _ F.det) (by exact_mod_cast d1)).trans ?_
    rw [RingEquiv.refl_apply, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs, Fintype.card_sum, Fintype.card_fin] at d2
    exact_mod_cast d2
  have d0 : F'.det ≠ 0 := fun h => d1 (by simp [h])
  let ρ := reindexAlgEquiv ℤ ℤ (finSumFinEquiv (m := g) (n := g))
  obtain ⟨T, q, hq, qc, t1, -, t2⟩ := cf (ρ (F' * F)) (N ^ 3) fun x hx =>
    sp x (AlgHom.spectrum_apply_subset (reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := g) (n := g))) _ hx)
  obtain ⟨α, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := matrix_linear_prop_of_matrix_lem ε F F' hF' d0 h1 h2 e1 T hq t1 (by
    ext1 k l
    have := congrFun (congrFun t2 k) l
    rw [map_apply, Polynomial.aeval_algHom_apply, diagonal_apply] at this
    refine ρ.injective (this.trans ?_)
    rw [diagonal_apply]
    split_ifs
    exacts [(map_nsmul _ _ _).symm, (map_zero _).symm])
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 n0
  have dg : ∀ σ ∈ absDef_314 g, ∀ i : MatrixLinearNs1568 g M, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (matrixDef_2 ε ℂ σ) (fun j => i (complexAnalyticDef_42 ε j).1) = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M σ i ^ r := fun σ h i => by
    rw [matrix_prod_eq_lem_6 ε h, ← Fin.prod_const]
    exact Finset.prod_congr rfl fun k _ => congrArg _ (funext fun j => by simp [core_arithmetic_eq_lem_154])
  obtain ⟨-, t, t0, ht⟩ := (mvpolyPolyDef_720 _ (matrix_det_prod_exists_lem_2 ε hτ).1 (r * B) _ (by positivity) (Nat.mul_pos hq (Int.natAbs_pos.2 d0))
    ⟨Function.ne_iff.2 ⟨_, (dg τ hτ i₀).trans_ne (pow_ne_zero r hi)⟩, s ^ r, pow_ne_zero r s0, fun c => by
      simpa [matrix_prod_eq_lem_6 ε hτ, Finset.prod_mul_distrib] using
        sum_prod_mem_of_mvpoly_poly_lem Finset.univ _ (fun _ => B) fun k _ => hs (core_arithmetic_eq_lem_154 (complexAnalyticDef_42 ε) c k)⟩).2 α a1 a2
  rw [a3] at ht
  generalize ((polynomial_rings_eq_of_matrix_lem_166 α).toBlocks₂₁ * matrixDef_2 ε ℂ τ + (polynomial_rings_eq_of_matrix_lem_166 α).toBlocks₂₂).det = Δ at polynomial_rings_le_lem_1128 ht
  rw [det_transpose, det_smul, Fintype.card_fin] at polynomial_rings_le_lem_1128
  have MatrixLinearNs996 : (0 : ℝ) ≤ N := N.cast_nonneg
  have core_arithmetic_le_lem_5742 : 2 ≤ B + N + 2 := by linarith
  have x1 := one_le_two.trans core_arithmetic_le_lem_5742
  have h_val_hyp_172 : (N : ℝ) ^ 3 + 2 ≤ (B + N + 2) ^ 3 := le_trans (by nlinarith [sq_nonneg (N : ℝ)])
    (pow_le_pow_left₀ (by positivity) (show (N : ℝ) + 2 ≤ B + N + 2 by linarith) 3)
  have IsMvpolyPolyCardExistsPred10 : (g * r : ℕ) * (N ^ 3 : ℕ) + (r * B + (q * F'.det.natAbs : ℕ) + 2) ^ c₁ ≤
      (B + N + 2) ^ (g * r + 1 + ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁ + 3)) := by
    have matrix_linear_mem_lem_1776 : ((q * F'.det.natAbs : ℕ) : ℝ) ≤ (B + N + 2) ^ (3 * c₀ + 3 * (g + g) + 1) := by
      refine le_trans (by exact_mod_cast Nat.mul_le_mul qc d3) (le_trans (b := (B + N + 2) ^ (3 * c₀ + 3 * (g + g))) ?_
        (pow_le_pow_right₀ x1 (Nat.le_succ _))) (b := ((N : ℝ) ^ 3 + 2) ^ c₀ * (N ^ 3) ^ (g + g))
      rw [pow_add _ (3 * c₀), pow_mul, pow_mul]
      gcongr
      linarith
    have matrix_linear_ne_zero_lem_38 := le_self_pow₀ x1 (n := 3 * c₀ + 3 * (g + g) + 1) (by omega)
    have matrix_linear_mem_lem_616 : r * B + (q * F'.det.natAbs : ℕ) + 2 ≤ (B + N + 2) ^ (r + 2 + (3 * c₀ + 3 * (g + g) + 1)) := by
      refine le_trans ?_ (witt_subspace_eq_of_mvpoly_poly_lem _ _ core_arithmetic_le_lem_5742)
      rw [Nat.cast_add, Nat.cast_two]
      nlinarith [mul_le_mul_of_nonneg_left (show B ≤ _ from le_trans (by linarith) matrix_linear_ne_zero_lem_38) (r.cast_nonneg (α := ℝ))]
    have polynomialRingsDef_754 := (pow_le_pow_left₀ (by positivity) matrix_linear_mem_lem_616 c₁).trans ((pow_mul _ _ _).ge.trans (pow_le_pow_right₀ x1 (Nat.le_add_right _ 3)))
    have h_step_hyp_15942 := h_val_hyp_172.trans (pow_le_pow_right₀ x1 (Nat.le_add_left 3 ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁)))
    refine le_trans ?_ (witt_subspace_eq_of_mvpoly_poly_lem _ _ core_arithmetic_le_lem_5742)
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Nat.cast_pow]
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) polynomialRingsDef_754
  obtain ⟨s', hs'⟩ := IsAlgClosed.exists_pow_nat_eq (t * Δ * q₀ ^ (g * r)) abelianHeightsDef_526
  have h_ne_zero_hyp_52 : Δ ≠ 0 := fun h => pow_ne_zero r e1 (by rw [← polynomial_rings_le_lem_1128, h]; simp)
  refine ⟨Function.ne_iff.2 ⟨.inl i₀, pow_ne_zero 2 hi⟩, s', fun h => ?_, fun i => combinatorics_graph_eq_lem_4458 abelianHeightsDef_526 (by positivity) (mono ?_ IsMvpolyPolyCardExistsPred10)⟩
  · rw [h, zero_pow abelianHeightsDef_526.ne'] at hs'
    exact absurd hs'.symm (by simp [t0, h_ne_zero_hyp_52, q0.ne'])
  rw [mul_pow, hs']
  obtain i | i := i
  · convert mul (mono (B' := (g * r : ℕ) * (N ^ 3 : ℕ)) (polynomial_rings_eq_lem_2418 q₀ (g * r)) ?_) (ht (.inr fun j => i (complexAnalyticDef_42 ε j).1)) using 1
    · rw [Sum.elim_inl, Sum.elim_inr, dg τ hτ]
      ring
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast h_step_hyp_17726.trans (Nat.le_self_pow three_ne_zero N)) (Nat.cast_nonneg _)
  · convert mul (combinatorics_graph_eq_lem_4458 (B := (g * r : ℕ) * (N ^ 3 : ℕ)) two_pos (by positivity)
      (polynomial_rings_le_lem_1128.symm ▸ mono (pow ⟨e2, fun σ => (matrix_linear_eq_lem_9940 σ).trans (exp_le_lem_636 _ _)⟩ r) ?_))
      (ht (.inl fun j => i (complexAnalyticDef_42 ε j).1)) using 1
    · rw [Sum.elim_inl, Sum.elim_inr, dg τ' hτ']
      ring
    · rw [Fintype.card_fin, Nat.cast_mul, mul_left_comm, mul_assoc]

end PureShimura.CoreArithmeticNs3740.T
