import Proofs.CoreArithmetic.GRingPolynomialRings562
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.G
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section gen
variable {n : Type} [Fintype n] [DecidableEq n]
omit [Fintype n] [DecidableEq n] in
theorem matrix_linear_eq_of_matrix_lem_1126 {H : Matrix n n ℝ} (h : H.PosSemidef) : Hᵀ = H := by
  have := h.1
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
theorem matrix_linear_lt_of_matrix_lem_10 {P Q : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef) {y : Matrix n n ℝ} (h0 : y ≠ 0) :
    0 < (y * P * yᵀ * Q).trace := by
  have core_arithmetic_eq_lem_15176 : vec yᵀ ≠ 0 := by rwa [Ne, vec_eq_zero_iff, transpose_eq_zero]
  have h := (hQ.kronecker hP).dotProduct_mulVec_pos core_arithmetic_eq_lem_15176
  rw [kronecker_mulVec_vec, star_trivial, vec_dotProduct_vec, matrix_linear_eq_of_matrix_lem_1126 hQ.posSemidef, transpose_transpose] at h
  simpa only [Matrix.mul_assoc] using h
def matrixLinearDef_486 (P Q : Matrix n n ℝ) : LinearMap.BilinForm ℝ (Matrix n n ℝ) :=
  LinearMap.mk₂ ℝ (fun y z => (y * P * zᵀ * Q).trace) (fun _ _ _ => by simp [add_mul])
    (fun _ _ _ => by simp) (fun _ _ _ => by simp [add_mul, mul_add]) (fun _ _ _ => by simp)
theorem matrix_eq_lem_1482 (P Q y z : Matrix n n ℝ) : matrixLinearDef_486 P Q y z = (y * P * zᵀ * Q).trace := rfl
omit [DecidableEq n] in
theorem matrix_linear_eq_of_matrix_lem_1168 {P Q : Matrix n n ℝ} (hP : Pᵀ = P) (hQ : Qᵀ = Q) (y z : Matrix n n ℝ) :
    (y * P * zᵀ * Q).trace = (z * P * yᵀ * Q).trace := by
  rw [← trace_transpose]
  simp only [transpose_mul, hP, hQ, transpose_transpose]
  rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
theorem matrix_linear_le_lem_300 {V : Type} [AddCommGroup V] [Module ℝ V] (Q : LinearMap.BilinForm ℝ V) (φ : V → V) (M : ℝ)
    (hM : 0 < M) (polynomialRingsDef_692 : ∀ y z, Q (φ y) z = Q y (φ z)) (nn : ∀ y, 0 ≤ Q y y) (matrix_linear_eq_lem_2250 : ∀ y, φ (φ (φ y)) = M • φ y) (y : V) :
    Q (φ y) (φ y) ≤ M * Q y y := by
  have h := nn (M • y - φ (φ y))
  have e1 := polynomialRingsDef_692 y (φ y)
  have e2 := polynomialRingsDef_692 (φ y) y
  have matrix_linear_eq_lem_9940 := polynomialRingsDef_692 (φ y) (φ (φ y))
  rw [matrix_linear_eq_lem_2250] at matrix_linear_eq_lem_9940
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h matrix_linear_eq_lem_9940
  rw [matrix_linear_eq_lem_9940, e2, ← e1] at h
  by_contra hc
  nlinarith [mul_pos hM (sub_pos.2 (not_le.1 hc))]
theorem abs_le_of_matrix_lem_22 {P : Matrix n n ℝ} (h : P.PosSemidef) (i j : n) : 2 * |P i j| ≤ P i i + P j j := by
  have s : P j i = P i j := congrFun (congrFun (matrix_linear_eq_of_matrix_lem_1126 h) i) j
  have a := h.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have b := h.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp [mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub] at a b
  cases abs_cases (P i j) <;> linarith
theorem card_le_of_matrix_lem_12 {H v : Matrix n n ℝ} {N : ℝ} (hH : H.PosDef) (hN : 0 < N) (hs : vᵀ * H = H * v)
    (core_arithmetic_eq_lem_15176 : v * v = N • v) : (∀ y, ((y * v - v * y) * H⁻¹ * (y * v - v * y)ᵀ * H).trace ≤ N ^ 2 * (y * H⁻¹ * yᵀ * H).trace) ∧
    ∀ b, AbelianHeightsNs314 b H → AbelianHeightsNs314 b H⁻¹ → AbelianHeightsNs314 (Fintype.card n * (b * (N * b))) v := by
  have hd : IsUnit H.det := (isUnit_iff_isUnit_det _).1 hH.isUnit
  have core_arithmetic_le_lem_4728 := mul_nonsing_inv H hd
  have core_arithmetic_le_lem_2850 := nonsing_inv_mul H hd
  have hs' : v * H⁻¹ = H⁻¹ * vᵀ := by
    linear_combination (norm := noncomm_ring) H⁻¹ * vᵀ * core_arithmetic_le_lem_4728 - core_arithmetic_le_lem_2850 * v * H⁻¹ - H⁻¹ * hs * H⁻¹
  have hv' : ∀ z, v * (v * z) = N • (v * z) := fun z => by rw [← mul_assoc, core_arithmetic_eq_lem_15176, smul_mul_assoc]
  refine ⟨fun y => matrix_linear_le_lem_300 (matrixLinearDef_486 H⁻¹ H) (fun y => y * v - v * y) _ (by positivity) (fun y z => ?_) (fun y => ?_)
    (fun y => ?_) y, fun b h1 h2 => ?_⟩
  · simp only [map_sub, LinearMap.sub_apply, matrix_eq_lem_1482, transpose_mul]
    congr 1
    · rw [mul_assoc y, hs']; simp only [mul_assoc]
    · simp only [mul_assoc, hs]
      rw [trace_mul_comm]; simp only [mul_assoc]
  · by_cases h0 : y = 0
    · simp [h0]
    · exact (matrix_linear_lt_of_matrix_lem_10 hH.inv hH h0).le
  · simp only [mul_sub, sub_mul, mul_assoc, core_arithmetic_eq_lem_15176, hv', mul_smul_comm, smul_mul_assoc, smul_sub]
    module
  · have p1 : (H * v).PosSemidef := by
      have := (hH.posSemidef.conjTranspose_mul_mul_same v).smul (inv_pos.2 hN).le
      rwa [conjTranspose_eq_transpose_of_trivial, hs, mul_assoc, core_arithmetic_eq_lem_15176, mul_smul_comm, smul_smul,
        inv_mul_cancel₀ hN.ne', one_smul] at this
    have p2 : (N • H - H * v).PosSemidef := by
      have := (hH.posSemidef.conjTranspose_mul_mul_same (N • 1 - v)).smul (inv_pos.2 hN).le
      have e : (N • 1 - v)ᵀ * H * (N • 1 - v) = N • (N • H - H * v) := by
        simp only [transpose_sub, transpose_smul, transpose_one, sub_mul, hs, mul_sub, mul_assoc, core_arithmetic_eq_lem_15176, smul_mul_assoc,
          mul_smul_comm, one_mul, mul_one]
        module
      rwa [conjTranspose_eq_transpose_of_trivial, e, smul_smul, inv_mul_cancel₀ hN.ne', one_smul] at this
    have d : ∀ i, (H * v) i i ≤ N * b := fun i => by
      have := p2.diag_nonneg (i := i)
      have h3 := (le_abs_self _).trans (h1 i i)
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
      nlinarith
    have k : AbelianHeightsNs314 (N * b) (H * v) := fun i j => by
      have := abs_le_of_matrix_lem_22 p1 i j
      rw [Real.norm_eq_abs]; linarith [d i, d j]
    have := norm_le_lem_362 h2 k
    rwa [← mul_assoc H⁻¹, core_arithmetic_le_lem_2850, one_mul] at this
end gen

theorem matrix_abs_eq_lem_60 {B : ℝ} {x : AbelianHeightsNs14 g ℝ} (h : AbelianHeightsNs314 B x) : AbelianHeightsNs314 B (J (Fin g) ℝ * x) := by
  rintro (i | i) j
  · simpa [J, Matrix.mul_apply, one_apply] using h (.inr i) j
  · simpa [J, Matrix.mul_apply, one_apply] using h (.inl i) j
theorem matrix_abs_eq_lem_54 {B : ℝ} {x : AbelianHeightsNs14 g ℝ} (h : AbelianHeightsNs314 B x) : AbelianHeightsNs314 B (x * J (Fin g) ℝ) := by
  rintro i (j | j)
  · simpa [J, Matrix.mul_apply, one_apply] using h i (.inr j)
  · simpa [J, Matrix.mul_apply, one_apply] using h i (.inl j)
theorem matrix_linear_eq_lem_2902 (a : AbelianHeightsNs14 g ℝ) (h : a * a = -1) (z : PlacedSiteTensor g ℝ) : matrixLinearDef_320 a z = (-a) ⊗ₖ aᵀ * z * (-a) ⊗ₖ aᵀ := by
  have k := core_arithmetic_eq_zero_lem_1028 a h
  have e : complexAnalyticDef_68 a * complexAnalyticDef_68 a = (-a) ⊗ₖ aᵀ + (-a) ⊗ₖ aᵀ - 1 - 1 := matrix_eq_lem_816 fun A => by
    simp only [matrix_linear_eq_lem_3422, abelian_heights_eq_lem_1074, matrix_linear_eq_lem_12602, core_arithmetic_eq_lem_22550, matrix_linear_eq_lem_474, matrix_eq_lem_530, transpose_transpose]
    linear_combination (norm := noncomm_ring) h * A + A * h
  have h_le_hyp_12202 : (complexAnalyticDef_62 a a ^ 2 * (complexAnalyticDef_62 a a ^ 2 + 16) : Module.End ℝ (PlacedSiteTensor g ℝ)) z = 24 • ((-a) ⊗ₖ aᵀ * z * (-a) ⊗ₖ aᵀ - z) := by
    simp only [Module.End.mul_apply, pow_two, LinearMap.add_apply, core_arithmetic_eq_lem_20202, Module.End.ofNat_apply]
    generalize complexAnalyticDef_68 a = E at k e
    generalize (-a) ⊗ₖ aᵀ = T at e
    linear_combination (norm := noncomm_ring) E * k * z - 4 * k * z * E - 4 * E * z * k + z * E * k + 12 * e * z
      + 12 * z * e + 6 * e * z * E * E + 6 * (T + T - 1 - 1) * z * e
  rw [matrixLinearDef_320, LinearMap.add_apply, LinearMap.smul_apply, h_le_hyp_12202, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

theorem matrix_linear_eq_lem_7572 : IsMatrixLinearEqPred1796 := fun l1 _ g => ⟨1, le_rfl, fun τ hτ => by
  obtain ⟨h1, h2, h3, -⟩ := (l1 g).1 τ hτ
  have matrix_eq_zero_lem_168 := J_squared (Fin g) ℝ
  have hT := J_transpose (Fin g) ℝ
  unfold matrixMatrixDef_250 at h3
  unfold PolynomialRingsNs660 at h2
  generalize artinGaloisDef_132 τ = a at *
  have e1 : (-a)ᵀ * J (Fin g) ℝ = J (Fin g) ℝ * a := by
    rw [transpose_neg]; linear_combination (norm := noncomm_ring) -h2
  have e2 : J (Fin g) ℝ * (-a)ᵀ = a * J (Fin g) ℝ := by
    rw [transpose_neg]
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * h2 * J (Fin g) ℝ - J (Fin g) ℝ * aᵀ * matrix_eq_zero_lem_168
      - matrix_eq_zero_lem_168 * a * J (Fin g) ℝ
  have matrix_linear_eq_lem_9940 : J (Fin g) ℝ * a * (a * J (Fin g) ℝ) = 1 := by
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * h1 * J (Fin g) ℝ - matrix_eq_zero_lem_168
  have matrix_linear_eq_lem_662 : a * J (Fin g) ℝ * (J (Fin g) ℝ * a) = 1 := by
    linear_combination (norm := noncomm_ring) a * matrix_eq_zero_lem_168 * a - h1
  have matrix_linear_eq_lem_8308 : (a * J (Fin g) ℝ)ᵀ = a * J (Fin g) ℝ := by
    rw [transpose_mul, hT, ← e2, transpose_neg]; simp
  have hi : ((J (Fin g) ℝ * a) ⊗ₖ (a * J (Fin g) ℝ))⁻¹ = (a * J (Fin g) ℝ) ⊗ₖ (J (Fin g) ℝ * a) :=
    Matrix.inv_eq_right_inv (by rw [← mul_kronecker_mul, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, one_kronecker_one])
  refine ⟨(J (Fin g) ℝ * a) ⊗ₖ (a * J (Fin g) ℝ), ?_, fun y z => ?_, fun B hB => ?_, fun A B => ?_⟩
  · have := h3.kronecker h3.inv
    rw [Matrix.inv_eq_right_inv (B := -(a * J (Fin g) ℝ)) (by rw [neg_mul_neg, matrix_linear_eq_lem_9940])] at this
    convert this using 1
    ext p q; simp [kroneckerMap_apply]
  · rw [hi, matrix_linear_eq_lem_2902 a h1, matrixLinearDef_164, CoreArithmeticNs3752]
    conv_rhs => rw [← e2, mul_kronecker_mul, e2, ← e1, mul_kronecker_mul]
    simp only [transpose_mul, ← kroneckerMap_transpose, transpose_transpose, mul_assoc]
  · rw [hi, pow_two]
    exact ⟨matrix_iff_lem_122 (matrix_abs_eq_lem_60 hB) (matrix_abs_eq_lem_54 hB), matrix_iff_lem_122 (matrix_abs_eq_lem_54 hB) (matrix_abs_eq_lem_60 hB)⟩
  · have : ∀ A B : AbelianHeightsNs14 g ℝ, polynomialRingsDef_562 A ⬝ᵥ polynomialRingsDef_562 B = (Aᵀ * B).trace := fun A B => by
      simp only [polynomialRingsDef_562, dotProduct, trace, diag_apply, Matrix.mul_apply, transpose_apply, Fintype.sum_prod_type]
      exact Finset.sum_comm
    change polynomialRingsDef_562 A ⬝ᵥ polynomialRingsDef_562 (matrix_linear_exists_lem_20 _ B) = _
    rw [this, matrix_linear_eq_lem_474, matrix_linear_eq_lem_8308]; simp only [mul_assoc]⟩

theorem submodule_mem_lem_302 {𝔩 : Lie g} {A : AbelianHeightsNs14 g ℚ} (h : A ∈ 𝔩) : toR A ∈ matrixLinearDef_666 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem submodule_iff_lem_134 {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) : matrixLinearDef_666 𝔩 ≤ matrixLinearDef_666 𝔪 := Submodule.span_mono (Set.image_mono h)
theorem submodule_abs_mem_lem_8 (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) {𝔩 : Lie g} (h : IsMatrixMatrixEqZeroPred2 𝔩) {Y : AbelianHeightsNs14 g ℝ} (hY : Y ∈ matrixLinearDef_666 𝔩) : PolynomialRingsNs660 Y := by
  obtain ⟨𝔰, a, b⟩ := (core_arithmetic_le_lem_2090 g).2.1
  exact (b Y).1 (submodule_iff_lem_134 (fun A hA => (a A).2 (h A hA)) hY)
theorem matrix_eq_lem_772 (x y : AbelianHeightsNs14 g ℤ) : combinatoricsGraphDef_32 (x * y) = combinatoricsGraphDef_32 x * combinatoricsGraphDef_32 y := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem matrix_eq_lem_766 (x y : AbelianHeightsNs14 g ℚ) : toR (x * y) = toR x * toR y := Matrix.map_mul (f := Rat.castHom ℝ)
theorem matrix_eq_lem_1460 (x y : AbelianHeightsNs14 g ℚ) : toR (x - y) = toR x - toR y := by ext; simp [toR]
theorem matrix_linear_iff_lem_1280 {α : IsMultiplicativeSpectrumPoint g} {𝔩 h_step_hyp_27536 : Lie g} (h : CoreArithmeticNs3204 (combinatoricsGraphDef_32 α.1) 𝔩 h_step_hyp_27536) (A : AbelianHeightsNs14 g ℚ) : A ∈ 𝔩 ↔ complexAnalyticDef_136 ℚ α A ∈ h_step_hyp_27536 := by
  rw [h A, show (combinatoricsGraphDef_32 α.1)⁻¹ = complexAnalyticDef_30 ℚ α⁻¹ from matrix_eq_lem_544 α]; rfl
theorem matrix_linear_eq_lem_10534 {R : Type} [CommRing R] (α : IsMultiplicativeSpectrumPoint g) (x : AbelianHeightsNs14 g R) : (complexAnalyticDef_136 R α x).trace = x.trace := by
  rw [complexAnalyticDef_136, trace_mul_comm, ← mul_assoc, core_arithmetic_eq_lem_11396, one_mul]

theorem matrix_linear_eq_lem_13066 : IsMatrixLinearEqPred812 := fun l1 _ core_arithmetic_le_lem_2090 core_arithmetic_le_lem_6338 _ t2 g => by
  obtain ⟨-, -, t2⟩ := t2 g
  refine ⟨Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g) + 1, le_add_of_nonneg_left (Nat.cast_nonneg _), fun 𝔩 τ N v hn hp => ?_⟩
  obtain ⟨H, hH, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := t2 τ hn.1
  obtain ⟨a1, -, -, -, -, polynomial_rings_exists_lem_148⟩ := core_arithmetic_le_lem_6338 g 𝔩 τ hn
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := polynomial_rings_exists_lem_148 N v hp
  change ∀ Y, matrix_linear_exists_lem_20 (submoduleDef_244 v) Y ∈ _ at mvpoly_poly_eq_lem_1986
  change ∀ Y ∈ _, matrix_linear_exists_lem_20 (submoduleDef_244 v) Y = _ at polynomial_rings_eq_lem_4406
  change ∀ Y Z, (matrix_linear_exists_lem_20 (submoduleDef_244 v) Y * Z).trace = (Y * matrix_linear_exists_lem_20 (submoduleDef_244 v) Z).trace at polynomial_rings_eq_lem_3516
  change ∀ Y, matrix_linear_exists_lem_20 (submoduleDef_244 v) _ = _ * matrix_linear_exists_lem_20 (submoduleDef_244 v) Y - matrix_linear_exists_lem_20 (submoduleDef_244 v) Y * _ at polynomial_rings_exists_lem_690
  change ∀ A B, polynomialRingsDef_562 A ⬝ᵥ H *ᵥ polynomialRingsDef_562 B = _ at matrix_linear_ne_zero_lem_334
  have hN : (0 : ℝ) < N := by exact_mod_cast hp.1
  have core_arithmetic_eq_lem_15176 : submoduleDef_244 v * submoduleDef_244 v = (N : ℝ) • submoduleDef_244 v := matrix_eq_lem_816 fun Y => by rw [matrix_linear_eq_lem_12602, artin_galois_eq_lem_66, polynomial_rings_eq_lem_4406 _ (mvpoly_poly_eq_lem_1986 Y)]
  have matrix_eq_zero_lem_168 := J_squared (Fin g) ℝ
  have k : ∀ Y ∈ matrixLinearDef_666 𝔩, ∀ B, polynomialRingsDef_562 Y ⬝ᵥ H *ᵥ polynomialRingsDef_562 B = (artinGaloisDef_132 τ * Y * artinGaloisDef_132 τ * B).trace := fun Y hY B => by
    have s : Yᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * Y) := eq_neg_of_add_eq_zero_left (submodule_abs_mem_lem_8 core_arithmetic_le_lem_2090 hn.2.1 hY)
    have e : J (Fin g) ℝ * (-(J (Fin g) ℝ * Y) * artinGaloisDef_132 τ * B * artinGaloisDef_132 τ) = Y * artinGaloisDef_132 τ * B * artinGaloisDef_132 τ := by
      linear_combination (norm := noncomm_ring) -(matrix_eq_zero_lem_168 * Y * artinGaloisDef_132 τ * B * artinGaloisDef_132 τ)
    rw [matrix_linear_ne_zero_lem_334, s, trace_mul_comm, e, trace_mul_comm]
    simp only [mul_assoc]
  have s1 : (submoduleDef_244 v)ᵀ * H * submoduleDef_244 v = (N : ℝ) • ((submoduleDef_244 v)ᵀ * H) := by
    refine Matrix.ext_iff_mulVec.2 fun y => dotProduct_eq _ _ fun x => ?_
    have e1 := k _ (mvpoly_poly_eq_lem_1986 (subsetEqualIndicator x)) (subsetEqualIndicator y)
    have e2 := k _ (mvpoly_poly_eq_lem_1986 (subsetEqualIndicator x)) (matrix_linear_exists_lem_20 (submoduleDef_244 v) (subsetEqualIndicator y))
    rw [← polynomial_rings_eq_lem_3516, polynomial_rings_eq_lem_4406 _ (a1 _ (mvpoly_poly_eq_lem_1986 (subsetEqualIndicator x))), smul_mul_assoc, trace_smul, ← e1] at e2
    change (submoduleDef_244 v *ᵥ x) ⬝ᵥ H *ᵥ (submoduleDef_244 v *ᵥ y) = _ • ((submoduleDef_244 v *ᵥ x) ⬝ᵥ H *ᵥ y) at e2
    rw [smul_mulVec, smul_dotProduct]
    simp only [← mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec]
    rw [dotProduct_comm, e2, dotProduct_comm]
  have hs : (submoduleDef_244 v)ᵀ * H = H * submoduleDef_244 v := by
    have := congrArg transpose s1
    simp only [transpose_mul, transpose_smul, transpose_transpose, matrix_linear_eq_of_matrix_lem_1126 hH.posSemidef, ← mul_assoc] at this
    exact smul_right_injective _ hN.ne' (s1.symm.trans this)
  obtain ⟨f1, f2⟩ := card_le_of_matrix_lem_12 hH hN hs core_arithmetic_eq_lem_15176
  refine ⟨matrix_eq_lem_816 fun Y => ?_, fun y => ?_, fun B hB h => ?_, fun x hx => ((core_arithmetic_le_lem_2090 g).2.2.1 𝔩 x).2 fun A hA => ?_,
    fun α h_step_hyp_27536 hc => ⟨hp.1, fun A => ?_⟩⟩
  · simp only [core_arithmetic_eq_lem_20202, matrix_linear_eq_lem_3422, matrix_linear_eq_lem_12602, core_arithmetic_eq_lem_22550, abelian_heights_eq_zero_lem_122, polynomial_rings_exists_lem_690, sub_self]
  · rw [witt_subspace_eq_lem_336, witt_subspace_eq_lem_336]
    have : 0 ≤ (y * H⁻¹ * yᵀ * H).trace := by
      by_cases h0 : y = 0
      · simp [h0]
      · exact (matrix_linear_lt_of_matrix_lem_10 hH.inv hH h0).le
    nlinarith [f1 y, mul_nonneg (sq_nonneg (N : ℝ)) this]
  · refine artin_galois_le_lem_50 (matrix_iff_lem_2.1 (f2 _ (core_arithmetic_exists_lem_182 B h).1 (core_arithmetic_exists_lem_182 B h).2)) ?_
    have : 0 ≤ N * B ^ 4 := by positivity
    nlinarith
  · have e := congrArg (fun z => matrix_linear_exists_lem_20 z (toR A)) hx
    simp only [core_arithmetic_eq_lem_20202, matrix_linear_eq_lem_3422, matrix_linear_eq_lem_12602, core_arithmetic_eq_lem_22550, abelian_heights_eq_zero_lem_122, polynomial_rings_eq_lem_4406 _ (submodule_mem_lem_302 hA), mul_smul_comm, smul_mul_assoc,
      ← smul_sub, sub_eq_zero] at e
    exact ((matrixLinearDef_666 𝔩).smul_mem_iff hN.ne').1 (e ▸ mvpoly_poly_eq_lem_1986 _)
  · obtain ⟨c1, c2⟩ := hp.2 (matrix_linear_exists_lem_20 (complexAnalyticDef_70 α⁻¹) A)
    have e : ∀ (β : IsMultiplicativeSpectrumPoint g) X, combinatoricsGraphDef_32 (matrix_linear_exists_lem_20 (complexAnalyticDef_70 β) X) = complexAnalyticDef_136 ℚ β (combinatoricsGraphDef_32 X) := fun β X => by
      rw [core_arithmetic_eq_lem_23946, matrix_eq_lem_772, matrix_eq_lem_772]; rfl
    rw [matrix_linear_eq_lem_12602, matrix_linear_eq_lem_12602, e]
    refine ⟨(matrix_linear_iff_lem_1280 hc _).1 c1, fun Y hY => ?_⟩
    have := c2 (complexAnalyticDef_136 ℚ α⁻¹ Y) ((matrix_linear_iff_lem_1280 hc _).2 (by rwa [core_arithmetic_eq_lem_15126]))
    rw [← matrix_linear_eq_lem_10534 α, core_arithmetic_eq_lem_13320, core_arithmetic_eq_lem_14810, core_arithmetic_eq_lem_15126, e] at this
    rw [← this]
    congr 3
    conv_lhs => rw [← core_arithmetic_eq_lem_15126 α (combinatoricsGraphDef_32 A)]
    simp only [complexAnalyticDef_136, mul_smul_comm, smul_mul_assoc]

end MatrixLinearNs2372.ComplexAnalyticNs108.G
