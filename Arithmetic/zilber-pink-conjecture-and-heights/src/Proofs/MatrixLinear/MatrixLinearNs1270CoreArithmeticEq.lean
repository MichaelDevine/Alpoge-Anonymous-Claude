import Proofs.CombinatoricsGraph.MatrixLinearNs1270Rho
import Proofs.MatrixLinear.MatrixLinearNs1270MatrixDetExists
import Proofs.CoreArithmetic.CoreArithmeticNs1006CoreArithmeticEq
import Proofs.MatrixLinear.MatrixLinearNs2372TensorLiouville4
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace CoreArithmeticNs192.MatrixLinearNs1270
open Matrix Complex MatrixLinearNs2372 CoreArithmeticNs192.CoreArithmeticNs1006 Filter Topology Metric
variable {g : ℕ}

instance derivSumMatrixDef (g : ℕ) : MulAction (IsMultiplicativeSpectrumPoint g) (absDef_314 g) where
  smul γ τ := ⟨arithmeticAction γ.1 τ.1, polynomial_rings_mem_lem_578 γ τ.2⟩
  one_smul _ := Subtype.ext core_arithmetic_eq_lem_248
  mul_smul a b τ := Subtype.ext (core_arithmetic_eq_lem_24950 a b τ.2)
def core_arithmetic_eq_lem_134 (τ σ : ArtinGaloisNs1088 g) : ℂ := (-I • (τ - IsPolynomialRingsExistsPred102 σ)).det
def polynomial_rings_eq_lem_2 (τ : ArtinGaloisNs1088 g) : ℝ := √(2 ^ g * (τ.map im).det)
def matrix_linear_exists_lem (τ : ArtinGaloisNs1088 g) : AbelianHeightsNs14 g ℂ := fromCols (matrixDef_106 τ) (matrixDef_106 (IsPolynomialRingsExistsPred102 τ))
theorem core_arithmetic_ne_zero_lem_14 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : 0 < polynomial_rings_eq_lem_2 τ ∧ polynomial_rings_eq_lem_2 τ * polynomial_rings_eq_lem_2 τ = 2 ^ g * (τ.map im).det :=
  have p : 0 < 2 ^ g * (τ.map im).det := mul_pos (by positivity) h.2.det_pos
  ⟨Real.sqrt_pos.2 p, Real.mul_self_sqrt p.le⟩
theorem matrix_eq_lem_1868 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : core_arithmetic_eq_lem_134 τ τ = (polynomial_rings_eq_lem_2 τ * polynomial_rings_eq_lem_2 τ : ℝ) := by
  have e : -I • (τ - IsPolynomialRingsExistsPred102 τ) = ofRealHom.mapMatrix ((2 : ℝ) • τ.map im) := by
    ext i j
    apply Complex.ext <;> simp [IsPolynomialRingsExistsPred102, two_mul]
  rw [core_arithmetic_eq_lem_134, e, ← RingHom.map_det, det_smul, Fintype.card_fin, (core_arithmetic_ne_zero_lem_14 h).2]
  rfl
theorem mvpoly_poly_eq_lem_28 {a b : ArtinGaloisNs1088 g} {s t : ℂ} {A B : AbelianHeightsNs14 g ℂ} (ha : A * matrixDef_106 a = s • matrixDef_106 a) (hb : B * matrixDef_106 b = t • matrixDef_106 b)
    (hA : (J (Fin g) ℂ * A)ᵀ = J (Fin g) ℂ * A) (h : aᵀ = a) :
    (matrixDef_106 a)ᵀ * ((2 : ℂ)⁻¹ • (-(J (Fin g) ℂ * B) + -(J (Fin g) ℂ * A))) * matrixDef_106 b = (2⁻¹ * (s - t)) • (b - a) := by
  have e : (matrixDef_106 a)ᵀ * (J (Fin g) ℂ * matrixDef_106 b) = b - a := by
    simp [matrixDef_106, J, transpose_fromRows, fromBlocks_mul_fromRows, fromCols_mul_fromRows, h, sub_eq_neg_add]
  have e1 : (matrixDef_106 a)ᵀ * (J (Fin g) ℂ * A) = -(s • ((matrixDef_106 a)ᵀ * J (Fin g) ℂ)) := by
    rw [← hA, ← transpose_mul, Matrix.mul_assoc, ha, Matrix.mul_smul, transpose_smul, transpose_mul, J_transpose,
      Matrix.mul_neg, smul_neg]
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_neg, e1]
  simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, hb, Matrix.mul_smul, e]
  module
theorem abs_lt_lem_252 (τ : ArtinGaloisNs1088 g) : (matrixDef_106 τ).map (starRingEnd ℂ) = matrixDef_106 (IsPolynomialRingsExistsPred102 τ) := by
  ext (i | i) j <;> simp [matrixDef_106, IsPolynomialRingsExistsPred102, one_apply, apply_ite (starRingEnd ℂ)]
theorem core_arithmetic_eq_lem_14122 (τ : ArtinGaloisNs1088 g) : IsPolynomialRingsExistsPred102 (IsPolynomialRingsExistsPred102 τ) = τ := Matrix.ext fun _ _ => Complex.conj_conj _
theorem matrix_linear_eq_lem_862 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : toC (artinGaloisDef_132 τ) * matrixDef_106 τ = I • matrixDef_106 τ ∧
    toC (artinGaloisDef_132 τ) * matrixDef_106 (IsPolynomialRingsExistsPred102 τ) = -I • matrixDef_106 (IsPolynomialRingsExistsPred102 τ) ∧ toC (matrixMatrixDef_250 τ) = -(J (Fin g) ℂ * toC (artinGaloisDef_132 τ)) ∧
    (J (Fin g) ℂ * toC (artinGaloisDef_132 τ))ᵀ = J (Fin g) ℂ * toC (artinGaloisDef_132 τ) := by
  obtain ⟨-, -, h1, -, h2⟩ := (matrix_linear_eq_lem_7998 g).1 τ h
  have e : toC (artinGaloisDef_132 τ) * matrixDef_106 τ = I • matrixDef_106 τ := (h2 _).2 rfl
  have matrix_eq_zero_lem_168 : (J (Fin g) ℝ).map ofRealHom = J (Fin g) ℂ := by
    ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite ofReal]
  have matrix_linear_eq_lem_9940 : toC (matrixMatrixDef_250 τ) = -(J (Fin g) ℂ * toC (artinGaloisDef_132 τ)) := by
    rw [← matrix_eq_zero_lem_168]
    exact (Matrix.map_neg _ (map_neg ofRealHom) _).trans (congrArg Neg.neg (Matrix.map_mul (f := ofRealHom)))
  refine ⟨e, ?_, matrix_linear_eq_lem_9940, neg_injective ?_⟩
  · have := congrArg (·.map (starRingEnd ℂ)) e
    simp only [Matrix.map_mul] at this
    rw [show (toC (artinGaloisDef_132 τ)).map (starRingEnd ℂ) = toC (artinGaloisDef_132 τ) from Matrix.ext fun _ _ => conj_ofReal _, abs_lt_lem_252] at this
    rw [this, ← abs_lt_lem_252]
    ext i j
    simp
  · rw [← transpose_neg, ← matrix_linear_eq_lem_9940]
    exact congrArg toC (show (matrixMatrixDef_250 τ)ᵀ = matrixMatrixDef_250 τ from h1.1.eq)
theorem det_norm_abs_eq_lem {τ σ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) (h' : σ ∈ absDef_314 g) :
    ‖(matrix_linear_exists_lem σ).det‖ * |polyDef_4 (matrixMatrixDef_250 τ) (matrixMatrixDef_250 σ)| * ‖(matrix_linear_exists_lem τ).det‖ = ‖core_arithmetic_eq_lem_134 τ σ‖ * ‖core_arithmetic_eq_lem_134 τ σ‖ := by
  obtain ⟨a1, a2, a3, -⟩ := matrix_linear_eq_lem_862 h
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := matrix_linear_eq_lem_862 h'
  have s1 : σᵀ = σ := h'.1
  have s2 : (IsPolynomialRingsExistsPred102 σ)ᵀ = IsPolynomialRingsExistsPred102 σ := h'.1.map _
  have e0 : ofRealHom.mapMatrix ((2 : ℝ)⁻¹ • (matrixMatrixDef_250 τ + matrixMatrixDef_250 σ)) = (2 : ℂ)⁻¹ • (toC (matrixMatrixDef_250 τ) + toC (matrixMatrixDef_250 σ)) := by
    ext i j
    simp [toC, mul_add]
  have e1 : (starRingEnd ℂ).mapMatrix (matrix_linear_exists_lem σ) = fromCols (matrixDef_106 (IsPolynomialRingsExistsPred102 σ)) (matrixDef_106 σ) := by
    rw [RingHom.mapMatrix_apply, matrix_linear_exists_lem, fromCols_map, abs_lt_lem_252, abs_lt_lem_252, core_arithmetic_eq_lem_14122]
  have e2 : ((starRingEnd ℂ).mapMatrix (matrix_linear_exists_lem σ))ᵀ * ofRealHom.mapMatrix ((2 : ℝ)⁻¹ • (matrixMatrixDef_250 τ + matrixMatrixDef_250 σ)) * matrix_linear_exists_lem τ =
      fromBlocks (-I • (τ - IsPolynomialRingsExistsPred102 σ)) 0 0 ((starRingEnd ℂ).mapMatrix (-I • (τ - IsPolynomialRingsExistsPred102 σ))) := by
    rw [e0, e1, a3, polynomial_rings_eq_lem_3516, matrix_linear_exists_lem, transpose_fromCols, fromRows_mul, fromRows_mul_fromCols, mvpoly_poly_eq_lem_28 polynomial_rings_eq_lem_4406 a1 polynomial_rings_exists_lem_690 s2, mvpoly_poly_eq_lem_28 polynomial_rings_eq_lem_4406 a2 polynomial_rings_exists_lem_690 s2,
      mvpoly_poly_eq_lem_28 mvpoly_poly_eq_lem_1986 a1 polynomial_rings_exists_lem_690 s1, mvpoly_poly_eq_lem_28 mvpoly_poly_eq_lem_1986 a2 polynomial_rings_exists_lem_690 s1, sub_self, sub_self, mul_zero, zero_smul, zero_smul,
      show 2⁻¹ * (-I - I) = -I by ring, show 2⁻¹ * (I - -I) = I by ring]
    congr 1
    ext i j
    simp [IsPolynomialRingsExistsPred102]
  have matrix_linear_eq_lem_9940 := congrArg (fun A => ‖A.det‖) e2
  simp only [det_mul, det_transpose, ← RingHom.map_det, det_fromBlocks_zero₂₁, norm_mul, Complex.norm_conj] at matrix_linear_eq_lem_9940
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  exact matrix_linear_eq_lem_9940
theorem card_le_lem_1048 {τ σ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) (h' : σ ∈ absDef_314 g) : 1 ≤ polyDef_4 (matrixMatrixDef_250 τ) (matrixMatrixDef_250 σ) ∧
    (polyDef_4 (matrixMatrixDef_250 τ) (matrixMatrixDef_250 σ) ≤ 1 → matrixMatrixDef_250 τ = matrixMatrixDef_250 σ) ∧ (∀ v, v ⬝ᵥ matrixMatrixDef_250 σ *ᵥ v ≤ 4 * polyDef_4 (matrixMatrixDef_250 τ) (matrixMatrixDef_250 σ) ^ 2 * (v ⬝ᵥ matrixMatrixDef_250 τ *ᵥ v)) ∧
    ∀ κ, 1 ≤ κ → (∀ v, v ⬝ᵥ matrixMatrixDef_250 σ *ᵥ v ≤ κ * (v ⬝ᵥ matrixMatrixDef_250 τ *ᵥ v)) → polyDef_4 (matrixMatrixDef_250 τ) (matrixMatrixDef_250 σ) ≤ κ ^ Fintype.card (artinGaloisDef_1040 g) :=
  mvpoly_poly_det_exists_lem_2 ((matrix_linear_eq_lem_7998 g).1 τ h).2.2.1 ((matrix_linear_eq_lem_7998 g).1 σ h').2.2.1 ((matrix_linear_eq_lem_7998 g).1 τ h).2.2.2.1 ((matrix_linear_eq_lem_7998 g).1 σ h').2.2.2.1
abbrev matrixLinearDef_284 (x y : absDef_314 g) : ℝ := rho (fun x y : absDef_314 g => core_arithmetic_eq_lem_134 x.1 y.1) (fun x => polynomial_rings_eq_lem_2 x.1) x y
theorem det_norm_le_lem_2 (x y : absDef_314 g) : matrixLinearDef_284 x y ^ 2 = polyDef_4 (matrixMatrixDef_250 x.1) (matrixMatrixDef_250 y.1) ∧ 1 ≤ matrixLinearDef_284 x y := by
  have f : ∀ τ ∈ absDef_314 g, ‖(matrix_linear_exists_lem τ).det‖ = polynomial_rings_eq_lem_2 τ * polynomial_rings_eq_lem_2 τ := fun τ h => by
    have e := det_norm_abs_eq_lem h h
    rw [polyDef_4, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero, ((matrix_linear_eq_lem_7998 g).1 τ h).2.2.2.1, abs_one, mul_one, matrix_eq_lem_1868 h,
      Complex.norm_real, Real.norm_of_nonneg (mul_self_nonneg _)] at e
    exact (mul_self_inj (norm_nonneg _) (mul_self_nonneg _)).1 e
  have e := det_norm_abs_eq_lem x.2 y.2
  have p := (core_arithmetic_ne_zero_lem_14 x.2).1
  have q := (core_arithmetic_ne_zero_lem_14 y.2).1
  have d := (card_le_lem_1048 x.2 y.2).1
  rw [f _ x.2, f _ y.2, abs_of_nonneg (zero_le_one.trans d)] at e
  have e2 : matrixLinearDef_284 x y ^ 2 = polyDef_4 (matrixMatrixDef_250 x.1) (matrixMatrixDef_250 y.1) := by
    rw [matrixLinearDef_284, rho, div_pow, div_eq_iff (by positivity), sq, ← e]
    ring
  exact ⟨e2, (one_le_sq_iff₀ (div_nonneg (norm_nonneg _) (mul_pos p q).le)).1 (d.trans_eq e2.symm)⟩
theorem matrix_linear_eq_lem_11196 (γ : IsMultiplicativeSpectrumPoint g) : Function.Surjective (toR (combinatoricsGraphDef_32 γ.1)).mulVec ∧ ∀ τ ∈ absDef_314 g, ∀ v,
    (toR (combinatoricsGraphDef_32 γ.1) *ᵥ v) ⬝ᵥ matrixMatrixDef_250 (arithmeticAction γ.1 τ) *ᵥ (toR (combinatoricsGraphDef_32 γ.1) *ᵥ v) = v ⬝ᵥ matrixMatrixDef_250 τ *ᵥ v := by
  obtain ⟨h1, h2, -, h4⟩ := abelian_heights_eq_lem_1568 g
  have matrix_eq_zero_lem_168 : (J (Fin g) ℚ).map (Rat.castHom ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
  have e := congrArg (·.map (Rat.castHom ℝ)) (SymplecticGroup.mem_iff'.1 (h2 γ).1)
  simp only [Matrix.map_mul, matrix_eq_zero_lem_168] at e
  replace e : (toR (combinatoricsGraphDef_32 γ.1))ᵀ * J (Fin g) ℝ * toR (combinatoricsGraphDef_32 γ.1) = J (Fin g) ℝ := e
  have u := SymplecticGroup.symplectic_det (SymplecticGroup.mem_iff'.2 e)
  refine ⟨fun v => ⟨(toR (combinatoricsGraphDef_32 γ.1))⁻¹ *ᵥ v, by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]⟩, fun τ h v => ?_⟩
  rw [← vecMul_transpose, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec, matrixMatrixDef_250, matrixMatrixDef_250, h1,
    ((h4 _ (h2 γ).1).2 τ h).2.1]
  conv_rhs => rw [← e]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, nonsing_inv_mul _ u, Matrix.mul_one]

def IsDetNormMemPred (g : ℕ) : Prop := ∀ γ : IsMultiplicativeSpectrumPoint g, ∀ τ ∈ absDef_314 g,
  ‖(den γ.1 τ).det‖ ^ 2 * ((arithmeticAction γ.1 τ).map im).det = (τ.map im).det
theorem card_eq_lem_12 (hP : IsDetNormMemPred g) (Δ : Subgroup (IsMultiplicativeSpectrumPoint g)) :
    ConvexMeasureNs32 (fun x y : absDef_314 g => core_arithmetic_eq_lem_134 x.1 y.1) (fun (δ : Δ) x => (den δ.1.1 x.1).det) fun x => polynomial_rings_eq_lem_2 x.1 := by
  have pos : ∀ (x : absDef_314 g) v, 0 ≤ v ⬝ᵥ matrixMatrixDef_250 x.1 *ᵥ v := fun x v =>
    ((matrix_linear_eq_lem_7998 g).1 _ x.2).2.2.1.posSemidef.dotProduct_mulVec_nonneg v
  have cmp : ∀ (x y : absDef_314 g) v, v ⬝ᵥ matrixMatrixDef_250 y.1 *ᵥ v ≤ 4 * matrixLinearDef_284 x y ^ 4 * (v ⬝ᵥ matrixMatrixDef_250 x.1 *ᵥ v) ∧
      v ⬝ᵥ matrixMatrixDef_250 x.1 *ᵥ v ≤ 4 * matrixLinearDef_284 x y ^ 4 * (v ⬝ᵥ matrixMatrixDef_250 y.1 *ᵥ v) := fun x y v => by
    rw [show matrixLinearDef_284 x y ^ 4 = (matrixLinearDef_284 x y ^ 2) ^ 2 by ring, (det_norm_le_lem_2 x y).1]
    exact ⟨(card_le_lem_1048 x.2 y.2).2.2.1 v, det_card_le_of_matrix_lem_6 (matrixMatrixDef_250 y.1) (matrixMatrixDef_250 x.1) ▸ (card_le_lem_1048 y.2 x.2).2.2.1 v⟩
  refine ⟨fun x => (core_arithmetic_ne_zero_lem_14 x.2).1, fun γ δ x => ?_, fun γ x => ?_, fun x => matrix_eq_lem_1868 x.2, fun x y h => ?_,
    ⟨16 ^ Fintype.card (artinGaloisDef_1040 g), 4 * Fintype.card (artinGaloisDef_1040 g), fun γ x y => ?_⟩, fun y => ?_⟩
  · exact (congrArg det ((((abelian_heights_eq_lem_1568 g).2.1 δ.1).2 x.1 x.2).2 γ.1)).trans (det_mul _ _)
  · refine (mul_self_inj (mul_nonneg (core_arithmetic_ne_zero_lem_14 (γ • x).2).1.le (norm_nonneg _)) (core_arithmetic_ne_zero_lem_14 x.2).1.le).1 ?_
    rw [mul_mul_mul_comm, (core_arithmetic_ne_zero_lem_14 (γ • x).2).2, (core_arithmetic_ne_zero_lem_14 x.2).2, ← hP γ.1 x.1 x.2]
    show 2 ^ g * ((arithmeticAction γ.1.1 x.1).map im).det * _ = _
    ring
  · refine (det_norm_le_lem_2 x y).2.lt_of_ne fun e => h (Subtype.ext ((matrix_linear_eq_lem_7998 g).2.1 x.2 y.2 ?_))
    have := congrArg (J (Fin g) ℝ * ·) ((card_le_lem_1048 x.2 y.2).2.1 (by rw [← (det_norm_le_lem_2 x y).1, ← e, one_pow]))
    simpa only [matrixMatrixDef_250, mul_neg, ← Matrix.mul_assoc, J_squared, neg_mul, one_mul, neg_neg] using this
  · have a1 := (det_norm_le_lem_2 x y).2
    have a2 := (det_norm_le_lem_2 (γ • x) y).2
    have a3 := one_le_pow₀ (n := 4) (one_le_mul_of_one_le_of_one_le a1 a2)
    have polynomial_rings_le_lem_1128 := (card_le_lem_1048 (γ • y).2 y.2).2.2.2 (16 * (matrixLinearDef_284 x y * matrixLinearDef_284 (γ • x) y) ^ 4) (by linarith) fun v => by
      obtain ⟨w, rfl⟩ := (matrix_linear_eq_lem_11196 γ.1).1 v
      have mvpoly_poly_eq_lem_1986 := (cmp (γ • x) y (toR (combinatoricsGraphDef_32 γ.1.1) *ᵥ w)).1
      rw [show _ ⬝ᵥ matrixMatrixDef_250 (γ • x).1 *ᵥ _ = _ from (matrix_linear_eq_lem_11196 γ.1).2 x.1 x.2 w] at mvpoly_poly_eq_lem_1986
      rw [show _ ⬝ᵥ matrixMatrixDef_250 (γ • y).1 *ᵥ _ = _ from (matrix_linear_eq_lem_11196 γ.1).2 y.1 y.2 w]
      exact mvpoly_poly_eq_lem_1986.trans ((mul_le_mul_of_nonneg_left (cmp x y w).2 (by positivity)).trans_eq (by ring))
    rw [← (det_norm_le_lem_2 _ _).1, mul_pow 16, ← pow_mul] at polynomial_rings_le_lem_1128
    exact (le_self_pow₀ (det_norm_le_lem_2 _ _).2 two_ne_zero).trans polynomial_rings_le_lem_1128
  · have hp := ((matrix_linear_eq_lem_7998 g).1 _ y.2).2.2.1
    obtain ⟨C, hC⟩ := (Set.finite_range fun p : artinGaloisDef_1040 g × artinGaloisDef_1040 g => (matrixMatrixDef_250 y.1)⁻¹ p.1 p.1 + 4 * matrixMatrixDef_250 y.1 p.2 p.2).bddAbove
    refine matrix_linear_eq_of_inj_abs_lem (fun (δ : Δ) (p : artinGaloisDef_1040 g × artinGaloisDef_1040 g) => δ.1.1 p.1 p.2)
      (fun γ δ e => Subtype.ext (Subtype.ext (Matrix.ext fun i j => congrFun e (i, j)))) _ C 4 (fun γ => (det_norm_le_lem_2 _ _).2)
      fun γ p => ?_
    have mvpoly_poly_eq_lem_1986 := (cmp (γ • y) y (toR (combinatoricsGraphDef_32 γ.1.1) *ᵥ Pi.single p.2 1)).1
    rw [show _ ⬝ᵥ matrixMatrixDef_250 (γ • y).1 *ᵥ _ = _ from (matrix_linear_eq_lem_11196 γ.1).2 y.1 y.2 _, single_dotProduct, one_mul,
      mulVec_single_one (matrixMatrixDef_250 y.1), col_apply] at mvpoly_poly_eq_lem_1986
    have polynomial_rings_eq_lem_4406 := sum_le_lem_1390 hp (toR (combinatoricsGraphDef_32 γ.1.1) *ᵥ Pi.single p.2 1) p.1
    have polynomial_rings_eq_lem_3516 : (toR (combinatoricsGraphDef_32 γ.1.1) *ᵥ Pi.single p.2 1) p.1 = γ.1.1 p.1 p.2 := by simp [toR, combinatoricsGraphDef_32]
    have polynomial_rings_exists_lem_690 := one_le_pow₀ (n := 4) (det_norm_le_lem_2 (γ • y) y).2
    have core_arithmetic_le_lem_4402 := mul_le_mul_of_nonneg_right (hC ⟨p, rfl⟩) (zero_le_one.trans polynomial_rings_exists_lem_690)
    have val_fld_2500 := le_mul_of_one_le_right (hp.inv.diag_pos (i := p.1)).le polynomial_rings_exists_lem_690
    rw [polynomial_rings_eq_lem_3516] at polynomial_rings_eq_lem_4406
    show _ ≤ C * matrixLinearDef_284 (γ • y) y ^ 4
    linarith

theorem diff_prop_of_diff_on_lem_8 {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ι → E → ℂ) {u : ι → ℝ} (hu : Summable u) {c : E}
    (h : ∀ᶠ x in 𝓝 c, ∀ i, DifferentiableAt ℂ (f i) x ∧ ‖f i x‖ ≤ u i) : DifferentiableAt ℂ (fun x => ∑' i, f i x) c := by
  obtain ⟨r, abelianHeightsDef_526, hr⟩ := Metric.eventually_nhds_iff_ball.1 h
  have r1 := half_pos abelianHeightsDef_526
  have b := fun x hx => hr x (ball_subset_ball (half_le_self abelianHeightsDef_526.le) hx)
  refine (hasFDerivAt_tsum_of_isPreconnected ((hu.add hu).div_const (r / 2)) isOpen_ball
    (convex_ball c (r / 2)).isPreconnected (fun i x hx => (b x hx i).1.hasFDerivAt) (fun i x hx => ?_)
    (mem_ball_self r1) (hu.of_norm_bounded fun i => (b c (mem_ball_self r1) i).2) (mem_ball_self r1)).differentiableAt
  have s := ball_half_subset x hx
  exact norm_fderiv_le_div_of_mapsTo_ball (fun y hy => (hr y (s hy) i).1.differentiableWithinAt)
    (fun y hy => (dist_le_norm_add_norm _ _).trans (add_le_add (hr y (s hy) i).2 (b x hx i).2)) r1
def IsMatrixSumEqPred2 (x : Fin g → Fin g → ℂ) : ArtinGaloisNs1088 g := of fun i j => 2⁻¹ * (x i j + x j i)
theorem polynomial_rings_eq_lem_4414 {x : Fin g → Fin g → ℂ} (h : of x ∈ absDef_314 g) : IsMatrixSumEqPred2 x = of x := Matrix.ext fun i j => by
  have : x j i = x i j := h.1.apply i j
  simp only [IsMatrixSumEqPred2, of_apply, this]
  ring
theorem cont_eventually_lem_8 : Continuous (IsMatrixSumEqPred2 (g := g)) := continuous_matrix fun i j => by
  simp only [IsMatrixSumEqPred2, of_apply]
  fun_prop
theorem mvpoly_poly_eq_lem_102 {c : Fin g → Fin g → ℂ} (h : IsMatrixSumEqPred2 c ∈ absDef_314 g) : ∀ᶠ x in 𝓝 c, IsMatrixSumEqPred2 x ∈ absDef_314 g := by
  have hc : Continuous fun z : (Fin g → Fin g → ℂ) × (Fin g → ℝ) => z.2 ⬝ᵥ (IsMatrixSumEqPred2 z.1).map im *ᵥ z.2 :=
    continuous_snd.dotProduct (((cont_eventually_lem_8.comp continuous_fst).matrix_map continuous_im).matrix_mulVec continuous_snd)
  filter_upwards [(isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun x v => 0 < v ⬝ᵥ (IsMatrixSumEqPred2 x).map im *ᵥ v) fun v core_arithmetic_eq_lem_15176 => (hc.tendsto (c, v)).eventually_const_lt
      (h.2.dotProduct_mulVec_pos (ne_zero_of_mem_unit_sphere ⟨v, core_arithmetic_eq_lem_15176⟩))] with x hx
  have s : (IsMatrixSumEqPred2 x).IsSymm := Matrix.ext fun i j => by simp only [IsMatrixSumEqPred2, transpose_apply, of_apply, add_comm]
  refine ⟨s, PosDef.of_dotProduct_mulVec_pos (s.map im) fun v core_arithmetic_eq_lem_15176 => ?_⟩
  have n := norm_pos_iff.2 core_arithmetic_eq_lem_15176
  have := hx (‖v‖⁻¹ • v) (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n.ne'])
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
  exact (mul_pos_iff_of_pos_left (inv_pos.2 n)).1 ((mul_pos_iff_of_pos_left (inv_pos.2 n)).1 this)
def pm (γ : AbelianHeightsNs14 g ℤ) (σ τ : ArtinGaloisNs1088 g) : ℂ := (-I • ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ +
  (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ - IsPolynomialRingsExistsPred102 σ * den γ τ)).det
theorem diff_matrix_det_eq_lem_4 (γ : IsMultiplicativeSpectrumPoint g) (σ : ArtinGaloisNs1088 g) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : pm γ.1 σ τ = core_arithmetic_eq_lem_134 (arithmeticAction γ.1 τ) σ * (den γ.1 τ).det := by
  rw [core_arithmetic_eq_lem_134, ← det_mul, Matrix.smul_mul, Matrix.sub_mul, arithmeticAction,
    nonsing_inv_mul_cancel_right _ _ (((abelian_heights_eq_lem_1568 g).2.1 γ).2 τ h).1.isUnit, pm]
theorem diff_matrix_det_eq_lem_6 (γ : AbelianHeightsNs14 g ℤ) (σ : ArtinGaloisNs1088 g) : Differentiable ℂ fun x => pm γ σ (IsMatrixSumEqPred2 x) := by
  simp only [pm, den, det_apply', Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, IsMatrixSumEqPred2, of_apply,
    smul_eq_mul]
  fun_prop

structure MatrixLinearNs1340 (Δ : Subgroup (IsMultiplicativeSpectrumPoint g)) (k : ℕ) (f : ArtinGaloisNs1088 g → ℂ) : Prop where
  artin_galois_prop_lem_1672 : IsDiffOnDiffMatrixMemPred f
  inv : ∀ γ ∈ Δ, ∀ τ ∈ absDef_314 g, f (arithmeticAction γ.1 τ) = (den γ.1 τ).det ^ k * f τ
  bdd : ∃ C : ℝ, ∀ τ ∈ absDef_314 g, ‖f τ‖ * polynomial_rings_eq_lem_2 τ ^ k ≤ C
variable {Δ : Subgroup (IsMultiplicativeSpectrumPoint g)} {k l : ℕ} {f f' : ArtinGaloisNs1088 g → ℂ}
theorem MatrixLinearNs1340.const (c : ℂ) : MatrixLinearNs1340 Δ 0 fun _ => c :=
  ⟨differentiableOn_const _, fun _ _ _ _ => by simp, ‖c‖, fun _ _ => by simp⟩
theorem MatrixLinearNs1340.mul (h : MatrixLinearNs1340 Δ k f) (h' : MatrixLinearNs1340 Δ l f') : MatrixLinearNs1340 Δ (k + l) fun τ => f τ * f' τ := by
  obtain ⟨C, hC⟩ := h.bdd
  obtain ⟨C', hC'⟩ := h'.bdd
  refine ⟨h.artin_galois_prop_lem_1672.mul h'.artin_galois_prop_lem_1672, fun γ u τ t => by rw [h.inv γ u τ t, h'.inv γ u τ t]; ring, C * C', fun τ t => ?_⟩
  have := (core_arithmetic_ne_zero_lem_14 t).1
  rw [norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (hC τ t) (hC' τ t) (by positivity) (le_trans (by positivity) (hC τ t))
theorem MatrixLinearNs1340.core_arithmetic_prop_lem_12 (h : MatrixLinearNs1340 Δ k f) (h' : MatrixLinearNs1340 Δ k f') : MatrixLinearNs1340 Δ k fun τ => f τ - f' τ := by
  obtain ⟨C, hC⟩ := h.bdd
  obtain ⟨C', hC'⟩ := h'.bdd
  refine ⟨h.artin_galois_prop_lem_1672.sub h'.artin_galois_prop_lem_1672, fun γ u τ t => by rw [h.inv γ u τ t, h'.inv γ u τ t]; ring, C + C', fun τ t => ?_⟩
  have := mul_le_mul_of_nonneg_right (norm_sub_le (f τ) (f' τ)) (pow_pos (core_arithmetic_ne_zero_lem_14 t).1 k).le
  linarith [hC τ t, hC' τ t]
theorem MatrixLinearNs1340.pow (h : MatrixLinearNs1340 Δ k f) (n : ℕ) : MatrixLinearNs1340 Δ (k * n) fun τ => f τ ^ n := by
  induction n with
  | zero => simpa only [pow_zero, mul_zero] using MatrixLinearNs1340.const 1
  | succ n ih => simpa only [pow_succ, Nat.mul_succ] using ih.mul h

def contDetSumDef (Δ : Subgroup (IsMultiplicativeSpectrumPoint g)) (k : ℕ) (σ τ : ArtinGaloisNs1088 g) : ℂ := ∑' δ : Δ, (core_arithmetic_eq_lem_134 (arithmeticAction δ.1.1 τ) σ * (den δ.1.1 τ).det)⁻¹ ^ k
theorem cont_det_eq_lem_4 : Continuous (polynomial_rings_eq_lem_2 (g := g)) :=
  Real.continuous_sqrt.comp (continuous_const.fun_mul (continuous_id.matrix_map continuous_im).matrix_det)
theorem cont_det_eq_lem_2 (σ : ArtinGaloisNs1088 g) : Continuous fun τ => core_arithmetic_eq_lem_134 τ σ :=
  Continuous.matrix_det (A := fun τ : ArtinGaloisNs1088 g => -I • (τ - IsPolynomialRingsExistsPred102 σ)) (by fun_prop)
theorem matrix_linear_prop_of_norm_lem_8 {σ : ArtinGaloisNs1088 g} (hσ : σ ∈ absDef_314 g) (h0 : ∀ δ : Δ, ∀ τ ∈ absDef_314 g, pm δ.1.1 σ τ ≠ 0)
    (h : ∀ R : ℝ, ∃ u : Δ → ℝ, Summable u ∧ ∀ τ ∈ absDef_314 g, ‖core_arithmetic_eq_lem_134 τ σ‖ / (polynomial_rings_eq_lem_2 τ * polynomial_rings_eq_lem_2 σ) ≤ R → ∀ δ : Δ,
      ‖(pm δ.1.1 σ τ)⁻¹ ^ k‖ * (polynomial_rings_eq_lem_2 τ * polynomial_rings_eq_lem_2 σ) ^ k ≤ u δ) : IsDiffOnDiffMatrixMemPred (contDetSumDef Δ k σ) := fun c hc => by
  have c1 : IsMatrixSumEqPred2 c ∈ absDef_314 g := by
    rw [polynomial_rings_eq_lem_4414 hc]
    exact hc
  have n1 : Continuous fun x : Fin g → Fin g → ℂ => polynomial_rings_eq_lem_2 (IsMatrixSumEqPred2 x) * polynomial_rings_eq_lem_2 σ := (cont_det_eq_lem_4.comp' cont_eventually_lem_8).fun_mul continuous_const
  have polynomial_rings_not_lem_24 := mul_pos (core_arithmetic_ne_zero_lem_14 c1).1 (core_arithmetic_ne_zero_lem_14 hσ).1
  have convexMeasureDef_106 : Tendsto (fun x => ‖core_arithmetic_eq_lem_134 (IsMatrixSumEqPred2 x) σ‖ / (polynomial_rings_eq_lem_2 (IsMatrixSumEqPred2 x) * polynomial_rings_eq_lem_2 σ)) (𝓝 c) (𝓝 (‖core_arithmetic_eq_lem_134 (IsMatrixSumEqPred2 c) σ‖ / (polynomial_rings_eq_lem_2 (IsMatrixSumEqPred2 c) * polynomial_rings_eq_lem_2 σ))) :=
    (((cont_det_eq_lem_2 σ).comp' cont_eventually_lem_8).norm.tendsto c).div (n1.tendsto c) polynomial_rings_not_lem_24.ne'
  obtain ⟨u, hu, h1⟩ := h (‖core_arithmetic_eq_lem_134 (IsMatrixSumEqPred2 c) σ‖ / (polynomial_rings_eq_lem_2 (IsMatrixSumEqPred2 c) * polynomial_rings_eq_lem_2 σ) + 1)
  have d := diff_prop_of_diff_on_lem_8 (fun (δ : Δ) x => (pm δ.1.1 σ (IsMatrixSumEqPred2 x))⁻¹ ^ k) (hu.div_const ((polynomial_rings_eq_lem_2 (IsMatrixSumEqPred2 c) * polynomial_rings_eq_lem_2 σ / 2) ^ k)) (c := c) (by
    filter_upwards [mvpoly_poly_eq_lem_102 c1, convexMeasureDef_106.eventually_le_const (lt_add_one _),
      (n1.tendsto c).eventually_const_le (half_lt_self polynomial_rings_not_lem_24)] with x x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 δ
    refine ⟨((diff_matrix_det_eq_lem_6 δ.1.1 σ x).fun_inv (h0 δ _ x1)).fun_pow k, (le_div_iff₀ (pow_pos (half_pos polynomial_rings_not_lem_24) k)).2 ?_⟩
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos polynomial_rings_not_lem_24).le core_arithmetic_le_lem_5916 k) (norm_nonneg _)).trans (h1 _ x1 core_arithmetic_le_lem_5742 δ))
  have e : ∀ x, of x ∈ absDef_314 g → contDetSumDef Δ k σ (of x) = ∑' δ : Δ, (pm δ.1.1 σ (IsMatrixSumEqPred2 x))⁻¹ ^ k := fun x hx =>
    tsum_congr fun δ => by rw [polynomial_rings_eq_lem_4414 hx, diff_matrix_det_eq_lem_4 δ.1 σ hx]
  exact d.differentiableWithinAt.congr e (e c hc)
theorem matrix_linear_eventually_lem_24 (hP : IsDetNormMemPred g) (Δ : Subgroup (IsMultiplicativeSpectrumPoint g)) (y : absDef_314 g) : ∀ᶠ k in atTop, MatrixLinearNs1340 Δ k (contDetSumDef Δ k y.1) := by
  have K := card_eq_lem_12 hP Δ
  obtain ⟨m, hm⟩ := K.exp_norm_exists_lem_6 y
  obtain ⟨m', hm'⟩ := K.core_arithmetic_eq_lem_244 y
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop m'] with k linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  refine ⟨matrix_linear_prop_of_norm_lem_8 y.2 (fun δ τ t => ?_) fun R => (hm R).imp fun u h => ⟨h.1, fun τ t b δ => ?_⟩,
    fun γ u τ t => K.schemes_curves_eq_lem_2 k y ⟨τ, t⟩ ⟨γ, u⟩, (hm' k linear_recurrence_eq_lem_500).imp fun C h τ t => h ⟨τ, t⟩⟩
  · rw [diff_matrix_det_eq_lem_4 δ.1 y.1 t]
    exact mul_ne_zero (K.coeff_ne_zero_of_val_lem ⟨_, polynomial_rings_mem_lem_578 δ.1 t⟩ y) (K.mvpoly_poly_matrix_exists_lem_12 δ ⟨τ, t⟩)
  · rw [diff_matrix_det_eq_lem_4 δ.1 y.1 t]
    exact h.2 k linear_recurrence_eq_lem_486 ⟨τ, t⟩ b δ

theorem sum_exists_lem_6 (hP : IsDetNormMemPred g) (Δ : Subgroup (IsMultiplicativeSpectrumPoint g)) {y : ArtinGaloisNs1088 g} (hy : y ∈ absDef_314 g) {T : Set (ArtinGaloisNs1088 g)} (hT : T.Finite) :
    (∀ t ∈ T, t ∈ absDef_314 g ∧ ∀ δ ∈ Δ, arithmeticAction δ.1 y ≠ t) → ∃ k f, MatrixLinearNs1340 Δ k f ∧ f y ≠ 0 ∧ ∀ t ∈ T, f t = 0 := by
  induction T, hT using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨0, _, .const 1, one_ne_zero, nofun⟩
  | @insert t T _ _ ih =>
    intro h
    obtain ⟨⟨t1, t2⟩, h⟩ := Set.forall_mem_insert.1 h
    obtain ⟨k, f, f1, f2, linear_recurrence_eq_lem_228⟩ := ih h
    obtain ⟨e, e0, he⟩ := (card_eq_lem_12 hP Δ).sum_exists_lem_6 ⟨y, hy⟩ ⟨t, t1⟩ fun δ x => t2 δ.1 δ.2 (congrArg Subtype.val x)
    obtain ⟨m, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := (he.and ((tendsto_id.const_mul_atTop' e0).eventually
      ((matrix_linear_eventually_lem_24 hP Δ ⟨y, hy⟩).and (matrix_linear_eventually_lem_24 hP Δ ⟨t, t1⟩)))).exists
    exact ⟨_, _, (((MatrixLinearNs1340.const (contDetSumDef Δ (e * m) t t)).mul log_sum_prod_exists_lem).core_arithmetic_prop_lem_12 ((MatrixLinearNs1340.const (contDetSumDef Δ (e * m) y t)).mul abelian_heights_eq_lem_2914)).mul f1,
      mul_ne_zero m1 f2, Set.forall_mem_insert.2 ⟨mul_eq_zero_of_left (sub_eq_zero.2 (mul_comm _ _)) _,
        fun x hx => mul_eq_zero_of_right _ (linear_recurrence_eq_lem_228 x hx)⟩⟩

end CoreArithmeticNs192.MatrixLinearNs1270
