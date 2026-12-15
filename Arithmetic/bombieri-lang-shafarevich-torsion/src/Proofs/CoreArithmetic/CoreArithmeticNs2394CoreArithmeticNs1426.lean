import Proofs.CoreArithmetic.GRingPolynomialRings562
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.CoreArithmeticNs2394
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MatrixLinearNs2372.ComplexAnalyticNs108.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section IsNormAbsLtPred
variable {R : Type} [NormedCommRing R] [NormOneClass R]
def CoreArithmeticNs1426 (K : ℝ) (E : Module.End R (PlacedSiteTensor g R)) : Prop := ∀ μ y, AbelianHeightsNs314 μ y → AbelianHeightsNs314 (K * μ) (E y)
omit [NormOneClass R] in
theorem CoreArithmeticNs1426.mono {K K' : ℝ} {E : Module.End R (PlacedSiteTensor g R)} (h : CoreArithmeticNs1426 K E) (hK : K ≤ K') : CoreArithmeticNs1426 K' E :=
  fun μ y hy p q => (h μ y hy p q).trans (mul_le_mul_of_nonneg_right hK ((norm_nonneg _).trans (hy p q)))
omit [NormOneClass R] in
theorem CoreArithmeticNs1426.mul {K K' : ℝ} {E E' : Module.End R (PlacedSiteTensor g R)} (h : CoreArithmeticNs1426 K E) (h' : CoreArithmeticNs1426 K' E') : CoreArithmeticNs1426 (K * K') (E * E') :=
  fun μ y hy => by rw [mul_assoc]; exact h _ _ (h' μ y hy)
omit [NormOneClass R] in
theorem CoreArithmeticNs1426.add {K K' : ℝ} {E E' : Module.End R (PlacedSiteTensor g R)} (h : CoreArithmeticNs1426 K E) (h' : CoreArithmeticNs1426 K' E') : CoreArithmeticNs1426 (K + K') (E + E') :=
  fun μ y hy => by rw [add_mul]; exact artin_galois_le_lem_500 (h μ y hy) (h' μ y hy)
omit [NormOneClass R] in
theorem CoreArithmeticNs1426.core_arithmetic_prop_lem_12 {K K' : ℝ} {E E' : Module.End R (PlacedSiteTensor g R)} (h : CoreArithmeticNs1426 K E) (h' : CoreArithmeticNs1426 K' E') : CoreArithmeticNs1426 (K + K') (E - E') :=
  fun μ y hy => by rw [add_mul]; exact matrix_eq_lem_338 (h μ y hy) (h' μ y hy)
omit [NormOneClass R] in
theorem CoreArithmeticNs1426.smul {K : ℝ} {E : Module.End R (PlacedSiteTensor g R)} (h : CoreArithmeticNs1426 K E) (r : R) : CoreArithmeticNs1426 (‖r‖ * K) (r • E) :=
  fun μ y hy p q => by
    rw [mul_assoc]
    exact (norm_mul_le r (E y p q)).trans (mul_le_mul_of_nonneg_left (h μ y hy p q) (norm_nonneg _))
omit [NormOneClass R] in
theorem card_eq_lem_120 : CoreArithmeticNs1426 1 (1 : Module.End R (PlacedSiteTensor g R)) := fun μ y hy => by rwa [one_mul]
theorem card_eq_lem_638 {a : ℝ} {x : AbelianHeightsNs14 g R} (h : AbelianHeightsNs314 a x) : CoreArithmeticNs1426 (4 * Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g) * a) (complexAnalyticDef_62 x x) :=
  fun μ y hy => artin_galois_le_lem_50 (matrix_eq_lem_338 (norm_le_lem_362 (core_arithmetic_prop_lem_3442 h) hy) (norm_le_lem_362 hy (core_arithmetic_prop_lem_3442 h))) (le_of_eq (by ring))
end IsNormAbsLtPred

theorem core_arithmetic_eq_lem_18116 {K : ℝ} {E : Module.End ℂ (PlacedSiteTensor g ℂ)} (h : CoreArithmeticNs1426 K E) : CoreArithmeticNs1426 ((K + 4) ^ 3) (polynomialRingsDef_288 E) := by
  have h0 : CoreArithmeticNs1426 (K + 4) E := h.mono (by linarith)
  have h1 : CoreArithmeticNs1426 (K + 4) (E - (2 * I) • 1) := (h.core_arithmetic_prop_lem_12 (card_eq_lem_120.smul _)).mono (by simp; norm_num)
  have h2 : CoreArithmeticNs1426 (K + 4) (E - (4 * I) • 1) := (h.core_arithmetic_prop_lem_12 (card_eq_lem_120.smul _)).mono (by simp)
  exact ((h0.mul h1).mul h2).mono (le_of_eq (by ring))

theorem core_arithmetic_eq_lem_16906 {R : Type} [CommRing R] (a b : AbelianHeightsNs14 g R) :
    complexAnalyticDef_62 a a * complexAnalyticDef_62 b b - complexAnalyticDef_62 b b * complexAnalyticDef_62 a a = complexAnalyticDef_62 (a * b - b * a) (a * b - b * a) := by
  ext1 y
  simp only [LinearMap.sub_apply, Module.End.mul_apply, core_arithmetic_eq_lem_20202, core_arithmetic_eq_lem_5070]
  noncomm_ring
theorem matrix_eq_lem_120 {R : Type} [CommRing R] (r : R) (a : AbelianHeightsNs14 g R) : complexAnalyticDef_62 (r • a) (r • a) = r • complexAnalyticDef_62 a a := by
  ext1 y
  simp only [LinearMap.smul_apply, core_arithmetic_eq_lem_20202, core_arithmetic_eq_lem_1564, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
theorem core_arithmetic_eq_lem_7432 (a : AbelianHeightsNs14 g ℝ) (y : PlacedSiteTensor g ℝ) : complexAnalyticDef_62 (toC a) (toC a) (y.map ofReal) = (complexAnalyticDef_62 a a y).map ofReal := by
  have h : (complexAnalyticDef_68 a).map ofReal = complexAnalyticDef_68 (toC a) := core_arithmetic_eq_lem_6818 ofRealHom a
  have m : ∀ u v : PlacedSiteTensor g ℝ, (u * v).map ofReal = u.map ofReal * v.map ofReal :=
    fun u v => Matrix.map_mul (f := ofRealHom)
  rw [core_arithmetic_eq_lem_20202, core_arithmetic_eq_lem_20202, ← h, ← m, ← m]
  ext p q
  simp

def MatrixLinearNs476 (τ : ArtinGaloisNs1088 g) : AbelianHeightsNs14 g ℂ := fromBlocks ((-I) • 1) ((2 * I) • τ) 0 (I • 1)

theorem matrix_eq_zero_lem_208 (τ : ArtinGaloisNs1088 g) : MatrixLinearNs476 τ * MatrixLinearNs476 τ = -1 := by
  rw [MatrixLinearNs476, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
    smul_zero, add_zero, zero_add, smul_smul, ← add_smul, neg_zero]
  congr 1
  · rw [neg_mul_neg, I_mul_I, neg_one_smul]
  · rw [show 2 * I * -I + I * (2 * I) = 0 by ring, zero_smul]
  · rw [I_mul_I, neg_one_smul]

theorem core_arithmetic_mem_lem_622 {τ : ArtinGaloisNs1088 g} (h : τ.IsSymm) : PolynomialRingsNs660 (MatrixLinearNs476 τ) := by
  rw [PolynomialRingsNs660, MatrixLinearNs476, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
  simp [h.eq]

theorem core_arithmetic_eq_lem_4564 (l1 : coefficientNorm) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    MatrixLinearNs476 τ * toC (artinGaloisDef_132 τ) - toC (artinGaloisDef_132 τ) * MatrixLinearNs476 τ = (2 * I) • (toC (artinGaloisDef_132 τ) - MatrixLinearNs476 τ) := by
  obtain ⟨-, mvpoly_poly_submodule_exists_lem_6, -, -, hc⟩ := (l1 g).1 τ hτ
  have h1 : toC (artinGaloisDef_132 τ) * fromRows τ (1 : ArtinGaloisNs1088 g) = I • fromRows τ (1 : ArtinGaloisNs1088 g) := (hc _).2 rfl
  have h2 : MatrixLinearNs476 τ + I • 1 = fromRows τ (1 : ArtinGaloisNs1088 g) * fromCols (0 : ArtinGaloisNs1088 g) ((2 * I) • (1 : ArtinGaloisNs1088 g)) := by
    rw [fromRows_mul_fromCols, MatrixLinearNs476, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add]
    simp [two_mul, add_smul, Matrix.mul_add]
  have h3 : toC (artinGaloisDef_132 τ) * (MatrixLinearNs476 τ + I • 1) = I • (MatrixLinearNs476 τ + I • 1) := by
    rw [h2, ← Matrix.mul_assoc, h1, Matrix.smul_mul]
  have matrix_eq_zero_lem_168 : (J (Fin g) ℝ).map ofReal = J (Fin g) ℂ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [J, Matrix.one_apply, apply_ite]
  have h4 : (toC (artinGaloisDef_132 τ))ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * toC (artinGaloisDef_132 τ) = 0 := by
    have := congrArg ofRealHom.mapMatrix (show (artinGaloisDef_132 τ)ᵀ * J (Fin g) ℝ + J (Fin g) ℝ * artinGaloisDef_132 τ = 0 from mvpoly_poly_submodule_exists_lem_6)
    rw [map_add, map_mul, map_mul, map_zero] at this
    rw [← matrix_eq_zero_lem_168]
    exact this
  have h5 : (MatrixLinearNs476 τ)ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * MatrixLinearNs476 τ = 0 := core_arithmetic_mem_lem_622 hτ.1
  have h_le_hyp_4674 : J (Fin g) ℂ * J (Fin g) ℂ = -1 := J_squared _ _
  generalize toC (artinGaloisDef_132 τ) = a at *
  generalize MatrixLinearNs476 τ = b at *
  generalize J (Fin g) ℂ = w at *
  have core_arithmetic_eq_lem_23628 : a * b = I • (b - a) - 1 := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, smul_add, smul_smul, I_mul_I, neg_one_smul] at h3
    rw [smul_sub, eq_sub_of_add_eq h3]
    abel
  have h7 : bᵀ * aᵀ * w = I • (bᵀ * w - aᵀ * w) - w := by
    rw [← transpose_mul, core_arithmetic_eq_lem_23628, transpose_sub, transpose_smul, transpose_sub, transpose_one, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul]
  rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_left h4, Matrix.mul_neg, ← Matrix.mul_assoc,
    eq_neg_of_add_eq_zero_left h5] at h7
  have h_dvd_hyp_98 : b * a = I • (a - b) - 1 := by
    have h_eq_hyp_32 := congrArg (fun z => -(w * z)) h7
    simp only [Matrix.neg_mul, neg_neg, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_neg, ← Matrix.mul_assoc, h_le_hyp_4674,
      Matrix.one_mul] at h_eq_hyp_32
    rw [h_eq_hyp_32]
    module
  rw [core_arithmetic_eq_lem_23628, h_dvd_hyp_98]
  module

def CoreArithmeticNs2824 {m n : Type} (M : complexAnalyticDef_90 g → Matrix m n ℂ) : Prop := ∀ p q, Differentiable ℂ fun w => M w p q
theorem CoreArithmeticNs2824.mul {m n k : Type} [Fintype n] {M : complexAnalyticDef_90 g → Matrix m n ℂ} {N : complexAnalyticDef_90 g → Matrix n k ℂ} (h : CoreArithmeticNs2824 M) (h' : CoreArithmeticNs2824 N) :
    CoreArithmeticNs2824 fun w => M w * N w := fun p q => by
  simp only [Matrix.mul_apply]
  exact Differentiable.fun_sum fun i _ => (h p i).mul (h' i q)
theorem core_arithmetic_le_lem_3724 : CoreArithmeticNs2824 (sym : complexAnalyticDef_90 g → ArtinGaloisNs1088 g) := fun i j => by
  by_cases h : i ≤ j
  · simp only [sym, of_apply, dif_pos h]; exact differentiable_apply _
  · simp only [sym, of_apply, dif_neg h]; exact differentiable_apply _
theorem core_arithmetic_eq_lem_14406 : CoreArithmeticNs2824 fun w : complexAnalyticDef_90 g => complexAnalyticDef_68 (MatrixLinearNs476 (sym w)) := by
  have h : CoreArithmeticNs2824 fun w : complexAnalyticDef_90 g => MatrixLinearNs476 (sym w) := by
    rintro (i | i) (j | j)
    · exact differentiable_const _
    · exact (core_arithmetic_le_lem_3724 i j).const_mul (2 * I)
    · exact differentiable_const _
    · exact differentiable_const _
  exact fun p q => ((h p.1 q.1).mul_const _).sub ((h q.2 p.2).const_mul _)
theorem CoreArithmeticNs2824.matrix_linear_eq_lem_192 {y : complexAnalyticDef_90 g → PlacedSiteTensor g ℂ} (h : CoreArithmeticNs2824 y) (r : ℂ) :
    CoreArithmeticNs2824 fun w => (complexAnalyticDef_62 (MatrixLinearNs476 (sym w)) (MatrixLinearNs476 (sym w)) - r • 1 : Module.End ℂ (PlacedSiteTensor g ℂ)) (y w) :=
  fun p q => ((core_arithmetic_eq_lem_14406.mul h p q).sub (h.mul core_arithmetic_eq_lem_14406 p q)).sub ((h p q).const_mul r)

theorem core_arithmetic_eq_lem_23512 : IsPolynomialRingsEqPred764 := by
  intro l1 matrix_linear_le_lem_506 _ ⟨r₀, r₁, ops⟩ g
  obtain ⟨C, hC, hE⟩ := matrix_linear_le_lem_506 g
  set m : ℝ := (Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g) : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  obtain ⟨c, hc⟩ := core_arithmetic_le_lem_288 ((8 * m * C + 4) ^ 4 * (1 + ‖r₀‖ + ‖r₁‖)) 8
  refine ⟨c, fun y => ⟨fun w => polynomialRingsDef_288 (complexAnalyticDef_62 (MatrixLinearNs476 (sym w)) (MatrixLinearNs476 (sym w))) (y.map ofReal), ?_, fun w hw => ?_⟩⟩
  · have h0 : CoreArithmeticNs2824 fun _ : complexAnalyticDef_90 g => y.map ofReal := fun _ _ => differentiable_const _
    have h1 := (h0.matrix_linear_eq_lem_192 (4 * I)).matrix_linear_eq_lem_192 (2 * I)
    exact fun p q => (core_arithmetic_eq_lem_14406.mul h1 p q).sub (h1.mul core_arithmetic_eq_lem_14406 p q)
  change (complexAnalyticDef_62 (artinGaloisDef_132 (sym w)) (artinGaloisDef_132 (sym w)) y = 0 → _) ∧ ∀ B μ : ℝ, 2 ≤ B → AbelianHeightsNs314 B (artinGaloisDef_132 (sym w)) →
    _ ∧ (_ → AbelianHeightsNs314 _ ((complexAnalyticDef_62 (artinGaloisDef_132 (sym w)) (artinGaloisDef_132 (sym w)) ^ 2) y))
  have hτ : sym w ∈ absDef_314 g := hw
  beta_reduce
  generalize sym w = τ at hτ
  have hsq : toC (artinGaloisDef_132 τ) * toC (artinGaloisDef_132 τ) = -1 := by
    have := congrArg ofRealHom.mapMatrix ((l1 g).1 τ hτ).1
    rw [map_mul, map_neg, map_one] at this
    exact this
  have hb := core_arithmetic_eq_lem_16906 (MatrixLinearNs476 τ) (toC (artinGaloisDef_132 τ))
  rw [core_arithmetic_eq_lem_4564 l1 hτ, matrix_eq_lem_120, core_arithmetic_eq_zero_lem_842] at hb
  have hr := core_arithmetic_eq_lem_7432 (artinGaloisDef_132 τ)
  have matrix_linear_le_lem_2040 : ∀ B, AbelianHeightsNs314 B (artinGaloisDef_132 τ) → CoreArithmeticNs1426 (4 * m * B) (complexAnalyticDef_62 (toC (artinGaloisDef_132 τ)) (toC (artinGaloisDef_132 τ))) := fun B h => card_eq_lem_638 (core_arithmetic_iff_of_matrix_lem_22.2 h)
  have witt_subspace_eq_lem_336 := core_arithmetic_eq_zero_lem_922 _ hsq
  have core_arithmetic_exists_lem_182 := core_arithmetic_eq_zero_lem_922 _ (matrix_eq_zero_lem_208 τ)
  have polynomial_rings_le_lem_1078 : ∀ B, AbelianHeightsNs314 B (MatrixLinearNs476 τ) → CoreArithmeticNs1426 (4 * m * B) (complexAnalyticDef_62 (MatrixLinearNs476 τ) (MatrixLinearNs476 τ)) := fun B h => card_eq_lem_638 h
  generalize complexAnalyticDef_62 (toC (artinGaloisDef_132 τ)) (toC (artinGaloisDef_132 τ)) = D at *
  generalize complexAnalyticDef_62 (MatrixLinearNs476 τ) (MatrixLinearNs476 τ) = E at *
  generalize complexAnalyticDef_62 (artinGaloisDef_132 τ) (artinGaloisDef_132 τ) = D₀ at *
  have linear_recurrence_eq_lem_486 := ops _ E D witt_subspace_eq_lem_336 (by rw [← neg_sub D E, smul_neg, ← hb]; noncomm_ring)
  have linear_recurrence_eq_lem_500 := ops _ D E core_arithmetic_exists_lem_182 (by rw [← hb]; noncomm_ring)
  have linear_recurrence_eq_lem_320 : polynomialRingsDef_288 D (y.map ofReal) = (D₀ (D₀ (D₀ y))).map ofReal - (6 * I) • (D₀ (D₀ y)).map ofReal -
      (8 : ℂ) • (D₀ y).map ofReal := by
    simp only [polynomialRingsDef_288, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
      map_smul, hr, smul_sub, smul_smul]
    rw [show (8 : ℂ) = -(4 * I * (2 * I)) by linear_combination 8 * I_sq]
    module
  refine ⟨fun h => ?_, fun B μ hB matrix_eq_zero_lem_168 => ?_⟩
  · have z : (0 : PlacedSiteTensor g ℝ).map ofReal = 0 := Matrix.map_zero _ ofReal_zero
    rw [linear_recurrence_eq_lem_486, Module.End.mul_apply, linear_recurrence_eq_lem_320, h, map_zero, map_zero, z, smul_zero, smul_zero, sub_zero, sub_zero, map_zero]
  have val_fld_2436 : 1 ≤ B ^ 2 := by nlinarith
  have hCB : 1 ≤ C * B ^ 2 := by nlinarith
  have h_eq_hyp_1930 := (hE τ hτ).2.1 B (by linarith) matrix_eq_zero_lem_168
  have h_step_hyp_25520 : AbelianHeightsNs314 (2 * (C * B ^ 2)) (MatrixLinearNs476 τ) := by
    have e : ∀ (r : ℂ) (i j : Fin g), ‖r‖ = 1 → ‖(r • (1 : ArtinGaloisNs1088 g)) i j‖ ≤ 2 * (C * B ^ 2) := fun r i j hr => by
      rw [Matrix.smul_apply, norm_smul, hr, one_mul]
      exact (matrix_lt_lem_32 i j).trans (by linarith)
    rintro (i | i) (j | j)
    · exact e _ i j (by simp)
    · change ‖2 * I * τ i j‖ ≤ _
      rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_ofNat]
      linarith [h_eq_hyp_1930 i j]
    · change ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]; linarith
    · exact e _ i j (by simp)
  set K : ℝ := 4 * m * (2 * (C * B ^ 2)) with hK
  have hK0 : 0 ≤ K := by positivity
  have h_step_hyp_49314 : CoreArithmeticNs1426 K E := polynomial_rings_le_lem_1078 _ h_step_hyp_25520
  have h_step_hyp_41280 : CoreArithmeticNs1426 K D := matrix_linear_le_lem_2040 _ (artin_galois_le_lem_50 matrix_eq_zero_lem_168 (by nlinarith))
  have hK1 : (K + 4) ^ 4 * (1 + ‖r₀‖ + ‖r₁‖) ≤ B ^ c := by
    refine le_trans ?_ (hc B hB)
    have h1 : K + 4 ≤ (8 * m * C + 4) * B ^ 2 := by rw [hK]; nlinarith
    have h2 := pow_le_pow_left₀ (by linarith) h1 4
    rw [mul_pow, ← pow_mul] at h2
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have n0 := norm_nonneg r₀
  have n1 := norm_nonneg r₁
  have h_mvpoly_poly_eq_hyp_2 : 0 ≤ (K + 4) ^ 3 := by positivity
  refine ⟨fun hy => ((core_arithmetic_eq_lem_18116 h_step_hyp_49314).mono (le_trans ?_ hK1)) μ _ (core_arithmetic_iff_of_matrix_lem_22.2 hy), fun hF p q => ?_⟩
  · rw [pow_succ (K + 4) 3, mul_assoc]
    exact le_mul_of_one_le_right h_mvpoly_poly_eq_hyp_2 (by nlinarith)
  · have core_arithmetic_le_lem_1400 := ((core_arithmetic_eq_lem_18116 h_step_hyp_41280).mul ((card_eq_lem_120.smul r₀).add (h_step_hyp_49314.smul r₁))).mono (K' := B ^ c) (le_trans (by
      rw [pow_succ (K + 4) 3, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) h_mvpoly_poly_eq_hyp_2) hK1)
    have h1 := core_arithmetic_le_lem_1400 μ _ hF p q
    rw [← Module.End.mul_apply, ← linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320] at h1
    refine le_trans ?_ ((abs_im_le_norm _).trans h1)
    rw [pow_two, Module.End.mul_apply]
    simp [abs_mul]
    linarith [abs_nonneg (D₀ (D₀ y) p q)]

end MatrixLinearNs2372.ComplexAnalyticNs108.CoreArithmeticNs2394
