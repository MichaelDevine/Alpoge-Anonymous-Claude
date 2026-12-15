import Proofs.CoreArithmetic.RCoreArithmeticEqPart4

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.R
open Matrix Complex PureShimura.L
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 artinGaloisDef_1040 absDef_314 artinGaloisDef_132 matrixDef_792 matrixDef_106 toR combinatoricsGraphDef_32 matrixMatrixDef_80 PolynomialRingsNs660 IsPolynomialRingsExistsPred102 matrix_linear_eq_lem_7998 abelian_heights_eq_lem_1568)
open MatrixLinearNs2372.CoreArithmeticNs4000 (matrixMatrixDef_14)
open W (CombinatoricsGraphNs186 CoreArithmeticNs86 SchemesCurvesNs450 artin_galois_iff_lem_86 coreArithmeticDef_224 MatrixLinearReductionNs IsPolynomialRingsNeZeroPred IsMatrixMatrixExistsPred24)
open CombinatoricsGraphNs1064 (matrixMatrixDef_4 tensorKronecker IsAbsPropPred2)
open AbelianHeightsNs16 (matrix_norm_sum_eq_lem)
open W (IsMultiplicativeSpectrumPoint)
open MatrixLinearNs2372.MatrixLinearNs1854.T (matrix_eq_lem_2440 matrix_mem_lem_2)
variable {D : PolynomialRingsNs280} {g B : ℕ} {q : ℚ} {l : CoreArithmeticNs1920 D.n ℚ} {r : Fin D.n → AbelianHeightsNs14 g ℚ} {τ : IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {B₀ : MatrixLinearNs718 D.L D.y₀}
  {T : ℝ} {σ : ArtinGaloisNs1088 g}

abbrev matrix_linear_eq_of_matrix_lem_1332 : Subring ℂ := (integralClosure ℤ ℂ).toSubring
section
variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {P P' : Matrix ι ι ℤ} {H : Matrix ι ι ℂ}
theorem matrix_linear_le_lem_1822 {Q : Matrix ι ι ℝ} (h : Q.PosSemidef) (u v : ι → ℝ) : (u ⬝ᵥ Q *ᵥ v) ^ 2 ≤ u ⬝ᵥ Q *ᵥ u * v ⬝ᵥ Q *ᵥ v := by
  have s : v ⬝ᵥ Q *ᵥ u = u ⬝ᵥ Q *ᵥ v := by rw [dotProduct_mulVec, ← mulVec_transpose, show Qᵀ = Q from h.1, dotProduct_comm]
  have := discrim_le_zero (a := u ⬝ᵥ Q *ᵥ u) (b := 2 * u ⬝ᵥ Q *ᵥ v) (c := v ⬝ᵥ Q *ᵥ v) fun t => by
    have := h.dotProduct_mulVec_nonneg (t • u + v)
    simp only [star_trivial, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      s] at this
    linarith
  rw [discrim] at this
  linarith
theorem det_eq_of_matrix_lem_12 (F F' : Matrix ι d ℂ) (K M : Matrix ι ι ℂ) (U U' : Matrix d d ℂ) :
    ((F * U)ᴴ * K * (M * (F' * U'))).det = star U.det * (Fᴴ * K * (M * F')).det * U'.det := by
  rw [← det_conjTranspose, ← det_mul, ← det_mul, conjTranspose_mul]
  simp only [Matrix.mul_assoc]
theorem matrix_card_exists_lem (e : P * P' = 1) {M : Matrix ι d ℂ} : coreArithmeticDef_2886 P * (coreArithmeticDef_2886 P' * M) = M := by
  rw [← Matrix.mul_assoc, ← map_mul, e, map_one, Matrix.one_mul]
theorem matrix_linear_iff_of_submodule_lem_24 (s : CoreArithmeticNs3798 T P P' H) (e : P * P' = 1) : ∃ d : ℕ, 0 < d ∧ ∀ T' : ℝ, T ≤ T' → 2 ≤ T' → Fintype.card ι ≤ T' →
    MatrixLinearNs206 T' 4 ((2 * d ^ 2 : ℂ) • (coreArithmeticDef_2886 P' * coreArithmeticDef_2384 H * coreArithmeticDef_2886 P)) ∧ MatrixLinearNs206 T' 4 ((2 * d ^ 2 : ℂ) • (coreArithmeticDef_2886 P' * coreArithmeticDef_1290 H * coreArithmeticDef_2886 P)) := by
  obtain ⟨-, d, d0, d1, d2⟩ := s
  refine ⟨d, d0, fun T' k t c => ?_⟩
  replace d2 : MatrixLinearNs206 T' 1 _ := fun i j => W.MatrixLinearNs852.mono (d2 i j) (by rwa [pow_one, pow_one])
  have e' : coreArithmeticDef_2886 P * coreArithmeticDef_2886 P' = 1 := by rw [← map_mul, e, map_one]
  have a : ∀ n : ℤ, |(n : ℝ)| ≤ T' ^ 1 → MatrixLinearNs206 T' 4 (_ * _ + (n : ℂ) • _) := fun n h i j =>
    matrix_linear_le_lem_250 t (d2.mul t c d2 i j) (mvpoly_poly_ideal_exists_lem_42 t (schemes_curves_eq_lem_22 t (hint n h) (d2 i j)))
  rw [← core_arithmetic_eq_lem_17558 e', ← core_arithmetic_eq_lem_15668 e']
  generalize coreArithmeticDef_2886 P' * H * coreArithmeticDef_2886 P = X at a
  constructor
  · convert a (-d) (by simpa using d1.trans k) using 1
    rw [coreArithmeticDef_2384]; push_cast; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)
  · convert a d (by simpa using d1.trans k) using 1
    rw [coreArithmeticDef_1290]; push_cast; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)
theorem matrixLinearDef_1116 {F : Matrix ι d ℂ} {L : Matrix d ι ℂ} (h : (L * F).det ≠ 0) (p : coreArithmeticDef_2384 H = F * ((L * F)⁻¹ * L)) (s : CoreArithmeticNs3798 T P P' H) (e : P * P' = 1) :
    ∃ U : Matrix d d ℂ, U.det ≠ 0 ∧ ComplexAnalyticNs196 sum_iff_lem.toSubring (F * U) ∧ ∀ T' : ℝ, T ≤ T' → 2 ≤ T' → Fintype.card ι ≤ T' →
      MatrixLinearNs206 T' 4 (coreArithmeticDef_2886 P' * (F * U)) := by
  obtain ⟨d, d0, k⟩ := matrix_linear_iff_of_submodule_lem_24 s e
  obtain ⟨I, hI⟩ := det_ne_zero_of_lin_indep_lem (L := L * coreArithmeticDef_2886 P) (F := coreArithmeticDef_2886 P' * F) (by rwa [Matrix.mul_assoc, matrix_card_exists_lem e])
  have a : F * ((2 * d ^ 2 : ℂ) • ((L * F)⁻¹ * (L * coreArithmeticDef_2886 P).submatrix id I)) = (2 * d ^ 2 : ℂ) • (coreArithmeticDef_2384 H * coreArithmeticDef_2886 P).submatrix id I := by
    rw [Matrix.mul_smul, p, Matrix.mul_assoc, Matrix.mul_assoc]; rfl
  refine ⟨(2 * d ^ 2 : ℂ) • ((L * F)⁻¹ * (L * coreArithmeticDef_2886 P).submatrix id I), by simp [hI, h, d0.ne'], ?_, fun T' linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 i j => ?_⟩ <;> rw [a]
  · exact fun i j => mul_mem (mul_mem (ofNat_mem _ 2) (pow_mem (natCast_mem _ d) 2)) ((matrix_det_mem_lem_14 s.1).mul (matrix_eq_lem_690 _ P) _ _)
  rw [Matrix.mul_smul]
  exact (Matrix.mul_assoc (coreArithmeticDef_2886 P') (coreArithmeticDef_2384 H) (coreArithmeticDef_2886 P) ▸ (k T' linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320).1 :) i (I j)
theorem MatrixLinearNs206.matrix_linear_eq_of_matrix_lem_1332 {k : ℕ} {G : Matrix ι d ℂ} (h : MatrixLinearNs206 T k (coreArithmeticDef_2886 P' * G)) (e : P * P' = 1) : ComplexAnalyticNs196 matrix_linear_eq_of_matrix_lem_1332 G :=
  matrix_card_exists_lem (M := G) e ▸ (matrix_eq_lem_690 _ P).mul fun i j => (h i j).1
theorem mvpoly_poly_eq_lem_28 {e : ℕ} (t : 2 ≤ T) (c : Fintype.card ι ≤ T) (c' : e ≤ T) (p : P * P' = 1) {G : Matrix ι (Fin e) ℂ}
    (h : MatrixLinearNs206 T 4 (coreArithmeticDef_2886 P' * G)) {M : Matrix (Fin e) ι ℂ} (m : MatrixLinearNs206 T 6 (M * coreArithmeticDef_2886 P)) : CombinatoricsGraphNs186 (T ^ 10) (M * G).det := by
  rw [← matrix_card_exists_lem (M := G) p, ← Matrix.mul_assoc]
  exact (m.mul t c (h.up t)).det t c'
theorem det_prop_of_matrix_card_lem_6 {e : ℕ} (t : 2 ≤ T) (c : Fintype.card ι ≤ T) (c' : e ≤ T) (p : P * P' = 1) {G : Matrix ι (Fin e) ℂ}
    (h : MatrixLinearNs206 T 4 (coreArithmeticDef_2886 P' * G)) {K : Matrix ι ι ℤ} (k : ∀ i j, |((Pᵀ * (K * P)) i j : ℝ)| ≤ T ^ 1) : CombinatoricsGraphNs186 (T ^ 19) (Gᴴ * coreArithmeticDef_2886 K * G).det :=
  mvpoly_poly_ideal_exists_lem_42 t (mvpoly_poly_eq_lem_28 t c c' p h (by
    convert h.matrix_linear_le_lem_368.mul t c (MatrixLinearNs206.up t (M := coreArithmeticDef_2886 (Pᵀ * (K * P))) fun i j => hint _ (k i j)) using 1
    rw [map_mul, map_mul, ← Matrix.mul_assoc, MatrixLinearNs2372.CoreArithmeticNs4000.matrix_eq_lem_1354, ← matrix_det_eq_lem_72, ← conjTranspose_mul, matrix_card_exists_lem p, Matrix.mul_assoc]))
end
theorem abs_le_lem_1730 : coreArithmeticDef_2886 (matrix_linear_mem_lem_2370 D.L ℤ) = matrix_linear_mem_lem_2370 D.L ℂ := rfl
theorem primeDef_2 (h : σ ∈ absDef_314 g) (δ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g) (b : ∀ i j, |artinGaloisDef_132 (MatrixLinearNs2372.arithmeticAction δ.1 σ) i j| ≤ T) (i : artinGaloisDef_1040 g) :
    |(matrixMatrixDef_80 δ⁻¹.1)ᵀ i ⬝ᵥ (J (Fin g) ℝ * artinGaloisDef_132 σ) *ᵥ (matrixMatrixDef_80 δ⁻¹.1)ᵀ i| ≤ T ∧ ∀ s, |s ⬝ᵥ (J (Fin g) ℝ * artinGaloisDef_132 σ) *ᵥ s| ≤ T →
      |s ⬝ᵥ J (Fin g) ℝ *ᵥ (matrixMatrixDef_80 δ⁻¹.1)ᵀ i| ≤ T := by
  obtain ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, -⟩ := (matrix_linear_eq_lem_7998 g).1 σ h
  replace core_arithmetic_eq_lem_9840 : _ = _ := core_arithmetic_eq_lem_9840
  have e := congrArg matrixMatrixDef_80 (SymplecticGroup.mem_iff'.1 δ⁻¹.2)
  rw [matrix_eq_lem_2440, matrix_eq_lem_2440, show matrixMatrixDef_80 (J (Fin g) ℤ) = J (Fin g) ℝ from Matrix.map_J _ (Int.castRingHom ℝ)] at e
  have a : |(matrixMatrixDef_80 δ⁻¹.1)ᵀ i ⬝ᵥ (J (Fin g) ℝ * artinGaloisDef_132 σ) *ᵥ (matrixMatrixDef_80 δ⁻¹.1)ᵀ i| ≤ T := by
    change |(matrixMatrixDef_80 δ⁻¹.1ᵀ * (J (Fin g) ℝ * artinGaloisDef_132 σ * matrixMatrixDef_80 δ⁻¹.1)) i i| ≤ T
    rw [show matrixMatrixDef_80 δ⁻¹.1ᵀ * (J (Fin g) ℝ * artinGaloisDef_132 σ * matrixMatrixDef_80 δ⁻¹.1) = J (Fin g) ℝ * artinGaloisDef_132 (MatrixLinearNs2372.arithmeticAction δ.1 σ) by
      rw [MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_linear_eq_lem_13876 abelian_heights_eq_lem_1568 δ h]
      linear_combination (norm := noncomm_ring) (e * matrixMatrixDef_80 δ.1 - matrixMatrixDef_80 δ⁻¹.1ᵀ * J (Fin g) ℝ * matrix_mem_lem_2 δ) * artinGaloisDef_132 σ * matrixMatrixDef_80 δ⁻¹.1]
    rcases i with i | i <;> simpa [J, mul_apply, one_apply] using b _ _
  refine ⟨a, fun s k => abs_le_of_sq_le_sq ?_ ((abs_nonneg _).trans a)⟩
  have := matrix_linear_le_lem_1822 prop_fld_68.posSemidef s (artinGaloisDef_132 σ *ᵥ (matrixMatrixDef_80 δ⁻¹.1)ᵀ i)
  rw [mulVec_mulVec, ← vecMul_transpose (artinGaloisDef_132 σ), ← dotProduct_mulVec, mulVec_mulVec, MatrixLinearNs2372.matrixMatrixDef_250, neg_mul, mul_assoc, mvpolyPolyDef_950, mul_neg_one, neg_neg,
    eq_neg_of_add_eq_zero_left core_arithmetic_eq_lem_9840, neg_mulVec, neg_mulVec, dotProduct_neg, dotProduct_neg, neg_mul_neg] at this
  exact this.trans ((le_abs_self _).trans ((abs_mul _ _).trans_le ((mul_le_mul k a (abs_nonneg _) ((abs_nonneg _).trans a)).trans_eq
    (sq T).symm)))
theorem matrix_linear_exists_lem_500 (σ : ArtinGaloisNs1088 g) (δ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g) : ∃ I, mvpolyPolyIdealDef_138 σ (δ⁻¹.1.submatrix id I) ≠ 0 :=
  det_ne_zero_of_lin_indep_lem (L := matrixDef_792 σ * coreArithmeticDef_2886 δ⁻¹.1) (F := coreArithmeticDef_2886 δ.1 * fromRows (1 : ArtinGaloisNs1088 g) (0 : ArtinGaloisNs1088 g)) (by
    rw [Matrix.mul_assoc, matrix_card_exists_lem (MatrixLinearNs2372.MatrixLinearNs1854.T.core_arithmetic_eq_lem_44 δ), matrixDef_792, fromCols_mul_fromRows]; simp)
theorem matrix_det_ne_zero_of_mvpoly_poly_lem_10 (h : ConvexMeasureNs1758 D l r τ B q) {m V R} (z : MatrixLinearNs2588 l r m V R) (hx : x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) {P δ} (k : WittSubspaceNs580 D τ x T P δ)
    (s : CoreArithmeticNs3798 T P.1 P⁻¹.1 (IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 x))) (t : 2 ≤ T) (t1 : D.n ≤ T) (t2 : m ≤ T) (matrix_linear_le_lem_2088 : B + q ≤ T) : ∃ Ξ : CoreArithmeticNs1920 D.n ℂ,
      (∀ ξ, (artin_galois_eq_lem_88 l *ᵥ ξ = ξ ∧ D.pm x *ᵥ ξ = ξ) ↔ ∃ a, Ξ *ᵥ a = ξ) ∧ (∀ a : IsPolynomialRingsEqPred490 D.n ℕ, ComplexAnalyticNs196 matrix_linear_eq_of_matrix_lem_1332 (D.e2 (Ξ *ᵥ fun i => a i))) ∧
      ∀ i, MatrixLinearNs206 T 8 (coreArithmeticDef_2886 δ.1 * IsMatrixDetNeZeroPred8 r (Ξᵀ i) * coreArithmeticDef_2886 δ⁻¹.1) := by
  obtain ⟨d, d0, a⟩ := matrix_linear_iff_of_submodule_lem_24 s P.mul_inv
  replace a := (a T le_rfl t (by simpa using t1)).2
  have e : coreArithmeticDef_2886 V * (coreArithmeticDef_2886 P.1 * ((2 * d ^ 2 : ℂ) • (coreArithmeticDef_2886 P⁻¹.1 * coreArithmeticDef_1290 (IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 x)) * coreArithmeticDef_2886 P.1))) =
      (2 * d ^ 2 * m : ℂ) • ((1 + artin_galois_eq_lem_88 l) * D.pm x * coreArithmeticDef_2886 P.1) := by
    rw [mul_smul_comm, mul_assoc, matrix_card_exists_lem P.mul_inv, ← core_arithmetic_eq_lem_25652, ← MatrixLinearNs2372.CoreArithmeticNs4000.matrix_eq_lem_2388 V, show MatrixLinearNs2372.CoreArithmeticNs4000.artin_galois_iff_lem_86 V = _ from z.hV, Nat.cast_smul_eq_nsmul,
      map_nsmul, map_add, map_one, ← Nat.cast_smul_eq_nsmul ℂ, smul_mul_smul_comm, mul_comm (m : ℂ), mul_assoc (1 + artin_galois_eq_lem_88 l)]
    rfl
  generalize (2 * d ^ 2 : ℂ) • (coreArithmeticDef_2886 P⁻¹.1 * coreArithmeticDef_1290 (IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 x)) * coreArithmeticDef_2886 P.1) = Y at a e
  have c := (prod_exists_lem h).pm (m := D.mem) (m' := D.mem) x
  have sqrtNormIntegralDef := (prod_exists_lem h).mvpoly_poly_eq_lem_1066
  have core_arithmetic_le_lem_2850 := matrix_linear_eq_lem_9066 (matrix_linear_mem_lem_2604 hx.1)
  rw [hx.2, A.Is.core_arithmetic_eq_lem_9248] at c
  refine ⟨(2 * m : ℂ) • (coreArithmeticDef_2886 V * (coreArithmeticDef_2886 P.1 * Y)), fun ξ => ⟨fun ⟨f1, f2⟩ => ⟨(2 * m * (2 * d ^ 2 * m) * 2 : ℂ)⁻¹ • coreArithmeticDef_2886 P⁻¹.1 *ᵥ ξ, ?_⟩, ?_⟩,
    fun a' => ?_, fun i => ?_⟩
  · rw [e, smul_smul, smul_mulVec, mulVec_smul, mulVec_mulVec, mul_assoc _ (coreArithmeticDef_2886 P.1), ← map_mul, P.mul_inv, map_one, mul_one,
      ← mulVec_mulVec, f2, add_mulVec, one_mulVec, f1, ← two_smul ℂ, smul_comm, smul_smul _ (2 : ℂ), inv_smul_smul₀]
    simp [d0.ne', z.m0.ne']
  · rintro ⟨a, rfl⟩
    rw [e, smul_smul, mulVec_mulVec, mulVec_mulVec, mul_smul_comm, mul_smul_comm]
    constructor <;> congr 2
    · linear_combination (norm := noncomm_ring) sqrtNormIntegralDef * D.pm x * coreArithmeticDef_2886 P.1
    · linear_combination (norm := noncomm_ring) (core_arithmetic_le_lem_2850 + c * artin_galois_eq_lem_88 l * D.pm x + artin_galois_eq_lem_88 l * D.pm x * sqrtNormIntegralDef * D.pm x + artin_galois_eq_lem_88 l * core_arithmetic_le_lem_2850) * coreArithmeticDef_2886 P.1
  · have core_arithmetic_le_lem_1694 : ComplexAnalyticNs196 matrix_linear_eq_of_matrix_lem_1332 (ad D.L ℂ (((m : ℂ) • (coreArithmeticDef_2886 V * (coreArithmeticDef_2886 P.1 * Y))) *ᵥ fun i => a' i)) := fun i j => by
      rw [ad, Matrix.sum_apply]
      refine sum_mem fun k _ => mul_mem ?_ (intCast_mem _ _)
      rw [mulVec, dotProduct]
      exact sum_mem fun s _ => mul_mem (mul_mem (natCast_mem _ m) ((matrix_eq_lem_690 matrix_linear_eq_of_matrix_lem_1332 V).mul ((matrix_eq_lem_690 _ P.1).mul
        fun i j => (a i j).1) k s)) (natCast_mem _ _)
    rw [mul_smul, smul_mulVec, PolynomialRingsNs280.e2, matrix_linear_eq_zero_lem_1314]
    generalize ad D.L ℂ _ = X at core_arithmetic_le_lem_1694
    rw [show 1 + (2 : ℂ) • X + (2 : ℂ)⁻¹ • ((2 : ℂ) • X) ^ 2 = coreArithmeticDef_2886 1 + (X + X) + (X * X + X * X) by rw [map_one]; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)]
    exact fun i j => add_mem (add_mem (matrix_eq_lem_690 _ 1 i j) (add_mem (core_arithmetic_le_lem_1694 i j) (core_arithmetic_le_lem_1694 i j))) (add_mem (core_arithmetic_le_lem_1694.mul core_arithmetic_le_lem_1694 i j) (core_arithmetic_le_lem_1694.mul core_arithmetic_le_lem_1694 i j))
  · have y2 : coreArithmeticDef_2886 δ.1 * IsMatrixDetNeZeroPred8 r (((2 * m : ℂ) • (coreArithmeticDef_2886 V * (coreArithmeticDef_2886 P.1 * Y)))ᵀ i) * coreArithmeticDef_2886 δ⁻¹.1 =
        ∑ j, (2 * Y j i) • coreArithmeticDef_2886 (δ.1 * separable_eq_lem_16 R (V *ᵥ P.1ᵀ j) * δ⁻¹.1) := by
      rw [show ((2 * m : ℂ) • (coreArithmeticDef_2886 V * (coreArithmeticDef_2886 P.1 * Y)))ᵀ i = ∑ j, (2 * Y j i) • mvpoly_poly_eq_lem_10 ((m : ℝ) • card_iff_lem_18 (V *ᵥ P.1ᵀ j)) from funext fun s => by
        rw [← mul_assoc, ← map_mul, transpose_apply, Matrix.smul_apply, mul_apply, Finset.smul_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun j _ => by
          rw [MatrixLinearNs2372.CoreArithmeticNs4000.matrix_eq_lem_2764, show (V * P.1) s j = (V *ᵥ P.1ᵀ j) s from rfl]
          simp only [mvpoly_poly_eq_lem_10, card_iff_lem_18, matrix_linear_prop_of_prime_lem_26, submoduleDef_248, Pi.smul_apply, smul_eq_mul]
          push_cast
          ring,
        map_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by
        rw [map_smul, ← matrix_eq_lem_498, map_smul, ← z.hR, map_mul, map_mul, mul_smul_comm, smul_mul_assoc, ← MatrixLinearNs2372.CoreArithmeticNs4000.matrix_eq_lem_2388 (separable_eq_lem_16 _ _)]; rfl
    intro u v
    rw [y2, Matrix.sum_apply]
    refine mvpoly_poly_ideal_exists_lem_42 t (abs_sum_ne_zero_lem t (by simpa using t1) fun j =>
      schemes_curves_eq_lem_22 t (schemes_curves_eq_lem_22 t (mvpoly_poly_ideal_exists_lem_42 t (hint (k := 1) 2 (by simpa using t))) (a j i)) (hint _ (abs_le_lem_1710 t ?_)))
    obtain ⟨f1, f2⟩ := z.polynomial_rings_exists_lem h hx (P.1ᵀ j)
    obtain ⟨linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩ := z.val_iff_lem_8 h hx f1
    have := k.hA _ linear_recurrence_eq_lem_228 u v
    have n0 := core_arithmetic_le_lem_3396 hx.1 (card_iff_lem_18 (P.1ᵀ j))
    have n1 := core_arithmetic_le_lem_3396 hx.1 (card_iff_lem_18 (V *ᵥ P.1ᵀ j))
    rw [← matrix_eq_lem_2440, ← matrix_eq_lem_2440] at this
    refine this.trans (le_trans ?_ (computable_le_lem_16 t (k := 9) (by omega)))
    calc _ ≤ T * (T * (T ^ 2 * (T ^ 2 * (T ^ 2 * T)))) := by
          gcongr
          refine linear_recurrence_eq_lem_836.trans ?_
          gcongr
          refine f2.trans ?_
          gcongr
          exacts [by nlinarith, k.hP j]
      _ = _ := by ring

theorem core_arithmetic_eq_lem_20200 (k : ArtinGaloisStruct496) (matrix_linear_exists_lem_470 : MatrixLinearNs2372.IsArtinGaloisExistsPred504) : IsMatrixLinearEqPred1080 := fun nu core_arithmetic_eq_lem_10620 mvpolyPolyDef_976 mvpolyPolyDef_720 combinatoricsGraphDef_234 sp _ p b n g q => by
  obtain ⟨c₁, sc⟩ := polynomial_rings_eq_lem_4332 matrix_linear_exists_lem_470 nu core_arithmetic_eq_lem_10620 mvpolyPolyDef_976 sp n g q
  obtain ⟨c₂, st⟩ := artin_galois_eq_lem_5126 mvpolyPolyDef_720 combinatoricsGraphDef_234 n g q
  obtain ⟨_, -, nu⟩ := nu n
  obtain ⟨c, e1, e2, matrix_linear_eq_lem_9940⟩ : ∃ c, (c₂ + 1 + 1) * c₁ ≤ c ∧ c₁ ≤ c ∧ n + (g + g) + p + b + (g + g) ^ g + 23 ≤ c :=
    ⟨_, Nat.le_add_right _ (c₁ + (n + (g + g) + p + b + (g + g) ^ g + 23)), by omega, by omega⟩
  refine ⟨c, fun D l r τ B n1 s1 linear_recurrence_eq_lem_486 h 𝒥 B₀ hB ⟨⟨a, _⟩, ⟨C, C0, e⟩, _⟩ => ?_⟩
  obtain e | ⟨x, hx⟩ := (SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)).eq_empty_or_nonempty
  · exact ⟨1, one_ne_zero, fun T y f s => (e.le ⟨s.1.1, f⟩).elim⟩
  obtain ⟨C, P⟩ := matrix_linear_exists_of_det_norm_lem h hB k a C0 e
  obtain ⟨x, hx, Z, MatrixLinearSysNs, matrixLinearDef_1608⟩ := st D l r τ B n1 s1 linear_recurrence_eq_lem_486 h x hx
  obtain ⟨m, V, R, z, sc⟩ := sc D l r τ B n1 s1 linear_recurrence_eq_lem_486 h
  have g2 := fun y hy => det_iff_lem_18 (IsPolynomialRingsExistsPred102 (τ y)) (τ y) ▸ det_norm_ne_zero_lem_2 (sumDef_8 h hy)
  obtain ⟨P', δ', k', s1', s2'⟩ := (sc Z _ le_rfl).2 x hx matrixLinearDef_1608
  obtain ⟨U', h_eq_hyp_4660, h_step_hyp_11454, h_le_hyp_5392⟩ := matrixLinearDef_1116 (det_ne_zero_lem_52 hB hx.1).1 ((core_arithmetic_iff_lem_1020 D x).symm.trans (det_ne_zero_lem_52 hB hx.1).2) s1' P'.mul_inv
  obtain ⟨W', h_le_hyp_8910, h_step_hyp_36454, h_le_hyp_10930⟩ := matrixLinearDef_1116 (g2 x hx) (matrix_linear_eq_lem_8594 (sumDef_8 h hx)) s2' (MatrixLinearNs2372.MatrixLinearNs1854.T.core_arithmetic_eq_lem_44 δ')
  have c0 : ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), ∀ {u w : ℂ}, u ≠ 0 → w ≠ 0 → 𝒥 y * w ^ b / u ^ p ≠ 0 := fun y hy u w u0 polynomial_rings_lt_lem_158 => by
    simp [(P.2 y hy).1, u0, polynomial_rings_lt_lem_158]
  refine ⟨(𝒥 x * W'.det ^ b / U'.det ^ p)⁻¹, inv_ne_zero (c0 x hx h_eq_hyp_4660 h_le_hyp_8910), fun T₀ y f s T₁ l1 => ?_⟩
  have hy : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l) := ⟨s.1.1, f⟩
  have sqrtNormIntegralDef : ((B : ℝ) + Z + 2) ^ c₁ ≤ T₁ := by
    have := Nat.le_self_pow (Nat.add_one_ne_zero c₂) (B + 2)
    have := Nat.pow_le_pow_left (show B + Z + 2 ≤ (B + 2) ^ (c₂ + 1 + 1) by
      have := MatrixLinearSysNs.trans (Nat.pow_le_pow_right (by omega) (c₂.le_add_right 1)); rw [pow_succ, mul_add]; omega) c₁
    exact_mod_cast this.trans ((pow_mul _ _ _).ge.trans ((Nat.pow_le_pow_left (by omega) _).trans
      ((Nat.pow_le_pow_right (by omega) e1).trans l1)))
  have core_arithmetic_le_lem_1308 : ∀ k : ℕ, k ≤ c → (k : ℝ) ≤ T₁ := fun k l => Nat.cast_le.2 (l.trans (Nat.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_left (by omega) c).trans l1)))
  obtain ⟨⟨t, t2, matrix_linear_le_lem_2088⟩, sc⟩ := sc T₀ T₁ (by exact_mod_cast (Nat.pow_le_pow_right (by omega) e2).trans l1)
  obtain ⟨P₁, δ, k₁, s1, s2⟩ := sc y hy s
  obtain ⟨U, u0, u1, core_arithmetic_eq_lem_20322⟩ := matrixLinearDef_1116 (det_ne_zero_lem_52 hB hy.1).1 ((core_arithmetic_iff_lem_1020 D y).symm.trans (det_ne_zero_lem_52 hB hy.1).2) s1 P₁.mul_inv
  obtain ⟨W, polynomial_rings_lt_lem_158, abelianHeightsDef_260, complexAnalyticDef_38⟩ := matrixLinearDef_1116 (g2 y hy) (matrix_linear_eq_lem_8594 (sumDef_8 h hy)) s2 (MatrixLinearNs2372.MatrixLinearNs1854.T.core_arithmetic_eq_lem_44 δ)
  have d1 := core_arithmetic_le_lem_1308 (Fintype.card (Fin D.n)) (by simp; omega)
  have d2 := core_arithmetic_le_lem_1308 (Fintype.card (artinGaloisDef_1040 g)) (by simp; omega)
  have d3 := core_arithmetic_le_lem_1308 (matrixLinearDef_510 D.L D.y₀) ((Nat.div_le_self _ _).trans ((rank_le_width _).trans (by omega)))
  have core_arithmetic_le_lem_3474 := core_arithmetic_le_lem_1308 g (by omega)
  replace core_arithmetic_eq_lem_20322 := core_arithmetic_eq_lem_20322 _ le_rfl t d1
  replace h_le_hyp_5392 := h_le_hyp_5392 _ sqrtNormIntegralDef t d1
  replace complexAnalyticDef_38 := complexAnalyticDef_38 _ le_rfl t d2
  replace h_le_hyp_10930 := h_le_hyp_10930 _ sqrtNormIntegralDef t d2
  replace k' := k'.mono (by positivity) sqrtNormIntegralDef
  obtain ⟨Ξ, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := matrix_det_ne_zero_of_mvpoly_poly_lem_10 h z hx k' ⟨s1'.1, s1'.2.imp fun d ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ => ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406.trans sqrtNormIntegralDef, fun i j =>
    PureShimura.W.MatrixLinearNs852.mono (polynomial_rings_eq_lem_3516 i j) (by rwa [pow_one, pow_one])⟩⟩ t (core_arithmetic_le_lem_1308 _ (by omega)) t2 matrix_linear_le_lem_2088
  have logSuppCoeffDef : ∀ x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), ∀ ξ, artin_galois_eq_lem_88 l *ᵥ ξ = ξ ∧ D.pm x *ᵥ ξ = ξ → ∀ (U : CoreArithmeticNs1920 (matrixLinearDef_510 D.L D.y₀) ℂ) (W : ArtinGaloisNs1088 g)
      (U' : CoreArithmeticNs1920 (matrixLinearDef_510 D.L D.y₀) ℂ) (W' : ArtinGaloisNs1088 g), U.det ≠ 0 → U'.det ≠ 0 → 𝒥 x * W'.det ^ b / U'.det ^ p * star (𝒥 y * W.det ^ b / U.det ^ p) *
        ((matrix_norm_sum_eq_lem D B₀ y * U)ᴴ * coreArithmeticDef_2886 (matrix_linear_mem_lem_2370 D.L ℤ) * (D.e2 ξ * (matrix_norm_sum_eq_lem D B₀ x * U'))).det ^ p =
      C * ((matrixDef_106 (τ y) * W)ᴴ * coreArithmeticDef_2886 (J (Fin g) ℤ) * ((1 + IsMatrixDetNeZeroPred8 r ξ) * (matrixDef_106 (τ x) * W'))).det ^ b := fun x hx y hy ξ f U W U' W' u u' => by
    have := star_ne_zero.2 u
    rw [det_eq_of_matrix_lem_12, det_eq_of_matrix_lem_12, matrix_eq_lem_906, abs_le_lem_1730, (absDef_130 (sumDef_8 h hy).1).1, star_div₀, star_mul', star_pow, star_pow, mul_pow, mul_pow]
    field_simp
    linear_combination W'.det ^ b * star W.det ^ b * P.ext h hB hx hy f.1 f.2
  have e0 : D.e2 0 = 1 := by simp [PolynomialRingsNs280.e2, sum_eq_zero_lem_176]
  have p0 := fun y hy => logSuppCoeffDef y hy y hy 0 ⟨mulVec_zero _, mulVec_zero _⟩
  simp only [e0, map_zero, add_zero, Matrix.one_mul] at p0
  have abelian_heights_prop_of_ideal_prime_lem_6 : ∀ {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {G G' : Matrix ι d ℂ} (K : Matrix ι ι ℤ), ComplexAnalyticNs196 sum_iff_lem.toSubring G →
    ComplexAnalyticNs196 sum_iff_lem.toSubring G' → (Gᴴ * coreArithmeticDef_2886 K * G').det ∈ sum_iff_lem := fun K a b => ComplexAnalyticNs196.det ((ComplexAnalyticNs196.mul (fun i j => matrix_linear_eq_zero_lem_1410 (a j i)) (matrix_eq_lem_690 _ K)).mul b)
  have artin_galois_ne_zero_lem_546 : ∀ {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {F F' : Matrix ι d ℂ} {K : Matrix ι ι ℂ} {U U' : Matrix d d ℂ},
      (Fᴴ * K * F').det ≠ 0 → U.det ≠ 0 → U'.det ≠ 0 → ((F * U)ᴴ * K * (F' * U')).det ≠ 0 := fun {_ _ _ _ _ _ F F' K U U'} a b c => by
    have := det_eq_of_matrix_lem_12 F F' K 1 U U'
    rw [Matrix.one_mul, Matrix.one_mul] at this
    exact this ▸ mul_ne_zero (mul_ne_zero (star_ne_zero.2 b) a) c
  have combinatoricsGraphDef_234 : ∀ x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), ((matrixDef_106 (τ y))ᴴ * coreArithmeticDef_2886 (J (Fin g) ℤ) * matrixDef_106 (τ x)).det ≠ 0 := fun x hx y hy => by
    rw [matrix_eq_lem_906, (absDef_130 (sumDef_8 h hy).1).1, det_iff_lem_18]; exact det_ne_zero_lem_126 h hx hy
  have coreArithmeticDef_352 : ∀ y ∈ D.X, ∀ u v, euclid_norm_eq_lem_8 D y (card_iff_lem_18 u) ≤ T₁ → euclid_norm_eq_lem_8 D y (card_iff_lem_18 v) ≤ T₁ → |((u ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℤ *ᵥ v : ℤ) : ℝ)| ≤ T₁ ^ 1 := fun y hy u v a b =>
    abs_le_lem_1710 t ((matrix_linear_eq_lem_9642 u v ▸ ((nu D n1 y hy y hy).2.2.2.2.2.2.2 _ _).2 :).trans (matrix_linear_le_lem_98 t (a.trans_eq (pow_one _).symm)
      (b.trans_eq (pow_one _).symm) (core_arithmetic_le_lem_3396 hy _)))
  have matrix_linear_eq_lem_8048 : ∀ δ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g, ∀ i j, |((δ.1ᵀ * (J (Fin g) ℤ * δ.1)) i j : ℝ)| ≤ T₁ ^ 1 := fun δ i j => by
    rw [← mul_assoc, SymplecticGroup.mem_iff'.1 δ.2, pow_one]
    refine le_trans ?_ (one_le_two.trans t)
    rcases i with i | i <;> rcases j with j | j <;> simp [J, one_apply] <;> split_ifs <;> simp
  have matrix_linear_eq_lem_13958 : ∀ a, coreArithmeticDef_2886 δ'.1 * (matrixDef_106 (τ x) * W') + ∑ k, a k • (coreArithmeticDef_2886 δ'.1 * IsMatrixDetNeZeroPred8 r (Ξᵀ k) * coreArithmeticDef_2886 δ'⁻¹.1 * (coreArithmeticDef_2886 δ'.1 * (matrixDef_106 (τ x) * W'))) =
      coreArithmeticDef_2886 δ'.1 * ((1 + IsMatrixDetNeZeroPred8 r (Ξ *ᵥ a)) * (matrixDef_106 (τ x) * W')) := fun a => by
    rw [show Ξ *ᵥ a = ∑ k, a k • Ξᵀ k from funext fun i => by simp [mulVec, dotProduct, mul_comm], map_sum, Matrix.add_mul,
      Matrix.one_mul, Matrix.mul_add, Matrix.sum_mul, Matrix.mul_sum]
    simp only [Matrix.mul_assoc, matrix_card_exists_lem (MatrixLinearNs2372.MatrixLinearNs1854.T.core_arithmetic_eq_lem_44 δ'), map_smul, Matrix.smul_mul, Matrix.mul_smul]
  obtain ⟨d, d0, combinatorics_graph_eq_lem_3330, matrix_eq_zero_lem_198⟩ := MatrixLinearNs66 t (core_arithmetic_le_lem_1308 _ (by simp; omega)) (k := 15) (x := matrix_linear_eq_of_deriv_inj_lem (coreArithmeticDef_2886 δ'.1 * (matrixDef_106 (τ y) * W)))
    (v := fun a : Fin D.n → Fin (Fintype.card (Fin g) + 1) => matrix_linear_eq_of_deriv_inj_lem (coreArithmeticDef_2886 δ'.1 * ((1 + IsMatrixDetNeZeroPred8 r (Ξ *ᵥ fun i => (a i : ℕ))) * (matrixDef_106 (τ x) * W'))))
    (fun a I => MatrixLinearNs206.det t core_arithmetic_le_lem_3474 fun i j => by
      rw [← matrix_linear_eq_lem_13958, submatrix_apply, Matrix.add_apply, Matrix.sum_apply]
      exact matrix_linear_le_lem_250 t (mvpoly_poly_ideal_exists_lem_42 t (h_le_hyp_10930 _ _)) (abs_sum_ne_zero_lem t d1 fun k => schemes_curves_eq_lem_22 t (mvpoly_poly_ideal_exists_lem_42 t (hint (k := 1) (a k : ℕ) (by
        simpa using core_arithmetic_le_lem_1308 (a k) (by have := (a k).2; simp at this; omega)))) ((core_arithmetic_le_lem_5916 k).mul t d2 (h_le_hyp_10930.up t) _ _))) (by
      obtain ⟨a, ha⟩ := (x1 _).1 (mvpoly_poly_exists_lem_2 h hy hx)
      obtain ⟨Y, core_arithmetic_le_lem_1694, y2⟩ := polynomial_rings_eq_lem_5700 h hy hx
      have sumDef_200 : (Y * W').det ≠ 0 := det_mul Y W' ▸ mul_ne_zero (right_ne_zero_of_mul (by rw [← det_mul, y2]; exact det_norm_ne_zero_lem_2 (sumDef_8 h hx))) h_le_hyp_8910
      rw [← mul_nonsing_inv_cancel_left _ W sumDef_200.isUnit, ← Matrix.mul_assoc (matrixDef_106 _), ← Matrix.mul_assoc (matrixDef_106 _), ← core_arithmetic_le_lem_1694, ← ha,
        Matrix.mul_assoc (1 + _), ← Matrix.mul_assoc (coreArithmeticDef_2886 _), matrix_det_exists_lem_36]
      simp only [← matrix_linear_eq_lem_13958]
      exact Submodule.smul_mem _ _ (measurableDef_6 _ _ _))
    fun I => ComplexAnalyticNs196.det (S := matrix_linear_eq_of_matrix_lem_1332) fun i j => (matrix_eq_lem_690 _ _).mul (complexAnalyticDef_38.matrix_linear_eq_of_matrix_lem_1332 (MatrixLinearNs2372.MatrixLinearNs1854.T.core_arithmetic_eq_lem_44 δ)) _ _
  obtain ⟨E, PolynomialRingsNs1206, CoreArithmeticNs3744, E2⟩ := artin_galois_eq_lem_56 t (core_arithmetic_le_lem_1308 p (by omega)) (core_arithmetic_le_lem_1308 b (by omega)) (0 : Fin D.n → Fin (Fintype.card (Fin g) + 1))
    (c0 y hy u0 polynomial_rings_lt_lem_158) (c0 x hx h_eq_hyp_4660 h_le_hyp_8910)
    ⟨det_prop_of_matrix_card_lem_6 t d1 d3 P₁.mul_inv core_arithmetic_eq_lem_20322 fun i j => coreArithmeticDef_352 y hy.1 _ _ (k₁.hP i) (k₁.hP j), artin_galois_ne_zero_lem_546 (det_ne_zero_lem_52 hB hy.1).1 u0 u0, abelian_heights_prop_of_ideal_prime_lem_6 _ u1 u1⟩
    ⟨det_prop_of_matrix_card_lem_6 t d2 core_arithmetic_le_lem_3474 (MatrixLinearNs2372.MatrixLinearNs1854.T.core_arithmetic_eq_lem_44 δ) complexAnalyticDef_38 (matrix_linear_eq_lem_8048 _), abelian_heights_prop_of_ideal_prime_lem_6 _ abelianHeightsDef_260 abelianHeightsDef_260⟩
    (det_prop_of_matrix_card_lem_6 t d1 d3 P'.mul_inv h_le_hyp_5392 fun i j => coreArithmeticDef_352 x hx.1 _ _ (k'.hP i) (k'.hP j))
    ⟨det_prop_of_matrix_card_lem_6 t d2 core_arithmetic_le_lem_3474 (MatrixLinearNs2372.MatrixLinearNs1854.T.core_arithmetic_eq_lem_44 δ') h_le_hyp_10930 (matrix_linear_eq_lem_8048 _), artin_galois_ne_zero_lem_546 (combinatoricsGraphDef_234 x hx x hx) h_le_hyp_8910 h_le_hyp_8910⟩ ⟨combinatorics_graph_eq_lem_3330, d0⟩ (p0 y hy U W U W u0 u0) (p0 x hx U' W' U' W' h_eq_hyp_4660 h_eq_hyp_4660)
    (fun a => ⟨logSuppCoeffDef x hx y hy (Ξ *ᵥ fun i => (a i : ℕ)) ((x1 _).2 ⟨_, rfl⟩) U W U' W' u0 h_eq_hyp_4660, ComplexAnalyticNs196.det (S := matrix_linear_eq_of_matrix_lem_1332) ((ComplexAnalyticNs196.mul (fun i j =>
      IsIntegral.map (starRingEnd ℂ).toIntAlgHom (core_arithmetic_eq_lem_20322.matrix_linear_eq_of_matrix_lem_1332 P₁.mul_inv j i)) (matrix_eq_lem_690 _ _)).mul ((core_arithmetic_le_lem_5742 _).mul (h_le_hyp_5392.matrix_linear_eq_of_matrix_lem_1332 P'.mul_inv)))⟩) (by
      simp only [Pi.zero_apply, Fin.val_zero, Nat.cast_zero, ← Pi.zero_def, mulVec_zero, e0, map_zero, add_zero, Matrix.one_mul]
      exact ⟨abelian_heights_prop_of_ideal_prime_lem_6 _ u1 h_step_hyp_11454, abelian_heights_prop_of_ideal_prime_lem_6 _ abelianHeightsDef_260 h_step_hyp_36454, artin_galois_ne_zero_lem_546 (combinatoricsGraphDef_234 x hx y hy) polynomial_rings_lt_lem_158 h_le_hyp_8910⟩) fun s hs => by
      have := matrix_eq_zero_lem_198 (s • fun I => ∏ j, ((matrixDef_106 (τ y) * W)ᴴ * coreArithmeticDef_2886 (J (Fin g) ℤ) * coreArithmeticDef_2886 δ'⁻¹.1) j (I j))
      simp only [smul_dotProduct, ← matrix_det_prod_eq_lem_58, Matrix.mul_assoc _ (coreArithmeticDef_2886 δ'⁻¹.1), matrix_card_exists_lem (MatrixLinearNs2372.MatrixLinearNs1854.T.core_arithmetic_eq_lem_44 δ'), smul_eq_mul] at this
      exact mul_left_comm d s _ ▸ this hs
  obtain ⟨I, hI⟩ := matrix_linear_exists_lem_500 (τ y) δ
  have fin : (T₁ : ℝ) ^ 23 ≤ (T₁ + 2) ^ c := (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (computable_le_lem_16 (by linarith) (by omega))
  refine ⟨Function.ne_iff.2 ⟨.inr ⟨_, fun j => (primeDef_2 (sumDef_8 h hy) δ k₁.matrix_eq_zero_lem_168 (I j)).1⟩, pow_ne_zero b hI⟩, E * W.det ^ b,
    mul_ne_zero PolynomialRingsNs1206 (pow_ne_zero _ polynomial_rings_lt_lem_158), ?_⟩
  rintro (S | S) <;> refine PureShimura.W.MatrixLinearNs852.mono ?_ fin
  · convert schemes_curves_eq_lem_22 t E2 (mvpoly_poly_ideal_exists_lem_42 t (deriv_coeff_nat_deg_le_lem_6 t (core_arithmetic_le_lem_1308 p (by omega)) (mvpoly_poly_eq_lem_28 t d1 d3 P₁.mul_inv core_arithmetic_eq_lem_20322 (M := (S.1.map (Int.cast : ℤ → ℂ))ᵀ * matrix_linear_mem_lem_2370 D.L ℂ)
      fun i j => mvpoly_poly_ideal_exists_lem_42 t (k := 1) ?_))) using 1
    · rw [Sum.elim_inl, core_arithmetic_ne_zero_lem_632, ← Matrix.mul_assoc, det_mul _ U, mul_pow]
      field_simp
    · convert hint _ (coreArithmeticDef_352 y hy.1 _ _ (S.2 i) (k₁.hP j)) using 1
      rw [Matrix.mul_assoc]
      simp [mul_apply, dotProduct, mulVec, matrix_linear_mem_lem_2370, MatrixLinearNs2372.CoreArithmeticNs4000.matrix_eq_lem_2764]
  · convert schemes_curves_eq_lem_22 t CoreArithmeticNs3744 (mvpoly_poly_ideal_exists_lem_42 t (deriv_coeff_nat_deg_le_lem_6 t (core_arithmetic_le_lem_1308 b (by omega)) (mvpoly_poly_eq_lem_28 t d2 core_arithmetic_le_lem_3474 (MatrixLinearNs2372.MatrixLinearNs1854.T.core_arithmetic_eq_lem_44 δ) complexAnalyticDef_38
      (M := (S.1.map (Int.cast : ℤ → ℂ))ᵀ * (J (Fin g) ℂ)ᵀ) fun i j => mvpoly_poly_ideal_exists_lem_42 t (k := 1) ?_))) using 1
    · rw [Sum.elim_inr, mvpolyPolyIdealDef_138, ← Matrix.mul_assoc, det_mul _ W, ← (absDef_130 (sumDef_8 h hy).1).2, ← det_transpose (_ * _ * _), transpose_mul,
        transpose_mul, transpose_transpose, Matrix.mul_assoc]
      ring
    · convert hint (-(S.1ᵀ i ⬝ᵥ J (Fin g) ℤ *ᵥ δ⁻¹.1ᵀ j)) (by
        convert (primeDef_2 (sumDef_8 h hy) δ k₁.matrix_eq_zero_lem_168 j).2 _ (S.2 i) using 1
        · generalize S.1 = S
          rw [Int.cast_neg, abs_neg, ← Matrix.map_J _ (Int.castRingHom ℝ)]
          simp [dotProduct, mulVec, matrixMatrixDef_80, -Fintype.sum_sum_type, -Matrix.map_J]
        · exact pow_one _) using 1
      rw [J_transpose, ← matrix_eq_lem_906, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      simp [mul_apply, dotProduct, mulVec, MatrixLinearNs2372.CoreArithmeticNs4000.matrix_eq_lem_2764, -Fintype.sum_sum_type]

end PureShimura.CoreArithmeticNs3740.R
