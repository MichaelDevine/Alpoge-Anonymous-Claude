import Proofs.MatrixLinear.RCoreArithmetic2886

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.R
open Matrix Complex PureShimura.L
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 artinGaloisDef_1040 absDef_314 artinGaloisDef_132 matrixDef_792 matrixDef_106 toR combinatoricsGraphDef_32 matrixMatrixDef_80 PolynomialRingsNs660 IsPolynomialRingsExistsPred102 matrix_linear_eq_lem_7998 abelian_heights_eq_lem_1568)
open MatrixLinearNs2372.CoreArithmeticNs4000 (matrixMatrixDef_14)
open W (CombinatoricsGraphNs186 CoreArithmeticNs86 SchemesCurvesNs450 artin_galois_iff_lem_86 coreArithmeticDef_224 MatrixLinearReductionNs IsPolynomialRingsNeZeroPred IsMatrixMatrixExistsPred24)
open CombinatoricsGraphNs1064 (matrixMatrixDef_4 tensorKronecker IsAbsPropPred2)
open AbelianHeightsNs16 (matrix_norm_sum_eq_lem)
variable {D : PolynomialRingsNs280} {g B : ℕ} {q : ℚ} {l : CoreArithmeticNs1920 D.n ℚ} {r : Fin D.n → AbelianHeightsNs14 g ℚ} {τ : IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {B₀ : MatrixLinearNs718 D.L D.y₀}

theorem core_arithmetic_eq_lem_438 (h : ConvexMeasureNs1758 D l r τ B q) {B' : ℕ} (k : B ≤ B') : ConvexMeasureNs1758 D l r τ B' q := by
  obtain ⟨⟨a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩, b, ⟨ζ, Z, c1, c2, matrix_linear_eq_lem_12938⟩, d⟩ := h
  exact ⟨⟨a1, a2, a3.imp fun _ e => ⟨e.1, e.2.1.trans k, e.2.2⟩, fun i => (polynomial_rings_le_lem_1128 i).imp fun _ e => ⟨e.1, e.2.1.trans k, e.2.2⟩, polynomial_rings_le_lem_1056⟩, b,
    ⟨ζ, Z, c1, fun A a => ⟨(c2 A a).1.trans (Nat.cast_le.2 k), (c2 A a).2⟩, matrix_linear_eq_lem_12938⟩, fun y hy v f => ⟨(d y hy v f).1, fun e =>
      ((d y hy v f).2 e).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 k) (core_arithmetic_le_lem_3396 hy.1 v))⟩⟩
theorem matrix_eq_lem_906 : coreArithmeticDef_2886 (J (Fin g) ℤ) = J (Fin g) ℂ := Matrix.map_J _ (Int.castRingHom ℂ)
section
variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
theorem matrix_det_eq_lem_72 (A : Matrix ι ι ℤ) : (coreArithmeticDef_2886 A)ᴴ = (coreArithmeticDef_2886 A)ᵀ := Matrix.ext fun i j => map_intCast (starRingEnd ℂ) (A j i)
theorem matrix_mem_of_det_lem {K M : Matrix ι ι ℂ} (e : Mᴴ * K * M = K) {F F' G G' : Matrix ι d ℂ} {u u' : Matrix d d ℂ} (a : M * F = F' * u)
    (b : M * G = G' * u') : (G'ᴴ * K * F').det * u.det * star u'.det = (Gᴴ * K * F).det := by
  rw [← det_conjTranspose, ← det_mul, mul_comm, ← det_mul, Matrix.mul_assoc, ← a, ← Matrix.mul_assoc, ← Matrix.mul_assoc u'ᴴ,
    ← conjTranspose_mul, ← b, conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Gᴴ, Matrix.mul_assoc Gᴴ, e]
theorem matrix_det_mem_lem_14 {H : Matrix ι ι ℂ} (h : ComplexAnalyticNs196 sum_iff_lem.toSubring H) : ComplexAnalyticNs196 sum_iff_lem.toSubring (coreArithmeticDef_2384 H) :=
  fun i j => mul_mem (sum_iff_lem.inv_mem (ofNat_mem sum_iff_lem 2)) (sub_mem (h.mul h i j) (h i j))
theorem det_mem_of_matrix_lem_18 {H : Matrix ι ι ℂ} (h : ComplexAnalyticNs196 sum_iff_lem.toSubring H) (M : Matrix ι ι ℤ) : (coreArithmeticDef_2384 H * coreArithmeticDef_2886 M * coreArithmeticDef_2384 H + (1 - coreArithmeticDef_2384 H)).det ∈ sum_iff_lem :=
  ComplexAnalyticNs196.det (S := sum_iff_lem.toSubring) fun i j => add_mem (((matrix_det_mem_lem_14 h).mul (matrix_eq_lem_690 _ M)).mul (matrix_det_mem_lem_14 h) i j)
    (sub_mem (map_one (coreArithmeticDef_2886 (ι := ι)) ▸ matrix_eq_lem_690 _ 1 i j) (matrix_det_mem_lem_14 h i j))
end

section
variable (h : ConvexMeasureNs1758 D l r τ B q) (hB : IsFrame D.L D.y₀ D.y₀ B₀) {𝒥 : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {p b : ℕ} {C : ℂ} (P : MatrixLinearNs2040 l τ B₀ p b 𝒥 C)
  (hy : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l))
include hB
theorem complex_analytic_eq_lem_318 {γ : matrixLinearDef_768 D.n} (a : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (hx : x ∈ D.X) : ∃ u : Matrix (Fin (W.deriv_eq_zero_lem D)) (Fin (W.deriv_eq_zero_lem D)) ℂ,
    coreArithmeticDef_2886 γ.1 * matrix_norm_sum_eq_lem D B₀ x = matrix_norm_sum_eq_lem D B₀ (arithmeticAction γ x) * u ∧ u.det = D.detDef_26 (IsAbsPropPred2 D γ) x :=
  matrix_det_eq_lem_250 hB hx (CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_812 (polynomial_rings_eq_lem_90 a)).1 ((CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_812 (polynomial_rings_eq_lem_90 a)).2.2 x hx)
theorem det_eq_lem_90 {γ : matrixLinearDef_768 D.n} (a : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (hx : x ∈ D.X) (hy : y ∈ D.X) : ((matrix_norm_sum_eq_lem D B₀ (arithmeticAction γ y))ᴴ * matrix_linear_mem_lem_2370 D.L ℂ * matrix_norm_sum_eq_lem D B₀ (arithmeticAction γ x)).det *
    D.detDef_26 (IsAbsPropPred2 D γ) x * star (D.detDef_26 (IsAbsPropPred2 D γ) y) = ((matrix_norm_sum_eq_lem D B₀ y)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ * matrix_norm_sum_eq_lem D B₀ x).det := by
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := complex_analytic_eq_lem_318 hB a hx
  obtain ⟨u', h_step_hyp_11454, h_le_hyp_5392⟩ := complex_analytic_eq_lem_318 hB a hy
  rw [← core_arithmetic_eq_lem_20322, ← h_le_hyp_5392]
  exact matrix_mem_of_det_lem (by rw [matrix_det_eq_lem_72]; exact det_ne_zero_lem_166 (polynomial_rings_eq_lem_90 a)) u1 h_step_hyp_11454
theorem core_arithmetic_ne_zero_lem_566 {γ : matrixLinearDef_768 D.n} (a : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (hx : x ∈ D.X) : D.detDef_26 (IsAbsPropPred2 D γ) x ≠ 0 :=
  right_ne_zero_of_mul (left_ne_zero_of_mul ((det_eq_lem_90 hB a hx hx).trans_ne (det_ne_zero_lem_52 hB hx).1))
omit hB in
theorem cont_eq_of_diff_matrix_lem (a : CoreArithmeticInjNs2 h 3) (hx : x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) : coreArithmeticDef_2886 a.1.2.1 * matrixDef_106 (τ x) = matrixDef_106 (τ (arithmeticAction a.1.1 x)) * MatrixLinearNs2372.den a.1.2.1 (τ x) := by
  rw [a.2.2.2.2 x hx, matrix_mem_lem_258 _ (sumDef_8 h hx)]
include P hy
theorem polynomial_rings_prop_of_mvpoly_poly_lem_412 : ∃ φ : CoreArithmeticInjNs2 h 3 →* ℂ, ∀ a, φ a * star (φ a) = 1 ∧ ∀ x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l),
    𝒥 (arithmeticAction a.1.1 x) * (MatrixLinearNs2372.den a.1.2.1 (τ x)).det ^ b = φ a * (D.detDef_26 (IsAbsPropPred2 D a.1.1) x ^ p * 𝒥 x) := by
  have fx : ∀ a : CoreArithmeticInjNs2 h 3, ∀ x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), arithmeticAction a.1.1 x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l) := fun a x => matrix_linear_mem_lem_160 a.2.1 a.2.2.2.1
  have ideal_zmod_eventually_lem : ∀ a : CoreArithmeticInjNs2 h 3, ∀ x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), D.detDef_26 (IsAbsPropPred2 D a.1.1) x ^ p * 𝒥 x ≠ 0 := fun a x hx =>
    mul_ne_zero (pow_ne_zero _ (core_arithmetic_ne_zero_lem_566 hB a.2.1 hx.1)) (P.2 x hx).1
  obtain ⟨χ, c0⟩ : ∃ χ : CoreArithmeticInjNs2 h 3 → IsPolynomialRingsEqPred490 D.n ℝ → ℂ, ∀ a, ∀ x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l),
      𝒥 (arithmeticAction a.1.1 x) * (MatrixLinearNs2372.den a.1.2.1 (τ x)).det ^ b = χ a x * (D.detDef_26 (IsAbsPropPred2 D a.1.1) x ^ p * 𝒥 x) :=
    ⟨fun a x => 𝒥 (arithmeticAction a.1.1 x) * (MatrixLinearNs2372.den a.1.2.1 (τ x)).det ^ b / (D.detDef_26 (IsAbsPropPred2 D a.1.1) x ^ p * 𝒥 x),
      fun a x hx => (div_mul_cancel₀ _ (ideal_zmod_eventually_lem a x hx)).symm⟩
  have c1 : ∀ a, ∀ x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), χ a x * star (χ a y) = 1 := fun a x hx => by
    have linear_recurrence_eq_lem_500 := matrix_mem_of_det_lem (K := J (Fin g) ℂ) (by
      rw [matrix_det_eq_lem_72, ← MatrixLinearNs2372.CoreArithmeticNs4000.matrix_eq_lem_1354, ← matrix_eq_lem_906, ← map_mul, ← map_mul, SymplecticGroup.mem_iff'.1 a.1.2.2]) (cont_eq_of_diff_matrix_lem h a hx) (cont_eq_of_diff_matrix_lem h a hy)
    have e1 := (P.2 _ (fx a x hx)).2 _ (fx a y hy)
    have e2 := (P.2 x hx).2 y hy
    have matrix_linear_eq_lem_9940 := congrArg star (c0 a y hy)
    have matrix_linear_eq_lem_662 := det_ne_zero_lem_126 h hx hy
    rw [(absDef_130 (sumDef_8 h hy).1).1, (absDef_130 (sumDef_8 h (fx a y hy)).1).1] at linear_recurrence_eq_lem_500
    rw [← det_iff_lem_18] at matrix_linear_eq_lem_662
    simp only [star_mul', star_pow] at matrix_linear_eq_lem_9940
    refine mul_right_cancel₀ (mul_ne_zero P.1 (pow_ne_zero b matrix_linear_eq_lem_662)) ?_
    nth_rw 1 [← e2]
    rw [← linear_recurrence_eq_lem_500, ← det_eq_lem_90 hB a.2.1 hx.1 hy.1]
    linear_combination (MatrixLinearNs2372.den a.1.2.1 (τ x)).det ^ b * star (MatrixLinearNs2372.den a.1.2.1 (τ y)).det ^ b * e1 -
      ((matrix_norm_sum_eq_lem D B₀ (arithmeticAction a.1.1 y))ᴴ * matrix_linear_mem_lem_2370 D.L ℂ * matrix_norm_sum_eq_lem D B₀ (arithmeticAction a.1.1 x)).det ^ p * (star (𝒥 (arithmeticAction a.1.1 y)) *
        star (MatrixLinearNs2372.den a.1.2.1 (τ y)).det ^ b * c0 a x hx + χ a x * (D.detDef_26 (IsAbsPropPred2 D a.1.1) x ^ p * 𝒥 x) * matrix_linear_eq_lem_9940)
  have c2 : ∀ a, ∀ x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), χ a x = χ a y := fun a x hx =>
    mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (c1 a y hy)) ((c1 a x hx).trans (c1 a y hy).symm)
  have matrix_linear_eq_lem_12938 : ∀ a a', χ (a * a') y = χ a y * χ a' y := fun a a' => mul_right_cancel₀ (ideal_zmod_eventually_lem (a * a') y hy) (by
    rw [← c0 _ y hy, Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, artin_galois_eq_lem_6384, (((abelian_heights_eq_lem_1568 g).2.1 a'.1.2).2 _ (sumDef_8 h hy)).2,
      ← a'.2.2.2.2 y hy, show IsAbsPropPred2 D (a.1.1 * a'.1.1) = IsAbsPropPred2 D a.1.1 * IsAbsPropPred2 D a'.1.1 from matrix_eq_lem_940 _ _, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_25450 core_arithmetic_eq_lem_4782 core_arithmetic_mem_lem_478 hy.1
        (CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_812 (polynomial_rings_eq_lem_90 a'.2.1)).1 ((CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_812 (polynomial_rings_eq_lem_90 a'.2.1)).2.2 y hy.1), det_mul, ← c2 a _ (fx a' y hy)]
    linear_combination (MatrixLinearNs2372.den a'.1.2.1 (τ y)).det ^ b * c0 a _ (fx a' y hy) +
      χ a (arithmeticAction a'.1.1 y) * D.detDef_26 (IsAbsPropPred2 D a.1.1) (arithmeticAction a'.1.1 y) ^ p * c0 a' y hy)
  exact ⟨⟨⟨fun a => χ a y, mul_right_cancel₀ (left_ne_zero_of_mul_eq_one (c1 1 y hy)) (by rw [← matrix_linear_eq_lem_12938, one_mul, one_mul])⟩, matrix_linear_eq_lem_12938⟩,
    fun a => ⟨c1 a y hy, fun x hx => (c0 a x hx).trans (congrArg (· * _) (c2 a x hx))⟩⟩
theorem sum_eq_lem_4 (s1 : ComplexAnalyticNs196 sum_iff_lem.toSubring (IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 y))) (s2 : ComplexAnalyticNs196 sum_iff_lem.toSubring (I • matrixMatrixDef_14 (artinGaloisDef_132 (τ y)))) (a : CoreArithmeticInjNs2 h 3)
    (hx : x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) : 𝒥 (arithmeticAction a.1.1 x) * (MatrixLinearNs2372.den a.1.2.1 (τ x)).det ^ b = D.detDef_26 (IsAbsPropPred2 D a.1.1) x ^ p * 𝒥 x := by
  obtain ⟨φ, c⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_412 h hB P hy
  have g2 := det_norm_ne_zero_lem_2 (sumDef_8 h hy)
  rw [← det_iff_lem_18] at g2
  have p1 := (core_arithmetic_iff_lem_1020 D y).symm.trans (det_ne_zero_lem_52 hB hy.1).2
  have p2 := matrix_linear_eq_lem_8594 (sumDef_8 h hy)
  generalize IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 y) = H, I • matrixMatrixDef_14 (artinGaloisDef_132 (τ y)) = H' at s1 s2 p1 p2
  have combinatoricsGraphDef_634 : ∀ a : CoreArithmeticInjNs2 h 3, φ a * (coreArithmeticDef_2384 H * coreArithmeticDef_2886 a.1.1.1 * coreArithmeticDef_2384 H + (1 - coreArithmeticDef_2384 H)).det ^ p = (coreArithmeticDef_2384 H' * coreArithmeticDef_2886 a.1.2.1 * coreArithmeticDef_2384 H' + (1 - coreArithmeticDef_2384 H')).det ^ b ∧
      (coreArithmeticDef_2384 H' * coreArithmeticDef_2886 a.1.2.1 * coreArithmeticDef_2384 H' + (1 - coreArithmeticDef_2384 H')).det ^ b ≠ 0 := fun a => by
    obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := complex_analytic_eq_lem_318 hB a.2.1 hy.1
    have f := matrix_linear_mem_lem_160 a.2.1 a.2.2.2.1 hy
    have e1 := det_eq_of_matrix_lem_252 (det_ne_zero_lem_52 hB hy.1).1 p1 (coreArithmeticDef_2886 a.1.1.1)
    have e2 := det_eq_of_matrix_lem_252 g2 p2 (coreArithmeticDef_2886 a.1.2.1)
    have matrix_linear_eq_lem_9940 := det_ne_zero_lem_126 h f hy
    rw [← det_iff_lem_18] at matrix_linear_eq_lem_9940
    rw [u1, ← Matrix.mul_assoc _ _ u, det_mul _ u, core_arithmetic_eq_lem_20322] at e1
    rw [cont_eq_of_diff_matrix_lem h a hy, ← Matrix.mul_assoc (matrixDef_792 _), det_mul] at e2
    refine ⟨mul_right_cancel₀ (mul_ne_zero P.1 (pow_ne_zero b g2)) ?_, pow_ne_zero _ (left_ne_zero_of_mul (e2.trans_ne
      (mul_ne_zero matrix_linear_eq_lem_9940 (((abelian_heights_eq_lem_1568 g).2.1 _).2 _ (sumDef_8 h hy)).1)))⟩
    nth_rw 1 [← (P.2 y hy).2 y hy]
    rw [mul_left_comm _ C, ← mul_pow, e2, mul_mul_mul_comm, ← mul_pow, e1]
    linear_combination (MatrixLinearNs2372.den a.1.2.1 (τ y)).det ^ b * (P.2 _ f).2 y hy -
      star (𝒥 y) * ((matrix_norm_sum_eq_lem D B₀ y)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ * matrix_norm_sum_eq_lem D B₀ (arithmeticAction a.1.1 y)).det ^ p * (c a).2 y hy
  have u0 := fun a => right_ne_zero_of_mul ((combinatoricsGraphDef_634 a).1.trans_ne (combinatoricsGraphDef_634 a).2)
  have g1 := pow_mem (det_mem_of_matrix_lem_24 (A := fun m : ℤ => coreArithmeticDef_2886 (a ^ m).1.1.1) (matrix_linear_mem_of_matrix_lem_54 ((Units.coeHom _).comp ((MonoidHom.fst _ _).comp
    (CoreArithmeticInjNs2 h 3).subtype)) (γ := a) (((card_abs_eq_lem_4 D 3).1 _).1 a.2.1).2) (coreArithmeticDef_2384 H) (coreArithmeticDef_2384 H) (1 - coreArithmeticDef_2384 H)) p
  have coreArithmeticDef_2204 := pow_mem (det_mem_of_matrix_lem_24 (A := fun m : ℤ => coreArithmeticDef_2886 (a ^ m).1.2.1) (matrix_linear_mem_of_matrix_lem_54 ((Submonoid.subtype _).comp ((MonoidHom.snd _ _).comp
    (CoreArithmeticInjNs2 h 3).subtype)) (γ := a) a.2.2.1) (coreArithmeticDef_2384 H') (coreArithmeticDef_2384 H') (1 - coreArithmeticDef_2384 H')) b
  have i := matrix_linear_eq_of_submodule_lem_42 (left_ne_zero_of_mul_eq_one (c a).1) (Function.ne_iff.2 ⟨0, u0 (a ^ (0 : ℤ))⟩) g1 (Set.mem_of_eq_of_mem
    (funext fun m => (congrArg (· * _) (map_zpow φ a m).symm).trans (combinatoricsGraphDef_634 (a ^ m)).1) coreArithmeticDef_2204)
  have z : φ a ∈ sum_iff_lem := Set.mem_of_eq_of_mem (eq_div_of_mul_eq (u0 a) (combinatoricsGraphDef_634 a).1)
    (sum_iff_lem.div_mem (pow_mem (det_mem_of_matrix_lem_18 s2 _) b) (pow_mem (det_mem_of_matrix_lem_18 s1 _) p))
  have := small i fun σ => by
    have := matrix_norm_eq_lem_6 z σ
    rw [(c a).1, map_one, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at this
    rw [map_div₀, map_sub, map_one, map_ofNat, norm_div, Complex.norm_ofNat, div_lt_one three_pos]
    linarith [norm_sub_le (σ (φ a)) 1, norm_one (α := ℂ)]
  rw [(c a).2 x hx, sub_eq_zero.1 ((div_eq_zero_iff.1 this).resolve_right three_ne_zero), one_mul]
end

theorem core_arithmetic_eq_lem_20566 (k : ArtinGaloisStruct496) (matrix_linear_exists_lem_470 : MatrixLinearNs2372.IsArtinGaloisExistsPred504) (nu : CoreArithmeticNs938) (core_arithmetic_eq_lem_10620 : IsConvexMeasureExistsPred44) (mvpolyPolyDef_976 : CardStruct10) (sp : IsSubmoduleLogAbsExistsPred) (mvpolyPolyDef_720 : IsMatrixLinearExistsPred208) (combinatoricsGraphDef_234 : IsMatrixLinearExistsPred504) : MatrixLinearNs1676.IsDetNormExistsPred2 := fun n g =>
  ⟨1, one_pos, fun D l r τ B q p b 𝒥 C n1 s1 h a _ C0 e => by
    rw [one_mul, one_mul, pow_one]
    refine ⟨⟨a, artin_galois_prop_lem_1672 h k⟩, ⟨C, C0, e⟩, fun γ m δ c1 c2 matrix_linear_eq_lem_12938 x hx => ?_⟩
    replace h := core_arithmetic_eq_lem_438 h (Nat.le_add_right B (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs)
    have linear_recurrence_eq_lem_486 : |(matrix_linear_mem_lem_2370 D.L ℤ).det| ≤ (B + (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs : ℕ) := by push_cast; omega
    obtain ⟨B₀, hB⟩ := CombinatoricsGraphNs1064.P.matrixDef_10 (D := D)
    obtain ⟨C', P⟩ := matrix_linear_exists_of_det_norm_lem h hB k a C0 e
    obtain ⟨y, hy, Z, -, s⟩ := (artin_galois_eq_lem_5126 mvpolyPolyDef_720 combinatoricsGraphDef_234 n g q).choose_spec D l r τ _ n1 s1 linear_recurrence_eq_lem_486 h x hx
    obtain ⟨_, _, _, -, t⟩ := (polynomial_rings_eq_lem_4332 matrix_linear_exists_lem_470 nu core_arithmetic_eq_lem_10620 mvpolyPolyDef_976 sp n g q).choose_spec D l r τ _ n1 s1 linear_recurrence_eq_lem_486 h
    obtain ⟨_, _, -, t1, t2⟩ := (t Z _ le_rfl).2 y hy s
    exact sum_eq_lem_4 h hB P hy t1.1 t2.1 ⟨(γ, δ), m, c1, c2, matrix_linear_eq_lem_12938⟩ hx⟩

end PureShimura.CoreArithmeticNs3740.R
