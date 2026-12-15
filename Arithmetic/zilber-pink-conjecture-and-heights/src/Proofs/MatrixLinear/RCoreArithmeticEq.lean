import Proofs.MatrixLinear.RCoreArithmetic2886
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.RMatrixLinearLe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.R
open Matrix Complex PureShimura.L
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 artinGaloisDef_1040 absDef_314 artinGaloisDef_132 matrixDef_792 matrixDef_106 toR combinatoricsGraphDef_32 matrixMatrixDef_80 PolynomialRingsNs660 IsPolynomialRingsExistsPred102 matrix_linear_eq_lem_7998 abelian_heights_eq_lem_1568)
open MatrixLinearNs2372.CoreArithmeticNs4000 (matrixMatrixDef_14)
open W (CombinatoricsGraphNs186 CoreArithmeticNs86 SchemesCurvesNs450 artin_galois_iff_lem_86 coreArithmeticDef_224 MatrixLinearReductionNs IsPolynomialRingsNeZeroPred IsMatrixMatrixExistsPred24)
open CombinatoricsGraphNs1064 (matrixMatrixDef_4 tensorKronecker IsAbsPropPred2)
open MatrixLinearNs2372.MatrixLinearNs1854.T (matrix_eq_lem_2440 matrix_mem_lem_2 core_arithmetic_eq_lem_9436 up)
open CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62 det_eq_lem_358 matrix_linear_le_lem_12 E computable_eq_lem_48)
open AbelianHeightsNs16 (matrix_norm_sum_eq_lem)
open W (IsMultiplicativeSpectrumPoint)
open PureShimura.CoreArithmeticNs3740.T (witt_subspace_eq_of_mvpoly_poly_lem)
variable {D : PolynomialRingsNs280} {g B : ℕ} {q : ℚ} {l : CoreArithmeticNs1920 D.n ℚ} {r : Fin D.n → AbelianHeightsNs14 g ℚ} {τ : IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g} {x y v : IsPolynomialRingsEqPred490 D.n ℝ} {ξ : IsPolynomialRingsEqPred490 D.n ℂ}
  {σ : ArtinGaloisNs1088 g} {T : ℝ} {B₀ : MatrixLinearNs718 D.L D.y₀}
section
variable (hB : IsFrame D.L D.y₀ D.y₀ B₀)
include hB
end
section
variable (h : ConvexMeasureNs1758 D l r τ B q) (hB : IsFrame D.L D.y₀ D.y₀ B₀) {𝒥 : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {p b : ℕ}
include h hB
end
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
end
theorem core_arithmetic_eq_lem_16956 (sp : MatrixLinearNs822) (n : ℕ) : PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 9) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c : ℕ) => ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q A : Matrix ι ι ℝ) (U : Set (Matrix ι ι ℤ))
    (P P' : Matrix ι ι ℤ) (T : ℝ), Fintype.card ι ≤ n → 2 ≤ T → P * P' = 1 → Q.PosDef → A ^ 3 = -A → A ∈ Submodule.span ℝ (matrixMatrixDef_80 '' U) →
    (∀ u ∈ U, (∀ i j, |((P' * u * P) i j : ℝ)| ≤ T) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧ (matrixMatrixDef_80 u)ᵀ * Q = -(Q * matrixMatrixDef_80 u)) →
    CoreArithmeticNs3798 (T ^ c) P P' (I • matrixMatrixDef_14 A) := by
  obtain ⟨c₀, sp⟩ := PureShimuraBounds.CoreArithmeticNs3752.val_le_lem_282 sp n
  refine ⟨3 * c₀ + 3, fun ι _ _ Q A U P P' T n1 t e hQ hA hs hU => ?_⟩
  obtain ⟨c, c1, sp⟩ := sp _ n1
  let ε := (Fintype.equivFin ι).symm
  have e' : matrixMatrixDef_80 P * matrixMatrixDef_80 P' = 1 := by rw [← matrix_eq_lem_2440, e]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have k : ∀ u : Matrix ι ι ℤ, matrixMatrixDef_80 ((P' * u * P).submatrix ε ε) = (matrixMatrixDef_80 P' * matrixMatrixDef_80 u * matrixMatrixDef_80 P).submatrix ε ε := fun u => by
    rw [← matrix_eq_lem_2440, ← matrix_eq_lem_2440]; rfl
  have matrix_linear_eq_lem_8260 : ∀ {X Y : Matrix ι ι ℝ}, X = -Y → X.submatrix ε ε = -Y.submatrix ε ε := fun h => h ▸ rfl
  have T1 := (Nat.floor_le (zero_le_two.trans t)).trans_eq (pow_one T).symm
  obtain ⟨d, d0, d1, d2⟩ := sp (((matrixMatrixDef_80 P)ᴴ * Q * matrixMatrixDef_80 P).submatrix ε ε) ((matrixMatrixDef_80 P' * A * matrixMatrixDef_80 P).submatrix ε ε)
    ((fun u => (P' * u * P).submatrix ε ε) '' U) ⌊T⌋₊ ((hQ.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2
      (IsUnit.of_mul_eq_one _ e'))).submatrix ε.injective) (by
      rw [pow_three, submatrix_mul_equiv, submatrix_mul_equiv]
      refine matrix_linear_eq_lem_8260 ?_
      linear_combination (norm := noncomm_ring) matrixMatrixDef_80 P' * (hA + A * e' * A * matrixMatrixDef_80 P * matrixMatrixDef_80 P' * A + A * A * e' * A) * matrixMatrixDef_80 P)
    (Submodule.mem_comap (f := (reindexLinearEquiv ℝ ℝ ε.symm ε.symm).toLinearMap ∘ₗ LinearMap.mulRight ℝ (matrixMatrixDef_80 P) ∘ₗ
      LinearMap.mulLeft ℝ (matrixMatrixDef_80 P')).1 (Submodule.span_le.2 (by
        rintro _ ⟨u, m, rfl⟩
        exact Submodule.subset_span ⟨_, ⟨u, m, rfl⟩, k u⟩) hs)) (by
      rintro _ ⟨u, m, rfl⟩
      refine ⟨fun i j => ?_, ?_, ?_⟩
      · rw [Int.natCast_floor_eq_floor (zero_le_two.trans t), Int.le_floor, Int.cast_abs]
        exact (hU u m).1 _ _
      · rintro _ ⟨u', m', rfl⟩
        rw [submatrix_mul_equiv, submatrix_mul_equiv]
        congr 1
        linear_combination (norm := noncomm_ring) P' * ((hU u m).2.1 u' m' + u * e * u' - u' * e * u) * P
      · have e2 := congrArg transpose e'
        rw [transpose_mul, transpose_one] at e2
        rw [k, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, conjTranspose_eq_transpose_of_trivial, transpose_mul,
          transpose_mul]
        refine matrix_linear_eq_lem_8260 ?_
        linear_combination (norm := noncomm_ring) (matrixMatrixDef_80 P)ᵀ * ((hU u m).2.2 + (matrixMatrixDef_80 u)ᵀ * e2 * Q + Q * e' * matrixMatrixDef_80 u) * matrixMatrixDef_80 P)
  have linear_recurrence_eq_lem_500 : ∀ i j, (coreArithmeticDef_2886 P' * I • matrixMatrixDef_14 A * coreArithmeticDef_2886 P) i j = I * (matrixMatrixDef_80 P' * A * matrixMatrixDef_80 P).submatrix ε ε (ε.symm i) (ε.symm j) := fun i j => by
    rw [submatrix_apply, ε.apply_symm_apply, ε.apply_symm_apply, mul_smul_comm, smul_mul_assoc, ← MatrixLinearNs2372.CoreArithmeticNs4000.matrix_eq_lem_2388, ← MatrixLinearNs2372.CoreArithmeticNs4000.matrix_eq_lem_2388,
      ← map_mul, ← map_mul]
    rfl
  refine ⟨?_, d, d0, le_trans (by exact_mod_cast d1) ((up t (Nat.cast_nonneg _) T1 c).trans (computable_le_lem_16 t (by omega))), fun i j => ?_⟩
  · convert ((matrix_eq_lem_690 _ P).mul (show ComplexAnalyticNs196 sum_iff_lem.toSubring _ from fun i j => (linear_recurrence_eq_lem_500 i j).symm ▸ matrix_linear_eq_zero_lem_558 (d2 _ _).2)).mul (matrix_eq_lem_690 _ P') using 1
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ (coreArithmeticDef_2886 P), ← map_mul, e, map_one, one_mul, mul_one]
  · rw [Matrix.smul_apply, linear_recurrence_eq_lem_500, pow_one]
    exact W.MatrixLinearNs852.mono (d2 _ _).1 ((mul_le_mul_of_nonneg_left ((Real.log_le_self (by positivity)).trans ((pow_one _).ge.trans
      (up t (Nat.cast_nonneg _) T1 1))) c.cast_nonneg).trans ((witt_subspace_eq_of_mvpoly_poly_lem _ _ t).trans (computable_le_lem_16 t (by omega))))
theorem matrix_linear_mem_lem_1002 (matrix_linear_exists_lem_470 : PureShimuraBounds.CoreArithmeticNs3752.IsArtinGaloisExistsPred504) (nu : MatrixLinearNs1174) (core_arithmetic_eq_lem_10620 : MatrixLinearNs1074) (mvpolyPolyDef_976 : MatrixLinearNs180) (sp : MatrixLinearNs822) : IsDetAbsLePred4 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 14)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c q D _ l r τ B => ∃ m V R, MatrixLinearNs2588 l r m V R ∧
    ∀ (Z : ℕ) (T : ℝ), (B + Z + 2) ^ c ≤ T → (2 ≤ T ∧ m ≤ T ∧ B + q ≤ T) ∧ ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), IsMultiplicativeSpectrumPoint D Z y → ∃ P δ, WittSubspaceNs580 D τ y T P δ ∧
      CoreArithmeticNs3798 T P.1 P⁻¹.1 (IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 y)) ∧ CoreArithmeticNs3798 T δ⁻¹.1 δ.1 (I • matrixMatrixDef_14 (artinGaloisDef_132 (τ y))) := fun n g q => by
  obtain ⟨c, matrix_linear_exists_lem_476⟩ := matrix_linear_exists_lem_476 matrix_linear_exists_lem_470 core_arithmetic_eq_lem_10620 n g q
  obtain ⟨c', tr⟩ := matrix_linear_le_lem_642 nu mvpolyPolyDef_976 n
  obtain ⟨c₁, sp⟩ := core_arithmetic_eq_lem_16956 sp (n + (g + g))
  obtain ⟨_, -, nu⟩ := nu n
  refine ⟨c * ((n + (c' + 1) * n + (c' + 2)) * c₁ + 1), fun D l r τ B n1 s1 linear_recurrence_eq_lem_486 h => ?_⟩
  obtain ⟨m, V, R, z, matrix_linear_exists_lem_476⟩ := matrix_linear_exists_lem_476 D l r τ B n1 s1 linear_recurrence_eq_lem_486 h
  refine ⟨m, V, R, z, fun Z T' l' => ?_⟩
  obtain ⟨⟨t, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩, matrix_linear_exists_lem_476⟩ := matrix_linear_exists_lem_476 Z
  rw [pow_mul] at l'
  generalize ((B : ℝ) + Z + 2) ^ c = T at *
  have l1 := (le_self_pow₀ (one_le_two.trans t) (Nat.add_one_ne_zero _)).trans l'
  have sqrtNormIntegralDef := (pow_mul _ _ _).ge.trans ((computable_le_lem_16 t (Nat.le_succ _)).trans l')
  have t' := t.trans (le_self_pow₀ (one_le_two.trans t) (n := n + (c' + 1) * n + (c' + 2)) (by omega))
  have mvpolyPolyDef_182 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P P' : Matrix ι ι ℤ} {H}, CoreArithmeticNs3798 ((T ^ (n + (c' + 1) * n + (c' + 2))) ^ c₁) P P' H →
      CoreArithmeticNs3798 T' P P' H := fun ⟨a, d, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ => ⟨a, d, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406.trans sqrtNormIntegralDef, fun i j => W.MatrixLinearNs852.mono (polynomial_rings_eq_lem_3516 i j) (by rwa [pow_one, pow_one])⟩
  refine ⟨⟨t.trans l1, t2.trans l1, matrix_linear_lt_lem_352.trans l1⟩, fun y hy s => ?_⟩
  obtain ⟨P, δ, matrix_linear_exists_lem_476⟩ := matrix_linear_exists_lem_476 y hy s.1
  obtain ⟨U, u⟩ := tr D g l r τ B q m V R y Z _ P n1 h z hy s t t1 t2 matrix_linear_le_lem_2088 matrix_linear_exists_lem_476.hP
  obtain ⟨U', u1, core_arithmetic_eq_lem_20322⟩ := submodule_le_lem_72 h z hy u t t2 matrix_linear_lt_lem_352
  obtain ⟨mvpolyPolyDef_950, -, core_arithmetic_eq_lem_9840, -⟩ := (matrix_linear_eq_lem_7998 g).1 _ (sumDef_8 h hy)
  have cs := (nu D n1 y hy.1 y hy.1).2.2.2.2.2.2.2
  refine ⟨P, δ, matrix_linear_exists_lem_476.mono (by linarith) l1, ?_, mvpolyPolyDef_182 (sp _ _ _ U' _ _ _ (by simp) t' (MatrixLinearNs2372.MatrixLinearNs1854.T.core_arithmetic_eq_lem_44 δ) core_arithmetic_eq_lem_9840
    (by rw [pow_three, mvpolyPolyDef_950, mul_neg_one]) u1 fun A a => ⟨fun i j => ?_, (core_arithmetic_eq_lem_20322 A a).2.2.2, ?_⟩)⟩
  · rw [IsPolyCoeffNatDegNeZeroPred, matrix_eq_lem_400]
    refine mvpolyPolyDef_182 (sp _ _ _ (ad D.L ℤ '' U) _ _ _ (by simp; omega) t' P.mul_inv (matrix_linear_eq_lem_5762 (matrix_linear_mem_lem_2604 hy.1)) (matrix_linear_mem_lem_2604 hy.1).1
      (Submodule.mem_comap (f := matrixDef_478 D.L ℝ).1 (Submodule.span_le.2 ?_ u.1)) ?_)
    · rintro _ ⟨a, m, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨a, m, rfl⟩, (matrix_sum_eq_lem_24 a).symm⟩
    rintro _ ⟨a, m, rfl⟩
    obtain ⟨-, a2, a3, polynomial_rings_le_lem_1128⟩ := u.2 a m
    refine ⟨fun i j => ?_, ?_, ?_⟩
    · rw [mul_assoc]
      refine (mvpolyPolySuppDef_10 hy.1 (fun v w => (cs v w).2) t t1 (k := c' + 1) (fun i => (matrix_linear_exists_lem_476.hP i).trans (le_self_pow₀ (one_le_two.trans t)
        (by omega))) (w := ad D.L ℤ a *ᵥ P.1ᵀ j) ?_ i).trans (computable_le_lem_16 t (by nlinarith))
      rw [submodule_abs_exists_lem_46, show (ad D.L ℤ a).map _ = _ from (matrix_sum_eq_lem_24 a).symm]
      exact (cs _ _).1.trans (matrix_linear_le_lem_98 t a3 ((matrix_linear_exists_lem_476.hP j).trans_eq (pow_one T).symm) (core_arithmetic_le_lem_3396 hy.1 _))
    · rintro _ ⟨a', m', rfl⟩
      exact matrix_eq_lem_2382 (by rw [matrix_eq_lem_2440, matrix_eq_lem_2440, ← matrix_sum_eq_lem_24, ← matrix_sum_eq_lem_24, ← sub_eq_zero, ← matrix_linear_eq_lem_4996, polynomial_rings_le_lem_1128 a' m', sum_eq_zero_lem_176])
    · have := matrix_linear_eq_lem_4996 (L := D.L) y (card_iff_lem_18 a)
      rw [a2, sum_eq_zero_lem_176] at this
      rw [← matrix_sum_eq_lem_24, PureShimura.L.matrixMatrixDef_250, matrixDef_210]
      linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2 : ℝ) • (matrix_linear_mem_lem_2370 D.L ℝ * (this * ad D.L ℝ y + ad D.L ℝ y * this)) -
        matrix_linear_eq_lem_290 (L := D.L) (card_iff_lem_18 a) * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)
  · have := matrix_linear_exists_lem_476.hA _ (core_arithmetic_eq_lem_20322 A a).1 i j
    rw [← matrix_eq_lem_2440, ← matrix_eq_lem_2440, matrix_linear_eq_lem_6066 (sumDef_8 h hy) (core_arithmetic_eq_lem_20322 A a).1 (core_arithmetic_eq_lem_20322 A a).2.1] at this
    exact abs_le_lem_1710 t (this.trans ((mul_le_mul_of_nonneg_left (core_arithmetic_eq_lem_20322 A a).2.2.1 (by linarith)).trans ((pow_succ' _ _).ge.trans (computable_le_lem_16 t (by omega)))))
  · have : _ = _ := (core_arithmetic_eq_lem_20322 A a).1
    rw [MatrixLinearNs2372.matrixMatrixDef_250]
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -this * artinGaloisDef_132 (τ y) - J (Fin g) ℝ * (core_arithmetic_eq_lem_20322 A a).2.1
theorem matrix_linear_exists_lem_888 (mvpolyPolyDef_720 : MatrixLinearNs1016) (combinatoricsGraphDef_234 : MatrixLinearNs700) : IsDetAbsLePred4 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 33)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c _ D _ l _ _ B => ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), ∃ x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), ∃ Z ≤ (B + 2) ^ c, IsMultiplicativeSpectrumPoint D Z x :=
  fun n g q => by
  obtain ⟨c, mvpolyPolyDef_720⟩ := mvpolyPolyDef_720 n
  obtain ⟨c', combinatoricsGraphDef_234⟩ := combinatoricsGraphDef_234 n
  refine ⟨(2 * c + 3) * c', fun D l r τ B n1 s1 linear_recurrence_eq_lem_486 h y hy => ?_⟩
  obtain ⟨y, hy, IsConvexMeasureExistsPred82, -⟩ := mvpolyPolyDef_720 D B n1 s1 linear_recurrence_eq_lem_486 B l y h.inv.1 h.inv.2.2.1 hy
  obtain ⟨x, s, -, f⟩ := combinatoricsGraphDef_234 D B n1 s1 linear_recurrence_eq_lem_486 ((B + B + 2) ^ c + B) (fun _ => l) y (by positivity)
    (fun _ => ⟨h.inv.1, h.inv.2.2.1.imp fun _ k => ⟨k.1, k.2.1.trans (by omega), k.2.2⟩, hy.2⟩)
    ⟨IsConvexMeasureExistsPred82.1, fun a n => (IsConvexMeasureExistsPred82.2 a n).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (core_arithmetic_le_lem_3396 IsConvexMeasureExistsPred82.1 _))⟩
  refine ⟨x, ⟨s.1.1, f 0⟩, _, ?_, s⟩
  rw [pow_mul, pow_add, pow_mul]
  refine Nat.pow_le_pow_left ?_ _
  have := Nat.pow_le_pow_left (show B + B + 2 ≤ (B + 2) ^ 2 by nlinarith) c
  have := Nat.one_le_pow c ((B + 2) ^ 2) (by positivity)
  nlinarith [Nat.zero_le (B ^ 3 * ((B + 2) ^ 2) ^ c), Nat.zero_le (B ^ 2 * ((B + 2) ^ 2) ^ c)]
end PureShimura.CoreArithmeticNs3740.R
