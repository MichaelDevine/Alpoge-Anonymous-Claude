import Proofs.MatrixLinear.HExpCardSum
import Proofs.CoreArithmetic.AbelianHeightsNs314
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.RCoreArithmeticEq
import Proofs.MatrixLinear.MatrixLinearNs1846MatrixLinearNs2566
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.R.H
open Matrix Complex IntermediateField
open MatrixLinearNs1846.P hiding det star
section
variable {T : ℝ} {k k' : ℕ} {x y : ℂ} {a b c : Type}
variable (t : 2 ≤ T)
include t
end
end PureShimura.CoreArithmeticNs3740.R.H
namespace PureShimura.CoreArithmeticNs3740.R.H
open Matrix Complex PureShimura.L
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 artinGaloisDef_1040 absDef_314 artinGaloisDef_132 matrixDef_792 matrixDef_106 toR combinatoricsGraphDef_32 matrixMatrixDef_80 PolynomialRingsNs660 IsPolynomialRingsExistsPred102 matrix_linear_eq_lem_7998 abelian_heights_eq_lem_1568)
open MatrixLinearNs2372.CoreArithmeticNs4000 (matrixMatrixDef_14)
open W (SchemesCurvesNs450 artin_galois_iff_lem_86 coreArithmeticDef_224 MatrixLinearReductionNs IsPolynomialRingsNeZeroPred IsMatrixMatrixExistsPred24)
open CombinatoricsGraphNs1064 (matrixMatrixDef_4 tensorKronecker IsAbsPropPred2)
open MatrixLinearNs2372.MatrixLinearNs1854.T (matrix_eq_lem_2440 matrix_mem_lem_2 core_arithmetic_eq_lem_9436 up)
open CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62 det_eq_lem_358 matrix_linear_le_lem_12 E computable_eq_lem_48)
open AbelianHeightsNs16 (matrix_norm_sum_eq_lem)
open W (IsMultiplicativeSpectrumPoint)
open PureShimura.CoreArithmeticNs3740.T (witt_subspace_eq_of_mvpoly_poly_lem)
variable {D : PolynomialRingsNs280} {g B : ℕ} {q : ℚ} {l : CoreArithmeticNs1920 D.n ℚ} {r : Fin D.n → AbelianHeightsNs14 g ℚ} {τ : IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g} {x y v : IsPolynomialRingsEqPred490 D.n ℝ} {ξ : IsPolynomialRingsEqPred490 D.n ℂ}
  {σ : ArtinGaloisNs1088 g} {T : ℝ} {B₀ : MatrixLinearNs718 D.L D.y₀}
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
end
theorem core_arithmetic_eq_lem_16956 (sp : PureShimura.MatrixLinearNs1846.MatrixLinearNs822) (n : ℕ) : PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 13) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c : ℕ) => ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q A : Matrix ι ι ℝ) (U : Set (Matrix ι ι ℤ))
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
    exact MatrixLinearNs1846.P.mono (d2 _ _).1 ((mul_le_mul_of_nonneg_left ((Real.log_le_self (by positivity)).trans ((pow_one _).ge.trans
      (up t (Nat.cast_nonneg _) T1 1))) c.cast_nonneg).trans ((witt_subspace_eq_of_mvpoly_poly_lem _ _ t).trans (computable_le_lem_16 t (by omega))))
theorem matrix_linear_mem_lem_1002 (matrix_linear_exists_lem_470 : PureShimuraBounds.CoreArithmeticNs3752.IsArtinGaloisExistsPred504) (nu : MatrixLinearNs1174) (core_arithmetic_eq_lem_10620 : MatrixLinearNs1074) (mvpolyPolyDef_976 : MatrixLinearNs180) (sp : PureShimura.MatrixLinearNs1846.MatrixLinearNs822) : IsDetAbsLePred4 (h_step_hyp_11836 := (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 14)) (Sₜ := PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs2664.top) fun c q D _ l r τ B => ∃ m V R, MatrixLinearNs2588 l r m V R ∧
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
      CoreArithmeticNs3798 T' P P' H := fun ⟨a, d, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ => ⟨a, d, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406.trans sqrtNormIntegralDef, fun i j => MatrixLinearNs1846.P.mono (polynomial_rings_eq_lem_3516 i j) (by rwa [pow_one, pow_one])⟩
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
end PureShimura.CoreArithmeticNs3740.R.H
namespace PureShimura.CoreArithmeticNs3740.R.H
open Matrix Complex PureShimura.L
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 artinGaloisDef_1040 absDef_314 artinGaloisDef_132 matrixDef_792 matrixDef_106 toR combinatoricsGraphDef_32 matrixMatrixDef_80 PolynomialRingsNs660 IsPolynomialRingsExistsPred102 matrix_linear_eq_lem_7998 abelian_heights_eq_lem_1568)
open MatrixLinearNs2372.CoreArithmeticNs4000 (matrixMatrixDef_14)
open W (SchemesCurvesNs450 artin_galois_iff_lem_86 coreArithmeticDef_224 MatrixLinearReductionNs IsPolynomialRingsNeZeroPred IsMatrixMatrixExistsPred24)
open CombinatoricsGraphNs1064 (matrixMatrixDef_4 tensorKronecker IsAbsPropPred2)
open AbelianHeightsNs16 (matrix_norm_sum_eq_lem)
open W (IsMultiplicativeSpectrumPoint)
open MatrixLinearNs2372.MatrixLinearNs1854.T (matrix_eq_lem_2440 matrix_mem_lem_2)
variable {D : PolynomialRingsNs280} {g B : ℕ} {q : ℚ} {l : CoreArithmeticNs1920 D.n ℚ} {r : Fin D.n → AbelianHeightsNs14 g ℚ} {τ : IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {B₀ : MatrixLinearNs718 D.L D.y₀}
  {T : ℝ} {σ : ArtinGaloisNs1088 g}
section
variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {P P' : Matrix ι ι ℤ} {H : Matrix ι ι ℂ}
end
theorem matrix_linear_eq_lem_8800 (k : ArtinGaloisStruct496) (matrix_linear_exists_lem_470 : PureShimuraBounds.CoreArithmeticNs3752.IsArtinGaloisExistsPred504) : MatrixLinearNs1174 → MatrixLinearNs1074 → MatrixLinearNs180 → MatrixLinearNs1016 → MatrixLinearNs700 → PureShimura.MatrixLinearNs1846.MatrixLinearNs822 → MatrixLinearNs2704 → PureShimura.MatrixLinearNs1846.MatrixLinearNs1448 := fun nu core_arithmetic_eq_lem_10620 mvpolyPolyDef_976 mvpolyPolyDef_720 combinatoricsGraphDef_234 sp _ p b n g q => by
  obtain ⟨c₁, sc⟩ := matrix_linear_mem_lem_1002 matrix_linear_exists_lem_470 nu core_arithmetic_eq_lem_10620 mvpolyPolyDef_976 sp n g q
  obtain ⟨c₂, st⟩ := matrix_linear_exists_lem_888 mvpolyPolyDef_720 combinatoricsGraphDef_234 n g q
  obtain ⟨_, -, nu⟩ := nu n
  obtain ⟨c, e1, e2, matrix_linear_eq_lem_9940⟩ := PureShimuraBounds.CoreArithmeticNs3752.core_arithmetic_eq_lem_6160 <| show ∃ c, (c₂ + 1 + 1) * c₁ ≤ c ∧ c₁ ≤ c ∧ n + (g + g) + p + b + (g + g) ^ g + 23 ≤ c from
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
    MatrixLinearNs1846.P.mono (polynomial_rings_eq_lem_3516 i j) (by rwa [pow_one, pow_one])⟩⟩ t (core_arithmetic_le_lem_1308 _ (by omega)) t2 matrix_linear_le_lem_2088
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
      exact ⟨abelian_heights_prop_of_ideal_prime_lem_6 _ u1 h_step_hyp_11454, abelian_heights_prop_of_ideal_prime_lem_6 _ abelianHeightsDef_260 h_step_hyp_36454, artin_galois_ne_zero_lem_546 (combinatoricsGraphDef_234 x hx y hy) polynomial_rings_lt_lem_158 h_le_hyp_8910, det_exp_prop_of_matrix_card_lem t d1 d3 P₁.mul_inv P'.mul_inv core_arithmetic_eq_lem_20322 h_le_hyp_5392 _,
        det_exp_prop_of_matrix_card_lem t d2 core_arithmetic_le_lem_3474 (MatrixLinearNs2372.MatrixLinearNs1854.T.core_arithmetic_eq_lem_44 δ) (MatrixLinearNs2372.MatrixLinearNs1854.T.core_arithmetic_eq_lem_44 δ') complexAnalyticDef_38 h_le_hyp_10930 _⟩) fun s hs => by
      have := matrix_eq_zero_lem_198 (s • fun I => ∏ j, ((matrixDef_106 (τ y) * W)ᴴ * coreArithmeticDef_2886 (J (Fin g) ℤ) * coreArithmeticDef_2886 δ'⁻¹.1) j (I j))
      simp only [smul_dotProduct, ← matrix_det_prod_eq_lem_58, Matrix.mul_assoc _ (coreArithmeticDef_2886 δ'⁻¹.1), matrix_card_exists_lem (MatrixLinearNs2372.MatrixLinearNs1854.T.core_arithmetic_eq_lem_44 δ'), smul_eq_mul] at this
      exact mul_left_comm d s _ ▸ this hs
  obtain ⟨I, hI⟩ := matrix_linear_exists_lem_500 (τ y) δ
  have fin : (T₁ : ℝ) ^ 23 ≤ (T₁ + 2) ^ c := (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (computable_le_lem_16 (by linarith) (by omega))
  refine ⟨Function.ne_iff.2 ⟨.inr ⟨_, fun j => (primeDef_2 (sumDef_8 h hy) δ k₁.matrix_eq_zero_lem_168 (I j)).1⟩, pow_ne_zero b hI⟩, E * W.det ^ b,
    mul_ne_zero PolynomialRingsNs1206 (pow_ne_zero _ polynomial_rings_lt_lem_158), ?_⟩
  rintro (S | S) <;> refine MatrixLinearNs1846.P.mono ?_ fin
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
end PureShimura.CoreArithmeticNs3740.R.H
namespace PureShimura.CoreArithmeticNs3740.R.H
open Matrix Complex PureShimura.L
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 artinGaloisDef_1040 absDef_314 artinGaloisDef_132 matrixDef_792 matrixDef_106 toR combinatoricsGraphDef_32 matrixMatrixDef_80 PolynomialRingsNs660 IsPolynomialRingsExistsPred102 matrix_linear_eq_lem_7998 abelian_heights_eq_lem_1568)
open MatrixLinearNs2372.CoreArithmeticNs4000 (matrixMatrixDef_14)
open W (SchemesCurvesNs450 artin_galois_iff_lem_86 coreArithmeticDef_224 MatrixLinearReductionNs IsPolynomialRingsNeZeroPred IsMatrixMatrixExistsPred24)
open CombinatoricsGraphNs1064 (matrixMatrixDef_4 tensorKronecker IsAbsPropPred2)
open AbelianHeightsNs16 (matrix_norm_sum_eq_lem)
open MatrixLinearNs2372.MatrixLinearNs1854.T (matrix_eq_lem_2440 up core_arithmetic_eq_lem_9436)
open PureShimura.CoreArithmeticNs3740.T (clear matrix_eq_lem_2880 combinatorics_graph_exists_lem_160)
variable {g : ℕ} {σ σ' : ArtinGaloisNs1088 g}
theorem matrix_linear_eq_lem_3192 : MatrixLinearNs1074 → MatrixLinearNs2704 → PureShimura.MatrixLinearNs1846.MatrixLinearNs1662 → PureShimura.MatrixLinearNs1846.MatrixLinearNs318 → PureShimura.MatrixLinearNs1846.MatrixLinearNs486 := fun core_arithmetic_eq_lem_10620 IsNormLePred22 prod_eq_of_matrix_sum_lem is g => by
  obtain ⟨M₀, m0, prod_eq_of_matrix_sum_lem⟩ := prod_eq_of_matrix_sum_lem g
  obtain ⟨M₁, m1, is⟩ := is g
  refine ⟨M₀ * M₁, by positivity, fun M hM hd n q p b c₁ => ?_⟩
  obtain ⟨c₂, prod_eq_of_matrix_sum_lem⟩ := prod_eq_of_matrix_sum_lem M hM (dvd_of_mul_right_dvd hd)
  obtain ⟨c₃, is⟩ := is M hM (dvd_of_mul_left_dvd hd)
  obtain ⟨c₄, IsNormLePred22⟩ := IsNormLePred22 n g q
  obtain ⟨h_step_hyp_20200, core_arithmetic_eq_lem_10620⟩ := core_arithmetic_eq_lem_10620 n
  obtain ⟨K, e1, e2, matrix_linear_eq_lem_9940⟩ := PureShimuraBounds.CoreArithmeticNs3752.core_arithmetic_eq_lem_6160 <| show ∃ K, c₁ ≤ K ∧ 3 + 2 * c₄ ≤ K ∧ 2 * h_step_hyp_20200 ≤ K from ⟨c₁ + (3 + 2 * c₄) + 2 * h_step_hyp_20200, by omega, by omega, by omega⟩
  obtain ⟨L, f1, f2, linear_recurrence_eq_lem_228⟩ := PureShimuraBounds.CoreArithmeticNs3752.core_arithmetic_eq_lem_6160 <| show ∃ L, (K + 2) * c₁ ≤ L ∧ ((2 * c₄ + 2) * c₂ + 1 + 1 + 2) * c₃ ≤ L ∧ g + b + 1 ≤ L from
    ⟨(K + 2) * c₁ + ((2 * c₄ + 2) * c₂ + 1 + 1 + 2) * c₃ + (g + b + 1), by omega, by omega, by omega⟩
  refine ⟨L * 5, fun D l l' r r' τ τ' B B₀ 𝒥 h_step_hyp_55064 γ φ y n1 s1 linear_recurrence_eq_lem_486 hB h h' a f f' s i ideal_zmod_eventually_lem h_step_hyp_140 mvpolyPolyDef_504 => ?_⟩
  have hy : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l) := ⟨s.1.1, f⟩
  have hy' : arithmeticAction γ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l') := ⟨(matrix_linear_eq_lem_6378 a s.1).1, f'⟩
  obtain ⟨⟨δ, hδ⟩, U⟩ := ((IsNormLePred22 D l r τ B n1 s1 linear_recurrence_eq_lem_486 h).2.2 y hy).2 B s.1
  obtain ⟨U, u1, core_arithmetic_eq_lem_20322⟩ := U s
  obtain ⟨P, hP⟩ := (core_arithmetic_eq_lem_10620 D B n1 s1 linear_recurrence_eq_lem_486 3 B y s.1).1
  obtain ⟨Λ, F, q₀, core_arithmetic_le_lem_4728, q0, witt_subspace_eq_lem_336, h_eq_hyp_4494, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670⟩ := det_abs_exists_lem_2 (sumDef_8 h hy) (sumDef_8 h' hy') i
  have H := prod_eq_of_matrix_sum_lem _ (sumDef_8 h hy) ((B + B + 2) ^ c₄) U (fun A m => ⟨(core_arithmetic_eq_lem_20322 A m).2.2, (Commute.span_left (by
    rintro _ ⟨A', m', rfl⟩
    exact (matrix_eq_lem_2440 _ _).symm.trans ((congrArg matrixMatrixDef_80 ((core_arithmetic_eq_lem_20322 A' m').2.2 A m)).trans (matrix_eq_lem_2440 _ _))) _ u1).eq,
      by exact_mod_cast (core_arithmetic_eq_lem_20322 A m).2.1⟩) u1
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 H.1
  obtain ⟨-, s₀, s0, hs⟩ := is _ (sumDef_8 h hy) _ (sumDef_8 h' hy') φ B _ Λ (by positivity) i core_arithmetic_le_lem_4728 H
  obtain ⟨⟨-, t₁, t0, ht⟩, -, t₂, h_eq_hyp_5686, ht'⟩ := mvpolyPolyDef_504 ((B + 2) ^ K) (Nat.pow_le_pow_right (by omega) e1)
  have constantZero : (0 : ℝ) ≤ B := B.cast_nonneg
  have core_arithmetic_le_lem_5742 : (2 : ℝ) ≤ B + 2 := by linarith
  have x1 : ∀ k, (B : ℝ) ≤ (B + 2) ^ (k + 1) := fun k => le_trans (by linarith) (le_self_pow₀ (by linarith) k.add_one_ne_zero)
  have core_arithmetic_le_lem_5916 : ∀ k, ((B : ℝ) + B + 2) ^ k ≤ (B + 2) ^ (2 * k) := fun k =>
    (pow_le_pow_left₀ (by positivity) (by nlinarith) k).trans_eq (pow_mul _ 2 k).symm
  have core_arithmetic_le_lem_306 : ∀ k ≤ K, ((B : ℝ) + 2) ^ k ≤ ((B + 2) ^ K : ℕ) := fun k l => by push_cast; exact computable_le_lem_16 core_arithmetic_le_lem_5742 l
  obtain ⟨I, hI⟩ := matrix_linear_exists_lem_500 (τ y) δ
  obtain ⟨I', hI'⟩ : ∃ I, core_arithmetic_ne_zero_lem_632 D B₀ y (P.1.submatrix id I) ≠ 0 := by
    have := (det_ne_zero_lem_52 hB hy.1).1
    rw [Matrix.mul_assoc, ← matrix_card_exists_lem (P := P⁻¹.1ᵀ) (P' := P.1ᵀ) (M := matrix_linear_mem_lem_2370 D.L ℂ * matrix_norm_sum_eq_lem D B₀ y) (by
      rw [← transpose_mul, P.mul_inv, transpose_one]), ← Matrix.mul_assoc, matrix_det_prod_eq_lem_58] at this
    obtain ⟨I, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
    exact ⟨I, by rw [core_arithmetic_ne_zero_lem_632, Matrix.mul_assoc]; exact right_ne_zero_of_mul k⟩
  have v := fun j => (primeDef_2 (sumDef_8 h hy) δ hδ (I j)).1.trans (core_arithmetic_le_lem_5916 _)
  have w := fun j => (hP (I' j)).trans ((core_arithmetic_le_lem_5916 _).trans (core_arithmetic_le_lem_306 _ matrix_linear_eq_lem_9940))
  have a1 := ht (.inl ⟨P.1.submatrix id I', w⟩)
  have a2 := ht (.inr ⟨δ⁻¹.1.submatrix id I, fun j => (v j).trans (core_arithmetic_le_lem_306 _ (by omega))⟩)
  have a3 := ht' (.inl ⟨γ.1 * P.1.submatrix id I', fun j =>
    ((congrArg _ (submodule_abs_exists_lem_46 γ.1 (P.1ᵀ (I' j)))).trans (matrix_linear_eq_lem_13530 a y _)).trans_le (w j)⟩)
  have polynomial_rings_le_lem_1128 := ht' (.inr ⟨F * δ⁻¹.1.submatrix id I, fun j => by
    convert (core_arithmetic_le_lem_3670 _).trans ((matrix_linear_le_lem_98 core_arithmetic_le_lem_5742 (pow_le_pow_left₀ constantZero (by linarith) 3) (v j) (abs_nonneg _)).trans (core_arithmetic_le_lem_306 _ e2)) using 3 <;>
      simp only [matrixMatrixDef_80, mul_apply, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, funext_iff, map_apply, transpose_apply,
        submatrix_apply, id, implies_true]⟩)
  have polynomial_rings_le_lem_1056 : core_arithmetic_ne_zero_lem_632 D B₀ (arithmeticAction γ y) (γ.1 * P.1.submatrix id I') * D.detDef_26 (IsAbsPropPred2 D γ) y = core_arithmetic_ne_zero_lem_632 D B₀ y (P.1.submatrix id I') := by
    obtain ⟨u, g1, g2⟩ := complex_analytic_eq_lem_318 hB a hy.1
    rw [core_arithmetic_ne_zero_lem_632, core_arithmetic_ne_zero_lem_632, ← g2, ← det_mul, Matrix.mul_assoc, ← g1, abs_eq_lem_82,
      transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (matrix_linear_mem_lem_2370 D.L ℂ),
      Matrix.mul_assoc _ _ (coreArithmeticDef_2886 γ.1), show (coreArithmeticDef_2886 γ.1)ᵀ * matrix_linear_mem_lem_2370 D.L ℂ * coreArithmeticDef_2886 γ.1 = _ from det_ne_zero_lem_166 (polynomial_rings_eq_lem_90 a)]
  have detDef_26 := core_arithmetic_ne_zero_lem_566 hB a hy.1
  simp only [Sum.elim_inl, Sum.elim_inr, core_arithmetic_le_lem_2850] at a1 a2 a3 polynomial_rings_le_lem_1128
  rw [← polynomial_rings_le_lem_1056] at a1 hI'
  have t : (2 : ℝ) ≤ (B + 2) ^ L := core_arithmetic_le_lem_5742.trans (le_self_pow₀ (by linarith) (by omega))
  have d : ∀ k ≤ L, (k : ℝ) ≤ (B + 2) ^ L := fun k l => (abs_le_lem_2158 core_arithmetic_le_lem_5742 k).trans (computable_le_lem_16 core_arithmetic_le_lem_5742 l)
  have m₁ : ∀ {z}, CombinatoricsGraphNs186 ((((B + 2) ^ K : ℕ) + 2) ^ c₁) z → CombinatoricsGraphNs186 (((B + 2) ^ L) ^ 1) z := fun z => MatrixLinearNs1846.P.mono z
    ((up core_arithmetic_le_lem_5742 (by positivity) (by push_cast; rfl) c₁).trans ((computable_le_lem_16 core_arithmetic_le_lem_5742 f1).trans_eq (pow_one _).symm))
  have m₂ := fun i => deriv_coeff_nat_deg_le_lem_6 t (d b (by omega)) (MatrixLinearNs1846.P.mono (hs i) ((up core_arithmetic_le_lem_5742 (by positivity) ((add_le_add ((up core_arithmetic_le_lem_5742 (by positivity)
    (by push_cast; exact core_arithmetic_le_lem_5916 _) c₂).trans (computable_le_lem_16 core_arithmetic_le_lem_5742 (Nat.le_succ _))) (x1 _)).trans (core_arithmetic_eq_lem_192 core_arithmetic_le_lem_5742 _)) c₃).trans ((computable_le_lem_16 core_arithmetic_le_lem_5742 f2).trans_eq (pow_one _).symm)))
  refine ⟨Function.ne_iff.2 ⟨.inr i₀, mul_ne_zero (pow_ne_zero _ detDef_26) (mul_ne_zero ideal_zmod_eventually_lem (pow_ne_zero _ hi))⟩,
    s₀ ^ b * (t₁ * core_arithmetic_ne_zero_lem_632 D B₀ (arithmeticAction γ y) (γ.1 * P.1.submatrix id I') ^ p) * (t₂ * (q₀ ^ g * Λ.det * mvpolyPolyIdealDef_138 (τ y) (δ⁻¹.1.submatrix id I)) ^ b),
    by simp [s0, t0, h_eq_hyp_5686, left_ne_zero_of_mul hI', hI, h_eq_hyp_4494, q0.ne'], ?_⟩
  rw [pow_mul]
  rintro (i | i)
  · convert mvpoly_poly_ideal_exists_lem_42 t (schemes_curves_eq_lem_22 t (schemes_curves_eq_lem_22 t (schemes_curves_eq_lem_22 t (m₁ a3) (m₁ a2)) (m₂ (.inr i))) (deriv_coeff_nat_deg_le_lem_6 t (d b (by omega)) (deriv_coeff_nat_deg_le_lem_6 t (d g (by omega))
      (hint (k := 1) q₀ (by simpa using (Nat.cast_le.2 witt_subspace_eq_lem_336).trans ((x1 0).trans (computable_le_lem_16 core_arithmetic_le_lem_5742 (by omega)))))))) (k' := 5) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, absMeasurableDef, Int.cast_natCast]
    ring
  · convert mvpoly_poly_ideal_exists_lem_42 t (schemes_curves_eq_lem_22 t (schemes_curves_eq_lem_22 t (m₁ a1) (m₁ polynomial_rings_le_lem_1128)) (m₂ (.inl i))) (k' := 5) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, absMeasurableDef, Pi.smul_apply, smul_eq_mul]
    ring
end PureShimura.CoreArithmeticNs3740.R.H
