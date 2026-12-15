import Proofs.MatrixLinear.BMatrixLinearExpansion
import Proofs.CoreArithmetic.RCoreArithmeticEqPart4

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.R
open Matrix Complex PureShimura.L
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 artinGaloisDef_1040 absDef_314 artinGaloisDef_132 matrixDef_792 matrixDef_106 toR combinatoricsGraphDef_32 matrixMatrixDef_80 PolynomialRingsNs660 IsPolynomialRingsExistsPred102 matrix_linear_eq_lem_7998 abelian_heights_eq_lem_1568)
open MatrixLinearNs2372.CoreArithmeticNs4000 (matrixMatrixDef_14)
open W (CombinatoricsGraphNs186 CoreArithmeticNs86 SchemesCurvesNs450 artin_galois_iff_lem_86 coreArithmeticDef_224 MatrixLinearReductionNs IsPolynomialRingsNeZeroPred IsMatrixMatrixExistsPred24)
open CombinatoricsGraphNs1064 (matrixMatrixDef_4 tensorKronecker IsAbsPropPred2)
open MatrixLinearNs2372.MatrixLinearNs1854.T (matrix_eq_lem_2440)
variable {D : PolynomialRingsNs280} {g B : ℕ} {q : ℚ} {l : CoreArithmeticNs1920 D.n ℚ} {r : Fin D.n → AbelianHeightsNs14 g ℚ} {τ : IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g} {y : IsPolynomialRingsEqPred490 D.n ℝ}

theorem det_norm_exists_lem_6 (k : ArtinGaloisStruct496) (h : ConvexMeasureNs1758 D l r τ B q) (hy : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) {p b : ℕ} (e : (2 * q : ℝ) * b = p) :
    ∃ 𝒥, D.ComplexAnalyticNs154 𝒥 ∧ ∀ x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), ‖𝒥 x‖ ^ 2 * matrixMatrixDef_4 D x ^ p = ((τ x).map im).det ^ b := by
  obtain ⟨f, f1, f2⟩ := det_exists_lem_30 h k (IsPolynomialRingsExistsPred102 (τ y))
  have linear_recurrence_eq_lem_476 := fun x hx => ((k D y hy.1).2.2.1 x hx).2.1
  refine ⟨fun x => (√(matrixMatrixDef_4 D y ^ p / (4 ^ g * ((τ y).map im).det) ^ b) : ℝ) * f x ^ b / D.detDef_26 (tensorKronecker D y) x ^ p,
    CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_2016 ((AbelianHeightsNs16.artin_galois_prop_lem_1672 D).mul_mem ⟨_, differentiableOn_const _, fun _ _ => rfl⟩ ((AbelianHeightsNs16.artin_galois_prop_lem_1672 D).pow_mem f1 b)) (core_arithmetic_lt_lem_364 _) linear_recurrence_eq_lem_476 p, fun x hx => ?_⟩
  obtain ⟨ρ, IsCoreArithmeticExistsPred468, -, n1, polynomial_rings_not_lem_24⟩ := det_norm_le_lem h hx hy
  have sumDef_200 := (sumDef_8 h hy).2.det_pos
  have matrixLinearDef_936 := mvpolyPolySumDef hy.1
  have linear_recurrence_eq_lem_486 := norm_pos_iff.2 (linear_recurrence_eq_lem_476 x hx.1)
  replace polynomial_rings_not_lem_24 := congrArg (· ^ b) polynomial_rings_not_lem_24
  replace n1 := congrArg (· ^ p) n1
  simp only [mul_pow, ← Real.rpow_mul_natCast IsCoreArithmeticExistsPred468.le, e, Real.rpow_natCast] at n1 polynomial_rings_not_lem_24
  rw [norm_div, norm_mul, norm_pow, norm_pow, ← f2 x hx, norm_real, div_pow, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity), mul_pow]
  field_simp
  linear_combination (‖D.detDef_26 (tensorKronecker D y) x‖ ^ 2) ^ p * polynomial_rings_not_lem_24 - (‖(τ x - IsPolynomialRingsExistsPred102 (τ y)).det‖ ^ 2) ^ b * n1
theorem matrix_linear_prop_of_submodule_matrix_lem_20 (sp : IsSubmoduleLogAbsExistsPred) {ι : Type} [Fintype ι] [DecidableEq ι] {Q A : Matrix ι ι ℝ} {U : Set (Matrix ι ι ℤ)} (hQ : Q.PosDef)
    (hA : A ^ 3 = -A) (hs : A ∈ Submodule.span ℝ (matrixMatrixDef_80 '' U))
    (hU : ∀ u ∈ U, (∀ u' ∈ U, u * u' = u' * u) ∧ (matrixMatrixDef_80 u)ᵀ * Q = -(Q * matrixMatrixDef_80 u)) : ComplexAnalyticNs196 sum_iff_lem.toSubring (I • matrixMatrixDef_14 A) := by
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (matrixMatrixDef_80 '' U)
  choose V v1 v2 using f1
  obtain ⟨T, hT⟩ := (Set.finite_range fun p : _ × ι × ι => |(V p.1 p.2.1 p.2.2 : ℝ)|).bddAbove
  refine ((matrix_linear_eq_lem_3320 sp _).choose_spec ι Q A (Set.range V) 1 1 (max T 2) le_rfl (le_max_right _ _) (mul_one _) hQ hA (by
    rwa [← Set.range_comp, show matrixMatrixDef_80 ∘ V = f from funext v2, f2]) ?_).1
  rintro _ ⟨k, rfl⟩
  exact ⟨fun i j => by rw [one_mul, mul_one]; exact le_max_of_le_left (hT ⟨(k, i, j), rfl⟩),
    Set.forall_mem_range.2 fun k' => (hU _ (v1 k)).1 _ (v1 k'), (hU _ (v1 k)).2⟩
theorem matrix_linear_eq_lem_9676 (k : ArtinGaloisStruct496) (sp : IsSubmoduleLogAbsExistsPred) : PureShimuraBounds.B.IsMatrixLinearExistsPred318 := fun D g r τ B q y u h ⟨hy, u1, core_arithmetic_eq_lem_20322⟩ => by
  have fx : ∀ v : IsPolynomialRingsEqPred490 D.n ℝ, artin_galois_iff_lem_86 1 *ᵥ v = v := fun v => by rw [show artin_galois_iff_lem_86 1 = 1 from matrix_eq_lem_870, one_mulVec]
  replace hy : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 1) := ⟨hy, fx y⟩
  obtain ⟨𝒥, a, e⟩ := det_norm_exists_lem_6 k h hy (p := 2 * q) (b := 1) (by simp)
  replace e := fun x hx => (e x hx).trans (one_mul _).symm
  refine ⟨𝒥, ⟨a, artin_galois_prop_lem_1672 h k⟩, ⟨1, one_pos, e⟩, fun γ m δ c1 c2 matrix_linear_eq_lem_12938 x hx => ?_⟩
  obtain ⟨B₀, hB⟩ := CombinatoricsGraphNs1064.P.matrixDef_10 (D := D)
  obtain ⟨C', P⟩ := matrix_linear_exists_of_det_norm_lem h hB k a one_pos e
  obtain ⟨A, hA⟩ := T.clear (α := of u) fun i j => Finset.dvd_prod_of_mem (fun p : Fin D.n × Fin D.n => (u p.1 p.2).den)
    (Finset.mem_univ (i, j))
  have MatrixLinearNs996 : ((∏ p : Fin D.n × Fin D.n, (u p.1 p.2).den : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_pos fun _ _ => Rat.den_pos _).ne'
  generalize ∏ p : Fin D.n × Fin D.n, (u p.1 p.2).den = N at hA MatrixLinearNs996
  have z : ∀ k, card_iff_lem_18 (A k) = (N : ℝ) • matrix_linear_prop_of_prime_lem_26 (u k) := fun k => funext fun i => by
    simpa [card_iff_lem_18, matrix_linear_prop_of_prime_lem_26, submoduleDef_248] using congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun hA k) i)
  have matrix_linear_mem_lem_1776 : ∀ k l, ad D.L ℝ (card_iff_lem_18 (A k)) *ᵥ card_iff_lem_18 (A l) = 0 := fun k l => by
    rw [z, z, matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, matrix_linear_eq_lem_6016, u1]; ext; simp [matrix_linear_prop_of_prime_lem_26]
  have matrix_linear_ne_zero_lem_38 : y ∈ Submodule.span ℝ (card_iff_lem_18 '' Set.range A) := Submodule.span_le.2 (by
    rintro _ ⟨k, rfl⟩
    exact (Submodule.smul_mem_iff _ MatrixLinearNs996).1 (Submodule.subset_span ⟨_, ⟨k, rfl⟩, z k⟩)) core_arithmetic_eq_lem_20322
  have matrix_linear_mem_lem_616 : ∀ k, ad D.L ℝ y *ᵥ card_iff_lem_18 (A k) = 0 := fun k => by
    rw [matrix_eq_lem_1910, neg_eq_zero]
    exact LinearMap.mem_ker (f := (ad D.L ℝ (card_iff_lem_18 (A k))).mulVecLin).1 (Submodule.span_le.2 (by
      rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
      exact matrix_linear_mem_lem_1776 k l) matrix_linear_ne_zero_lem_38)
  obtain ⟨m', V, R, sum_prop_of_coeff_lem, -⟩ := sum_prop_of_coeff_lem h
  obtain ⟨T, hT⟩ := (Set.finite_range fun k => euclid_norm_eq_lem_8 D y (card_iff_lem_18 (A k))).bddAbove
  obtain ⟨U', abelianHeightsDef_260, complexAnalyticDef_38⟩ := submodule_le_lem_72 h sum_prop_of_coeff_lem hy (T := max (max T 2) (max m' (B + ((q : ℚ) : ℝ)))) (k := 1) (U := Set.range A) ⟨matrix_linear_ne_zero_lem_38, by
    rintro _ ⟨k, rfl⟩
    exact ⟨fx _, matrix_linear_mem_lem_616 k, (hT ⟨k, rfl⟩).trans (by simp), Set.forall_mem_range.2 (matrix_linear_mem_lem_1776 k)⟩⟩ (by simp) (by simp) (by simp)
  obtain ⟨mvpolyPolyDef_950, -, core_arithmetic_eq_lem_9840, -⟩ := (matrix_linear_eq_lem_7998 g).1 _ (sumDef_8 h hy)
  refine sum_eq_lem_4 h hB P hy ?_ (matrix_linear_prop_of_submodule_matrix_lem_20 sp core_arithmetic_eq_lem_9840 (by rw [pow_three, mvpolyPolyDef_950, mul_neg_one]) abelianHeightsDef_260 fun A a => ⟨(complexAnalyticDef_38 A a).2.2.2, ?_⟩) ⟨(γ, δ), m, c1, c2, matrix_linear_eq_lem_12938⟩ hx
  · rw [IsPolyCoeffNatDegNeZeroPred, matrix_eq_lem_400]
    refine matrix_linear_prop_of_submodule_matrix_lem_20 sp (U := ad D.L ℤ '' Set.range A) (matrix_linear_eq_lem_5762 (matrix_linear_mem_lem_2604 hy.1)) (matrix_linear_mem_lem_2604 hy.1).1
      (Submodule.mem_comap (f := matrixDef_478 D.L ℝ).1 (Submodule.span_le.2 ?_ matrix_linear_ne_zero_lem_38)) ?_
    · rintro _ ⟨a, m, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨a, m, rfl⟩, (matrix_sum_eq_lem_24 a).symm⟩
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
      exact matrix_eq_lem_2382 (by rw [matrix_eq_lem_2440, matrix_eq_lem_2440, ← matrix_sum_eq_lem_24, ← matrix_sum_eq_lem_24, ← sub_eq_zero, ← matrix_linear_eq_lem_4996, matrix_linear_mem_lem_1776, sum_eq_zero_lem_176])
    · have := matrix_linear_eq_lem_4996 (L := D.L) y (card_iff_lem_18 (A k))
      rw [matrix_linear_mem_lem_616, sum_eq_zero_lem_176] at this
      rw [← matrix_sum_eq_lem_24, PureShimura.L.matrixMatrixDef_250, matrixDef_210]
      linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2 : ℝ) • (matrix_linear_mem_lem_2370 D.L ℝ * (this * ad D.L ℝ y + ad D.L ℝ y * this)) -
        matrix_linear_eq_lem_290 (L := D.L) (card_iff_lem_18 (A k)) * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)
  · have : _ = _ := (complexAnalyticDef_38 A a).1
    rw [MatrixLinearNs2372.matrixMatrixDef_250]
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -this * artinGaloisDef_132 (τ y) - J (Fin g) ℝ * (complexAnalyticDef_38 A a).2.1

end PureShimura.CoreArithmeticNs3740.R
