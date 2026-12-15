import Proofs.MatrixLinear.CombinatoricsGraphNs12DerivExistsPred14
import Proofs.ArtinGalois.CoreArithmeticNs3740LogCardExists

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.CombinatoricsGraphNs12
open Matrix Finset MatrixLinearNs2200 MatrixLinearNs1520
open L (matrix_eq_lem_1910 matrix_linear_eq_lem_4996 matrix_linear_eq_zero_lem_1314 sum_eq_zero_lem_176 matrixDef_478)
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] {T : Submodule K (IsPolynomialRingsEqPred490 n K)} (R : MatrixLinearNs932 L T) {e : CoreArithmeticNs1920 n K} {s y : IsPolynomialRingsEqPred490 n K} {i : ℤ}
  {k β : Fin R.m}
variable {R}
variable [CharZero K] (h : PolynomialRingsNs2228 R e)
include h
omit h
theorem matrix_linear_eq_lem_7072 [PureShimuraBounds.T.Sc] (core_arithmetic_eq_lem_20068 : IsContExistsPred12) : PureShimura.CoreArithmeticNs2568.T.MatrixLinearNs1186 := fun n => ⟨n * (2 * (n * n ^ 2).factorial * n), fun c hc L K _ _ T R e μ a d matrix_linear_le_lem_2338 sl t z o ta a0 matrix_linear_eq_lem_13958 norm_abs_le_lem_50 => by
  have := (core_arithmetic_eq_lem_20068 n n L L K T R e e e d d ⟨matrix_linear_le_lem_2338, matrix_linear_le_lem_2338, matrix_linear_le_lem_2338.1, rfl, fun a => (matrix_linear_le_lem_2338.2.2.1 _ (by rw [mulVec_mulVec, matrix_linear_le_lem_2338.1])).symm⟩ sl).2.2
  have h : PolynomialRingsNs2228 R e := ⟨matrix_linear_le_lem_2338, sl, ⟨this.1, fun k => (this.2 k).1⟩, fun k => (this.2 k).2.2⟩
  have id : e * e = e ∧ eᵀ * matrix_linear_mem_lem_2370 L K = matrix_linear_mem_lem_2370 L K * e ∧ ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a ∧ (ad L K a * e = 0 → a = 0) :=
    ⟨matrix_linear_le_lem_2338.1, matrix_linear_le_lem_2338.2.1, fun a w => ⟨matrix_linear_le_lem_2338.2.2.1 a w, matrix_linear_eq_lem_3254 matrix_linear_le_lem_2338 w⟩⟩
  choose v _ q using (sum_prop_of_coeff_lem R ta).1 norm_abs_le_lem_50
  obtain ⟨x, core_arithmetic_eq_lem_9912, u, ex, artin_galois_le_lem_2710, ⟨k, w, h_exists_hyp_138⟩, matrixLinearDef_510⟩ := h.top t z o ta q
  have matrix_linear_eq_lem_8260 : ∀ s ∈ T, ∀ (u : Fin R.m → ℤ), (∀ k, R.α k s = u k) → ∀ k, u (R.matrix_linear_eq_lem_8260 k) = -u k := fun s t u q k =>
    Int.cast_injective (α := K) (by rw [Int.cast_neg, ← q, ← q, ((R.norm_le_of_matrix_abs_lem_2 s t).2 k).2])
  by_cases A : ∃ β, e *ᵥ R.z β = R.z β ∧ v β = 0 ∧ u β = 1
  · obtain ⟨β, b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986⟩ := A
    have m := IsMvpolyPolyLtPred R ta (matrix_linear_eq_lem_4104 ▸ q β)
    refine ⟨a, x, _, _, False, ⟨⟨id, ⟨matrix_linear_eq_lem_13958, b, b, h.coeff_eq_lem_2 (sub_mem core_arithmetic_eq_lem_9912 (h.complexAnalyticDef_58.1 x core_arithmetic_eq_lem_9912)) fun k p => by rw [map_sub, h.polynomial_rings_exists_lem_12 p core_arithmetic_eq_lem_9912, sub_self], a0,
      (R.matrix_linear_iff_of_submodule_lem_24 β).1⟩, ⟨norm_abs_le_lem_50, (sum_prop_of_coeff_lem R core_arithmetic_eq_lem_9912).2 fun k => ⟨_, (artin_galois_le_lem_2710 k).1.trans (by norm_num), (artin_galois_le_lem_2710 k).2⟩, polynomial_rings_lt_lem_158 R ta core_arithmetic_eq_lem_9912, m, m⟩,
      fun y i j p p1 p2 sumDef_200 i0 => ?_, fun _ => IsMvpolyPolyLtPred R core_arithmetic_eq_lem_9912 (mvpoly_poly_eq_lem_1986 ▸ (artin_galois_le_lem_2710 β).2), False.elim⟩, ⟨ta, core_arithmetic_eq_lem_9912, ⟨β, rfl⟩, ⟨β, rfl⟩, .inl ex⟩,
      ta, matrix_linear_eq_lem_13958, a0, norm_abs_le_lem_50⟩, fun i y m _ => ⟨fun z => z ▸ m, fun l => submodule_le_lem_150 l m⟩⟩
    obtain ⟨k, w, f⟩ := h.ex ta p p1 sumDef_200 i0
    rw [f a ta i _ p1 (q k), f x core_arithmetic_eq_lem_9912 j _ p2 (artin_galois_le_lem_2710 k).2]
    exact ⟨(artin_galois_le_lem_2710 k).1, fun _ => matrixLinearDef_510 k w⟩
  have B : ∀ β, e *ᵥ R.z β = R.z β → v β = 0 → u β = 0 := fun β b matrix_linear_eq_lem_4104 => by
    have : u β ≠ 1 := fun z => A ⟨β, b, matrix_linear_eq_lem_4104, z⟩
    have : -u β ≠ 1 := fun z => A ⟨_, (h.matrix_linear_eq_lem_8260 β b).1, by rw [matrix_linear_eq_lem_8260 a ta v q, matrix_linear_eq_lem_4104, neg_zero], (matrix_linear_eq_lem_8260 x core_arithmetic_eq_lem_9912 u (fun k => (artin_galois_le_lem_2710 k).2) β).trans z⟩
    have := abs_le.1 (artin_galois_le_lem_2710 β).1
    omega
  obtain ⟨β, b, matrix_linear_eq_lem_4104⟩ := h.card_iff_lem_18 w core_arithmetic_eq_lem_9912 artin_galois_le_lem_2710
  obtain ⟨g, tg, eg, convexMeasureDef_636, h_step_hyp_29786⟩ := h.mul core_arithmetic_eq_lem_9912 artin_galois_le_lem_2710
  have N : (0 : ℤ) < (n * n ^ 2).factorial := Int.natCast_pos.2 (Nat.factorial_pos _)
  have matrixLinearDef_936 : g ≠ 0 := fun z => mul_ne_zero N.ne' h_exists_hyp_138 (Int.cast_eq_zero.1 ((h_step_hyp_29786 k w).symm.trans (by rw [z, map_zero])))
  have b' := h.matrix_linear_eq_lem_8260 β b
  have mvpoly_poly_eq_lem_1986 : u (R.matrix_linear_eq_lem_8260 β) = 0 := by rw [matrix_linear_eq_lem_8260 x core_arithmetic_eq_lem_9912 u fun k => (artin_galois_le_lem_2710 k).2, matrix_linear_eq_lem_4104, neg_zero]
  have mvpoly_poly_eq_lem_1066 : e *ᵥ R.c β = R.c β := matrix_linear_le_of_matrix_lem_2 matrix_linear_le_lem_2338 b b'.1
  have z0 : ∀ k, e *ᵥ R.z k = R.z k → u k = 0 → R.z k ∈ wt L g 0 := fun k w z => IsMvpolyPolyLtPred R tg (by rw [h_step_hyp_29786 k w, z, mul_zero])
  replace convexMeasureDef_636 := MatrixLinearNs1282.matrix_linear_eq_lem_10942 convexMeasureDef_636 hc
  refine ⟨g, R.c β, _, _, True, ⟨⟨id, ⟨eg, b, b'.1, by rw [mvpoly_poly_eq_lem_1066, sub_self, sum_eq_zero_lem_176, zero_mul], matrixLinearDef_936, (R.matrix_linear_iff_of_submodule_lem_24 β).1⟩,
    ⟨convexMeasureDef_636, b'.2.1, polynomial_rings_lt_lem_158 R tg (convexMeasureDef_830 R β), z0 β b matrix_linear_eq_lem_4104, z0 _ b'.1 mvpoly_poly_eq_lem_1986⟩, fun y i j p p1 p2 sumDef_200 i0 => ⟨?_, fun o => (o trivial).elim⟩,
    fun o => (o trivial).elim, fun _ => ⟨mvpoly_poly_eq_lem_1066, IsMvpolyPolyLtPred R (convexMeasureDef_830 R β) ((R.co β).2.1 ▸ coreArithmeticDef_2748 R β β), IsMvpolyPolyLtPred R (convexMeasureDef_830 R β) (by
      rw [coreArithmeticDef_2748, (CombinatoricsGraphNs1064 β β).2, (R.co β).2.1]), rfl, (n * n ^ 2).factorial, fun y i p p1 sumDef_200 => or_iff_not_imp_left.2 fun i0 => ?_⟩⟩,
    ⟨tg, convexMeasureDef_830 R β, ⟨β, rfl⟩, ⟨_, rfl⟩, .inr mvpoly_poly_eq_lem_1066⟩, tg, eg, matrixLinearDef_936, convexMeasureDef_636⟩, fun i y m p => ?_⟩
  · obtain ⟨k, w, f⟩ := h.ex tg p p1 sumDef_200 i0
    rw [f g tg i _ p1 (h_step_hyp_29786 k w)] at i0
    rw [f _ (convexMeasureDef_830 R β) j _ p2 (coreArithmeticDef_2748 R β k)]
    exact b'.2.2 k (fun r => i0 (by rw [r, matrix_linear_eq_lem_4104, mul_zero])) fun r => i0 (by rw [r, mvpoly_poly_eq_lem_1986, mul_zero])
  · obtain ⟨k, w, f⟩ := h.ex tg p p1 sumDef_200 i0
    rw [f g tg i _ p1 (h_step_hyp_29786 k w)] at i0 ⊢
    rw [abs_mul, abs_of_pos N, (artin_galois_le_lem_2710 k).1.antisymm (Int.one_le_abs (right_ne_zero_of_mul i0)), mul_one]
  · have f : ∀ k, R.π k *ᵥ y ≠ 0 → v k = i := fun k o => by_contra fun z =>
      o (matrix_linear_eq_zero_lem_728 R k ta m fun r => z (Int.cast_injective ((q k).symm.trans r)))
    exact ⟨fun z => convex_measure_mem_lem_12 R _ (polynomial_rings_lt_lem_158 R tg (R.dec y).1) fun k o => z0 k (h.IsMvpolyPolyCoeffNeZeroPred p o) (B k (h.IsMvpolyPolyCoeffNeZeroPred p o) ((f k o).trans z)),
      fun l => convex_measure_mem_lem_12 R _ (submodule_le_lem_150 le_rfl (polynomial_rings_lt_lem_158 R tg (R.dec y).1)) fun k o => submodule_le_lem_150 (mul_nonpos_of_nonneg_of_nonpos N.le
        (((f k o).trans_le l).eq_or_lt.elim (fun z => (B k (h.IsMvpolyPolyCoeffNeZeroPred p o) z).le)
          (nonpos_of_mul_nonneg_right (matrixLinearDef_510 k (h.IsMvpolyPolyCoeffNeZeroPred p o))))) (IsMvpolyPolyLtPred R tg (h_step_hyp_29786 k (h.IsMvpolyPolyCoeffNeZeroPred p o)))⟩⟩
end PureShimura.CoreArithmeticNs2568.CombinatoricsGraphNs12
