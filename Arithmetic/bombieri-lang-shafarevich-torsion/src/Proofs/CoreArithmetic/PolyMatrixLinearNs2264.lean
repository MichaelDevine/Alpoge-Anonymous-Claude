import Proofs.SchemesCurves.CanonicalHeightsSchemesCurvesStruct258
set_option autoImplicit false

namespace CanonicalHeights.Poly
open Module

structure MatrixLinearNs2264 : Prop where
  matrix_linear_eq_zero_of_mvpoly_poly_lem_66 : IsAbelianHeightsEqPred454
  galois_mem_lem_4 : TorsionPoints.PolynomialRingsNs24
  den : IsFinrankAbsNeZeroPred
  abs_sum_le_of_matrix_det_lem : IsFinrankNcardAbsLePred2
  schemes_curves_prop_lem_1272 : IsPrimeSpectrumIdealNormIdealExistsPred42
  abelian_heights_prop_lem_360 : IsAbelianHeightsNeZeroPred32
  core_arithmetic_eq_lem_16124 : IsPrimeSpectrumIdealNormIdealLePred8
  core_arithmetic_exists_lem_1146 : IsAbelianHeightsNeZeroPred38
  num : IsSchemesCurvesLePred18
  can : IsAbelianHeightsEqPred958
  card_le_of_mvpoly_poly_lem_20 : TensorLiouvilleNs22
  reg : LinIndepAbsStruct

variable (o : MatrixLinearNs2264)
include o

theorem core_arithmetic_eq_lem_21760 : IsAbsNeZeroPred34 := fun K _ A m c g t G => by
  obtain ⟨s⟩ := o.matrix_linear_eq_zero_of_mvpoly_poly_lem_66 K A m c
  obtain ⟨a1, J⟩ := o.den K A m c s g t G
  have d0 : 0 < 2 * finrank ℚ K := Nat.mul_pos two_pos finrank_pos
  have n1 := (o.num A.dim).2 _ (finrank_pos (R := ℚ) (M := K))
  have polynomial_rings_not_lem_24 := Nat.pow_le_pow_right d0 (ack_mono_left A.dim (by norm_num : 11 ≤ 13))
  have convexMeasureDef_106 : core_arithmetic_le_lem A.dim (finrank ℚ K) 0 ≤ (2 * finrank ℚ K) ^ ack 11 A.dim := by
    rw [core_arithmetic_le_lem, zero_add]; exact Nat.pow_le_pow_right d0 (ack_mono_left A.dim (by norm_num : 8 ≤ 11))
  rw [show (2 * finrank ℚ K : ℝ) ^ ack 11 A.dim = ((2 * finrank ℚ K) ^ ack 11 A.dim : ℕ) by push_cast; rfl] at a1 J
  generalize (2 * finrank ℚ K) ^ ack 11 A.dim = a' at *
  generalize (2 * finrank ℚ K) ^ ack 32 A.dim = B at *
  have n := (Nat.cast_le (α := ℝ)).2 ((Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left polynomial_rings_not_lem_24 3))
    (Nat.mul_le_mul_left _ polynomial_rings_not_lem_24)).trans n1)
  have a0 : (1 : ℝ) ≤ a' := by
    rcases a' with _ | a'
    · norm_num at a1
    · exact_mod_cast Nat.succ_pos a'
  have matrix_linear_eq_lem_4104 : (0 : ℝ) ≤ (ack 31 A.dim : ℕ) := Nat.cast_nonneg _
  have t0 : 0 ≤ t := by
    by_contra h
    nlinarith [not_le.1 h]
  obtain ⟨S, g1, g2⟩ := o.schemes_curves_prop_lem_1272 K A m c s g t _ t0 G J
  replace g2 := g2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 convexMeasureDef_106) (by positivity))
  have F := o.abelian_heights_prop_lem_360 K A m c s g _ J
  push_cast at n
  generalize (a' : ℝ) = a at *
  generalize ((ack 31 A.dim : ℕ) : ℝ) = b at *
  have k := mul_le_mul_of_nonneg_right n t0
  have u1 : t ≤ a * t := by nlinarith
  have core_arithmetic_eq_lem_20322 : a * t ≤ a * (a * t) := by nlinarith
  have wittMvpolyPolyDef_84 : a * (a * t) ≤ a * (a * (a * t)) := by nlinarith
  have u4 : b ≤ b * (a * t) := by nlinarith
  have h_lt_hyp_1872 : a ≤ a * (a * t) := by nlinarith
  exact (o.core_arithmetic_eq_lem_16124 K A _ _).2 S (by nlinarith) g1 (by nlinarith) (by nlinarith) F

theorem abs_lt_lem_188 : LangSilverman := fun K _ A m c g P G => core_arithmetic_eq_lem_21760 o K A m c g _ <|
  o.core_arithmetic_exists_lem_1146 K A _ _ 1 one_ne_zero (fun P' h => by
    rw [one_smul, Set.mem_singleton_iff.1 h]; exact AddSubgroup.subset_closure (le_refl (c.abelianHeightsDef_12 P))) G

theorem matrix_linear_eq_lem_4018 (K : Ground) [NumberField K] (A) (m) (c : AbelianHeightsNs2 (K := K) A m) : CoreArithmeticNs2110 c.height_2 :=
  (o.matrix_linear_eq_zero_of_mvpoly_poly_lem_66 K A m c).elim fun s => (o.can K A m c s).1

theorem core_arithmetic_eq_lem_13612 : HeightGap := fun K _ A m c => by
  have q := (matrix_linear_eq_lem_4018 o K A m c).2
  obtain ⟨u, v⟩ := o.card_le_of_mvpoly_poly_lem_20 _ c.abelianHeightsDef_12 _ q (o.abs_sum_le_of_matrix_det_lem o.galois_mem_lem_4 K A m c)
  have n := (o.num A.dim).2 _ (finrank_pos (R := ℚ) (M := K))
  generalize (2 * finrank ℚ K) ^ ack 13 A.dim = a at *
  generalize (2 * finrank ℚ K) ^ ack 32 A.dim = B at *
  have a0 := Nat.le_self_pow three_ne_zero a
  refine ⟨fun P h => (u P h).trans (mul_le_mul_of_nonneg_right ?_ (q.1 P)), fun r T Γ h => (v r T Γ h).trans ?_⟩
  · exact_mod_cast (by omega : a ^ 3 ≤ _)
  · refine Nat.cast_le.2 (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.sqrt_le_sqrt ?_)) _))
    exact Nat.mul_le_mul_right _ (by omega)

theorem core_arithmetic_eq_lem_16044 : IsLinIndepNeZeroPred := fun K _ A m c r P l => by
  obtain ⟨u, t, N, n, b, h⟩ := o.reg _ c.abelianHeightsDef_12 _ r P (matrix_linear_eq_lem_4018 o K A m c).2 (Nat.pow_pos (Nat.mul_pos two_pos finrank_pos)) (core_arithmetic_eq_lem_13612 o K A m c).1 l
  exact ⟨u, fun g G => (o.core_arithmetic_eq_lem_16124 K A _ _).1 b (core_arithmetic_eq_lem_21760 o K A m c g t
    (o.core_arithmetic_exists_lem_1146 K A _ _ N n (by rintro _ ⟨i, rfl⟩; exact h i) G))⟩

end CanonicalHeights.Poly
