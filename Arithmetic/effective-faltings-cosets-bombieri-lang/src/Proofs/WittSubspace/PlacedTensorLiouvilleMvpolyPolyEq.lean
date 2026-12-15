module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableLe16
public import Proofs.WittSubspace.PlacedTensorLiouvillePadicSumLog
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176

namespace Place
variable {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏)

theorem mvpoly_poly_eq_lem_1076 (n : v.T.toConvexMeasureNs1682.X) : v.b 0 n = 0 := by
  simpa using v.convex_measure_eq_lem_1024 0 0 0 n

theorem core_arithmetic_le_lem_6818 (y y' : FilteredRingGrading 𝔏) : dist (v.nu_2 y) (v.nu_2 y') ≤ dist y y' :=
  (v.abs_eq_zero_lem_218 y y').1.trans (FilteredRingGrading.abs_le_lem_1176 v.convex_measure_eq_lem_1214 y y')

theorem witt_subspace_le_lem_456 (y y' z z' : FilteredRingGrading 𝔏) :
    v.b y (v.nu_2 z) - v.b y' (v.nu_2 z') ≤ dist y y' * norm_integral_eq_of_measurable_lem z + norm_integral_eq_of_measurable_lem y' * dist z z' := by
  have convex_measure_eq_lem_7024 : ∀ w, v.convex_measure_eq_lem_7024 (v.nu_2 w) = 0 := fun w => (v.abs_eq_zero_lem_218 w w).2.1
  have h₁ := (v.abs_eq_zero_lem_218 y y').2.2.2.2 (v.nu_2 z) Chain2.o (convex_measure_eq_lem_7024 z) v.convex_measure_eq_zero_lem_570
  have h₂ := (v.abs_eq_zero_lem_218 y' 0).2.2.2.2 (v.nu_2 z) (v.nu_2 z') (convex_measure_eq_lem_7024 z) (convex_measure_eq_lem_7024 z')
  rw [v.convex_measure_eq_zero_lem_268, v.convex_measure_eq_zero_lem_268, v.abs_eq_zero_lem_38] at h₁
  rw [v.mvpoly_poly_eq_lem_1076, v.mvpoly_poly_eq_lem_1076] at h₂
  have e₁ : dist y.matrix_linear_eq_lem_3254 y'.matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem z.matrix_linear_eq_lem_3254 ≤ dist y y' * norm_integral_eq_of_measurable_lem z :=
    mul_le_mul (FilteredRingGrading.abs_le_lem_1176 v.convex_measure_eq_lem_1214 y y') (FilteredRingGrading.matrix_linear_le_lem_668 v.convex_measure_eq_lem_1214 z) (convex_measure_eq_zero_lem_728 _) dist_nonneg
  have e₂ : dist y'.matrix_linear_eq_lem_3254 (0 : FilteredRingGrading 𝔏).matrix_linear_eq_lem_3254 * dist (v.nu_2 z) (v.nu_2 z') ≤ norm_integral_eq_of_measurable_lem y' * dist z z' :=
    mul_le_mul (FilteredRingGrading.abs_le_lem_1176 v.convex_measure_eq_lem_1214 y' 0) (v.core_arithmetic_le_lem_6818 z z') dist_nonneg (convex_measure_eq_zero_lem_728 _)
  linarith [le_of_abs_le h₁, le_of_abs_le h₂]
end Place

namespace MatrixLinearNs110
variable {A : MatrixLinearNs110}

theorem witt_subspace_eq_zero_of_padic_val_prime_lem {ℓ : Nat.Primes} {u : ℤ} (h : padicValInt ℓ u = 0) (y z : A.M.F) :
    A.padicValLogPrimeDef ℓ u y z = 0 := by
  rw [padicValLogPrimeDef, h, Nat.cast_zero, ((A.pl ℓ).abs_eq_zero_lem_218 z z).2.2.2.1, Place.convex_measure_eq_zero_lem_268, mul_zero]

theorem has_sum_abs_eq_zero_lem (u : ℤ) (y z : A.M.F) : HasSum (fun ℓ => A.padicValLogPrimeDef ℓ u y z) (A.wittSubspaceDef_534 u y z) := by
  rcases eq_or_ne u 0 with rfl | hu
  · have zero : ∀ ℓ, A.padicValLogPrimeDef ℓ 0 y z = 0 := fun ℓ => witt_subspace_eq_zero_of_padic_val_prime_lem (padicValInt.zero) y z
    simpa only [wittSubspaceDef_534, zero, finsum_zero] using hasSum_zero
  have fin : {ℓ : Nat.Primes | ((ℓ : ℕ) : ℤ) ∣ u}.Finite :=
    ((Set.finite_Iic u.natAbs).preimage Subtype.val_injective.injOn).subset fun ℓ hℓ =>
      Nat.le_of_dvd (Int.natAbs_pos.2 hu) (Int.natCast_dvd.1 hℓ)
  rw [sum_mem_of_prime_lem_6 hu y z fin.toFinset fun ℓ h => fin.mem_toFinset.2 h]
  exact hasSum_sum_of_ne_finset_zero fun ℓ hℓ =>
    witt_subspace_eq_zero_of_padic_val_prime_lem (padicValInt.eq_zero_of_not_dvd fun h => hℓ (fin.mem_toFinset.2 h)) y z

theorem log_abs_le_lem_32 (u : ℤ) (y y' z z' : A.M.F) :
    A.wittSubspaceDef_534 u y z - A.wittSubspaceDef_534 u y' z' ≤ Real.log |(u : ℝ)| * (dist y y' * norm_integral_eq_of_measurable_lem z + norm_integral_eq_of_measurable_lem y' * dist z z') := by
  refine hasSum_le (fun ℓ => ?_) ((has_sum_abs_eq_zero_lem u y z).sub (has_sum_abs_eq_zero_lem u y' z'))
    ((padic_val_has_sum_log_eq_lem u).mul_right _)
  have h := (A.pl ℓ).witt_subspace_le_lem_456 y y' ((padicValInt ℓ u : ℝ≥0) • z) ((padicValInt ℓ u : ℝ≥0) • z')
  rw [convex_measure_eq_lem_6884, CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_natCast] at h
  rw [padicValLogPrimeDef, padicValLogPrimeDef, ← mul_sub, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.trans_eq (by ring)) (Real.log_natCast_nonneg _)

theorem log_abs_eq_zero_lem_2 (u : ℤ) (z : A.M.F) : A.wittSubspaceDef_534 u 0 z = 0 := by
  simp only [wittSubspaceDef_534, padicValLogPrimeDef, Place.mvpoly_poly_eq_lem_1076, mul_zero, finsum_zero]

theorem log_abs_le_lem_92 (u : ℤ) (y z : A.M.F) : |A.wittSubspaceDef_534 u y z| ≤ Real.log |(u : ℝ)| * (norm_integral_eq_of_measurable_lem y * norm_integral_eq_of_measurable_lem z) := by
  have h₁ := log_abs_le_lem_32 u y 0 z z
  have h₂ := log_abs_le_lem_32 u 0 y z z
  rw [log_abs_eq_zero_lem_2, dist_self, mul_zero, add_zero] at h₁ h₂
  rw [dist_comm] at h₂
  exact abs_le.2 ⟨by rw [norm_integral_eq_of_measurable_lem]; linarith, by rw [norm_integral_eq_of_measurable_lem]; linarith⟩

theorem log_abs_le_lem_52 {v' u : ℤ} (core_arithmetic_eq_lem_15176 : v' ≠ 0) (hu : u ≠ 0) (r : ℕ) (y z w : A.M.F) :
    |A.wittSubspaceDef_534 (v' * u ^ r) y z - A.wittSubspaceDef_534 u y w| ≤
      Real.log |(v' : ℝ)| * (norm_integral_eq_of_measurable_lem y * norm_integral_eq_of_measurable_lem z) + Real.log |(u : ℝ)| * (norm_integral_eq_of_measurable_lem y * dist w ((r : ℝ≥0) • z)) := by
  have one : ∀ ℓ : Nat.Primes, |A.padicValLogPrimeDef ℓ (v' * u ^ r) y z - A.padicValLogPrimeDef ℓ u y w| ≤
      Real.log ℓ * padicValInt ℓ v' * (norm_integral_eq_of_measurable_lem y * norm_integral_eq_of_measurable_lem z) +
        Real.log ℓ * padicValInt ℓ u * (norm_integral_eq_of_measurable_lem y * dist w ((r : ℝ≥0) • z)) := fun ℓ => by
    have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
    have val : padicValInt ℓ (v' * u ^ r) = padicValInt ℓ v' + padicValInt ℓ u * r := by
      rw [padicValInt.mul core_arithmetic_eq_lem_15176 (pow_ne_zero r hu), padicValInt, padicValInt, padicValInt, Int.natAbs_pow,
        padicValNat.pow, mul_comm]
    rw [padicValLogPrimeDef, padicValLogPrimeDef, val]
    generalize padicValInt ℓ v' = α
    generalize padicValInt ℓ u = β
    have sum_ne_zero_of_abs_lem : dist (((α + β * r : ℕ) : ℝ≥0) • z) ((β : ℝ≥0) • w) ≤ α * norm_integral_eq_of_measurable_lem z + β * dist w ((r : ℝ≥0) • z) := by
      refine (dist_triangle _ ((β : ℝ≥0) • (r : ℝ≥0) • z) _).trans (le_of_eq ?_)
      rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, ← mul_smul, abs_eq_fld, dist_comm _ w, norm_integral_eq_of_measurable_lem]
      push_cast
      rw [add_sub_cancel_right, Nat.abs_cast]
    have h₁ := (A.pl ℓ).witt_subspace_le_lem_456 y y (((α + β * r : ℕ) : ℝ≥0) • z) ((β : ℝ≥0) • w)
    have h₂ := (A.pl ℓ).witt_subspace_le_lem_456 y y ((β : ℝ≥0) • w) (((α + β * r : ℕ) : ℝ≥0) • z)
    rw [dist_self, zero_mul, zero_add] at h₁ h₂
    rw [dist_comm] at h₂
    have h₃ := mul_le_mul_of_nonneg_left sum_ne_zero_of_abs_lem (convex_measure_eq_zero_lem_728 y)
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg _), mul_assoc, mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (Real.log_natCast_nonneg _)
  have diff := (has_sum_abs_eq_zero_lem (v' * u ^ r) y z).sub (has_sum_abs_eq_zero_lem u y w)
  have bound := ((padic_val_has_sum_log_eq_lem v').mul_right (norm_integral_eq_of_measurable_lem y * norm_integral_eq_of_measurable_lem z)).add
    ((padic_val_has_sum_log_eq_lem u).mul_right (norm_integral_eq_of_measurable_lem y * dist w ((r : ℝ≥0) • z)))
  exact abs_le.2 ⟨hasSum_le (fun ℓ => neg_le_of_abs_le (one ℓ)) bound.neg diff,
    hasSum_le (fun ℓ => le_of_abs_le (one ℓ)) diff bound⟩
end MatrixLinearNs110

end PlacedTensorLiouville
