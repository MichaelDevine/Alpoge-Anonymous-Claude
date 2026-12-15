module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogLePrime
public import Proofs.WittSubspace.PlacedTensorLiouvillePadicSumLogPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176

namespace Place
variable {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏)

theorem mvpoly_poly_eq_lem_1076 (n : v.T.toConvexMeasureNs1682.X) : v.b 0 n = 0 := by
  have h := v.convex_measure_eq_lem_1024 0 0 0 n
  rwa [FilteredRingGrading.convex_measure_eq_lem_2798, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, NNReal.coe_zero, zero_mul] at h

theorem core_arithmetic_le_lem_6818 (y y' : FilteredRingGrading 𝔏) : dist (v.nu_2 y) (v.nu_2 y') ≤ dist y y' :=
  (v.abs_eq_zero_lem_218 y y').1.trans (FilteredRingGrading.abs_le_lem_1176 v.convex_measure_eq_lem_1214 y y')

private theorem abs_le_lem_1768 (y z z' : FilteredRingGrading 𝔏) :
    |v.b y (v.nu_2 z) - v.b y (v.nu_2 z')| ≤ norm_integral_eq_of_measurable_lem y * dist z z' := by
  have h := (v.abs_eq_zero_lem_218 y 0).2.2.2.2 (v.nu_2 z) (v.nu_2 z') (v.abs_eq_zero_lem_218 z z).2.1
    (v.abs_eq_zero_lem_218 z' z').2.1
  rw [v.mvpoly_poly_eq_lem_1076, v.mvpoly_poly_eq_lem_1076, sub_zero, sub_zero] at h
  exact h.trans (mul_le_mul (FilteredRingGrading.abs_le_lem_1176 v.convex_measure_eq_lem_1214 y 0) (v.core_arithmetic_le_lem_6818 z z') dist_nonneg
    dist_nonneg)

theorem witt_subspace_le_lem_456 (y y' z z' : FilteredRingGrading 𝔏) :
    v.b y (v.nu_2 z) - v.b y' (v.nu_2 z') ≤ dist y y' * norm_integral_eq_of_measurable_lem z + norm_integral_eq_of_measurable_lem y' * dist z z' := by
  have h₁ := (v.abs_eq_zero_lem_218 y y').2.2.2.2 (v.nu_2 z) Chain2.o (v.abs_eq_zero_lem_218 z z).2.1 v.convex_measure_eq_zero_lem_570
  rw [v.convex_measure_eq_zero_lem_268, v.convex_measure_eq_zero_lem_268, sub_zero, sub_zero, v.abs_eq_zero_lem_38] at h₁
  have h₂ := (le_abs_self _).trans (v.abs_le_lem_1768 y' z z')
  have h₃ : dist y.matrix_linear_eq_lem_3254 y'.matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem z.matrix_linear_eq_lem_3254 ≤ dist y y' * norm_integral_eq_of_measurable_lem z :=
    mul_le_mul (FilteredRingGrading.abs_le_lem_1176 v.convex_measure_eq_lem_1214 y y') (FilteredRingGrading.matrix_linear_le_lem_668 v.convex_measure_eq_lem_1214 z) (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _)
      dist_nonneg
  linarith [(le_abs_self _).trans h₁]

end Place

namespace MatrixLinearNs110
variable {A : MatrixLinearNs110}

theorem witt_subspace_eq_zero_of_padic_val_prime_lem {ℓ : Nat.Primes} {u : ℤ} (h : padicValInt ℓ u = 0) (y z : A.M.F) :
    A.padicValLogPrimeDef ℓ u y z = 0 := by
  rw [padicValLogPrimeDef, h, Nat.cast_zero, ((A.pl ℓ).abs_eq_zero_lem_218 z z).2.2.2.1, (A.pl ℓ).convex_measure_eq_zero_lem_268, mul_zero]

private theorem supp_eq_lem_12 (u : ℤ) (y z : A.M.F) :
    (Function.support fun ℓ => A.padicValLogPrimeDef ℓ u y z).Finite := by
  refine (u.natAbs.primeFactors.finite_toSet.preimage Subtype.val_injective.injOn).subset
    fun ℓ hℓ => ?_
  have core_arithmetic_eq_lem_15176 : padicValNat ℓ u.natAbs ≠ 0 := fun h => hℓ (witt_subspace_eq_zero_of_padic_val_prime_lem h y z)
  exact Nat.mem_primeFactors.2 ⟨ℓ.2, dvd_of_one_le_padicValNat (by omega),
    fun h => core_arithmetic_eq_lem_15176 (by rw [h, padicValNat_zero_right])⟩

theorem has_sum_abs_eq_zero_lem (u : ℤ) (y z : A.M.F) :
    HasSum (fun ℓ => A.padicValLogPrimeDef ℓ u y z) (A.wittSubspaceDef_534 u y z) := by
  rw [wittSubspaceDef_534, finsum_eq_sum _ (supp_eq_lem_12 u y z)]
  exact hasSum_sum_of_ne_finset_zero fun ℓ hℓ => by simpa using hℓ

private theorem abs_le_of_has_sum_prime_lem {f g : Nat.Primes → ℝ} {a b : ℝ} (hf : HasSum f a)
    (hg : HasSum g b) (h : ∀ ℓ, |f ℓ| ≤ g ℓ) : |a| ≤ b :=
  abs_le.2 ⟨hasSum_le (fun ℓ => (neg_le_neg (h ℓ)).trans (neg_abs_le (f ℓ))) hg.neg hf,
    hasSum_le (fun ℓ => (le_abs_self _).trans (h ℓ)) hf hg⟩

theorem log_abs_le_lem_32 (u : ℤ) (y y' z z' : A.M.F) :
    A.wittSubspaceDef_534 u y z - A.wittSubspaceDef_534 u y' z' ≤
      Real.log |(u : ℝ)| * (dist y y' * norm_integral_eq_of_measurable_lem z + norm_integral_eq_of_measurable_lem y' * dist z z') := by
  refine hasSum_le (fun ℓ => ?_) ((has_sum_abs_eq_zero_lem u y z).sub (has_sum_abs_eq_zero_lem u y' z'))
    ((padic_val_has_sum_log_eq_lem u).mul_right _)
  have hl : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h := (A.pl ℓ).witt_subspace_le_lem_456 y y' ((padicValInt ℓ u : ℝ≥0) • z)
    ((padicValInt ℓ u : ℝ≥0) • z')
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884, CoreArithmeticNs3666.convex_measure_eq_zero_lem] at h
  simp only [padicValLogPrimeDef, ← mul_sub, mul_assoc]
  refine mul_le_mul_of_nonneg_left (h.trans_eq ?_) hl
  push_cast
  ring

theorem log_abs_eq_zero_lem_2 (u : ℤ) (z : A.M.F) : A.wittSubspaceDef_534 u 0 z = 0 := by
  simp only [wittSubspaceDef_534, padicValLogPrimeDef, Place.mvpoly_poly_eq_lem_1076, mul_zero, finsum_zero]

theorem log_abs_le_lem_92 (u : ℤ) (y z : A.M.F) :
    |A.wittSubspaceDef_534 u y z| ≤ Real.log |(u : ℝ)| * (norm_integral_eq_of_measurable_lem y * norm_integral_eq_of_measurable_lem z) := by
  have h₁ := log_abs_le_lem_32 u y 0 z z
  have h₂ := log_abs_le_lem_32 u 0 y z z
  rw [log_abs_eq_zero_lem_2, sub_zero] at h₁
  rw [log_abs_eq_zero_lem_2, dist_comm (0 : A.M.F)] at h₂
  simp only [dist_self, mul_zero, add_zero, CoreArithmeticNs3666.convex_measure_iff_lem_362] at h₁ h₂
  change _ ≤ Real.log |(u : ℝ)| * (norm_integral_eq_of_measurable_lem y * norm_integral_eq_of_measurable_lem z) at h₁ h₂
  exact abs_le.2 ⟨by linarith, h₁⟩

theorem log_abs_le_lem_52 {v' u : ℤ} (core_arithmetic_eq_lem_15176 : v' ≠ 0) (hu : u ≠ 0) (r : ℕ) (y z w : A.M.F) :
    |A.wittSubspaceDef_534 (v' * u ^ r) y z - A.wittSubspaceDef_534 u y w| ≤
      Real.log |(v' : ℝ)| * (norm_integral_eq_of_measurable_lem y * norm_integral_eq_of_measurable_lem z) +
        Real.log |(u : ℝ)| * (norm_integral_eq_of_measurable_lem y * dist w ((r : ℝ≥0) • z)) := by
  refine abs_le_of_has_sum_prime_lem ((has_sum_abs_eq_zero_lem _ y z).sub (has_sum_abs_eq_zero_lem u y w))
    (((padic_val_has_sum_log_eq_lem v').mul_right _).add ((padic_val_has_sum_log_eq_lem u).mul_right _))
    fun ℓ => ?_
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  have hl : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have hk : padicValInt ℓ (v' * u ^ r) = padicValInt ℓ v' + r * padicValInt ℓ u := by
    rw [padicValInt.mul core_arithmetic_eq_lem_15176 (pow_ne_zero r hu), padicValInt, padicValInt, Int.natAbs_pow,
      padicValNat.pow]
    rfl
  set a := padicValInt ℓ v'
  set c := padicValInt ℓ u
  have e : ((r * c : ℕ) : ℝ≥0) • z = (c : ℝ≥0) • (r : ℝ≥0) • z := by
    rw [← mul_smul, Nat.cast_mul, mul_comm]
  have hd : dist (((a + r * c : ℕ) : ℝ≥0) • z) ((c : ℝ≥0) • w) ≤
      a * norm_integral_eq_of_measurable_lem z + c * dist w ((r : ℝ≥0) • z) := by
    refine (dist_triangle _ (((r * c : ℕ) : ℝ≥0) • z) _).trans_eq ?_
    rw [CoreArithmeticNs3666.abs_eq_fld, e, CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm w]
    push_cast
    rw [add_sub_cancel_right, abs_of_nonneg (by positivity)]
    rfl
  simp only [padicValLogPrimeDef, hk, ← mul_sub, abs_mul, abs_of_nonneg hl]
  calc _ ≤ Real.log ℓ * (norm_integral_eq_of_measurable_lem y * (a * norm_integral_eq_of_measurable_lem z + c * dist w ((r : ℝ≥0) • z))) :=
        mul_le_mul_of_nonneg_left (((A.pl ℓ).abs_le_lem_1768 y _ _).trans
          (mul_le_mul_of_nonneg_left hd (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _))) hl
    _ = _ := by ring

end MatrixLinearNs110

end PlacedTensorLiouville
