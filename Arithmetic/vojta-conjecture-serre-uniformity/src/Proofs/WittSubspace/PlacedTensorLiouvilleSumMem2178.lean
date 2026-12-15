module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableLe16
import Proofs.ConvexMeasure.PlacedTensorLiouvilleComputableExists38Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart23
import Proofs.WittSubspace.PlacedTensorLiouvillePadicSumLog
import Proofs.CoreArithmetic.CoreArithmeticUnitPart16

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticNs1568
open CoreArithmeticNs3666 MatrixLinearNs110

theorem sum_mem_lem_2178 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j : Fin (2 * R), f (R - j) := by
  rw [Fin.sum_univ_eq_sum_range fun j => f (R - j)]
  refine (Finset.sum_nbij (fun j : ℕ => (R : ℤ) - j) (fun j hj => ?_) (fun i _ j _ h => ?_) (fun i hi => ?_)
    fun j _ => ?_).symm
  · rw [Finset.mem_range] at hj
    rw [Finset.mem_Ioc]
    omega
  · simpa using h
  · rw [Finset.coe_Ioc, Set.mem_Ioc] at hi
    exact ⟨(R - i).toNat, by rw [Finset.coe_range, Set.mem_Iio]; omega, by simp only; omega⟩
  · push_cast
    rfl

def IsDisjointAbsPrimeEventuallyPred (u : ℕ) : Finset Nat.Primes := u.primeFactors.subtype Nat.Prime

theorem coprime_disjoint_iff_of_prime_lem {u : ℕ} (hu : u ≠ 0) {ℓ : Nat.Primes} : ℓ ∈ IsDisjointAbsPrimeEventuallyPred u ↔ (ℓ : ℕ) ∣ u :=
  Finset.mem_subtype.trans (Nat.mem_primeFactors.trans ⟨fun h => h.2.1, fun h => ⟨ℓ.2, h, hu⟩⟩)

theorem disjoint_abs_eventually_lem {u v : ℕ} (hu : u ≠ 0) (core_arithmetic_eq_lem_15176 : v ≠ 0) (h : u.Coprime v) : Disjoint (IsDisjointAbsPrimeEventuallyPred u) (IsDisjointAbsPrimeEventuallyPred v) :=
  Finset.disjoint_left.2 fun ℓ h₁ h₂ =>
    ℓ.2.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h ((coprime_disjoint_iff_of_prime_lem hu).1 h₁) ((coprime_disjoint_iff_of_prime_lem core_arithmetic_eq_lem_15176).1 h₂))

theorem padic_val_log_sum_mem_lem_8 {u : ℕ} (hu : u ≠ 0) :
    ∑ ℓ ∈ IsDisjointAbsPrimeEventuallyPred u, Real.log ℓ * padicValInt ℓ u = Real.log u := by
  have h := padic_val_has_sum_log_eq_lem u
  rw [Int.cast_natCast, Nat.abs_cast] at h
  refine (hasSum_sum_of_ne_finset_zero fun ℓ hℓ => ?_).unique h
  rw [padicValInt.eq_zero_of_not_dvd fun hd => hℓ ((coprime_disjoint_iff_of_prime_lem hu).2 (Int.natCast_dvd_natCast.1 hd)),
    Nat.cast_zero, mul_zero]

variable {A : MatrixLinearNs110}

theorem sum_le_lem_1100 {u : ℕ} (hu : u ≠ 0) (y z : A.M.F) : A.wittSubspaceDef_534 u y z = ∑ ℓ ∈ IsDisjointAbsPrimeEventuallyPred u, A.padicValLogPrimeDef ℓ u y z :=
  sum_mem_of_prime_lem_6 (Int.natCast_ne_zero.2 hu) y z _ fun _ h => (coprime_disjoint_iff_of_prime_lem hu).2 (Int.natCast_dvd_natCast.1 h)

variable {z : A.M.F} {R : ℕ}

theorem abs_le_lem_2132 (hz : ConvexMeasureNs2026.ConvexMeasureNs836 z R) : norm_integral_eq_of_measurable_lem z ≤ R :=
  (convex_measure_iff_lem_166.2 hz).computable_exists_lem_38.abs_le_lem_2132 R.cast_nonneg A.mass.le

theorem matrix_linear_le_lem_668 (hz : ConvexMeasureNs2026.ConvexMeasureNs836 z R) : norm_integral_eq_of_measurable_lem z.matrix_linear_eq_lem_3254 ≤ R :=
  (FilteredRingGrading.matrix_linear_le_lem_668 (L := A.M.Sub Unit) A.mass z).trans (abs_le_lem_2132 hz)

theorem abs_le_lem_1222 (hz : ConvexMeasureNs2026.ConvexMeasureNs836 z R) : |z.integrable_integral_eq_of_tendsto_lem| ≤ R :=
  (FilteredRingGrading.abs_le_lem_1098 (L := A.M.Sub Unit) A.mass z).trans (abs_le_lem_2132 hz)

def IsCoreArithmeticLePred112 (z : A.M.F) (R : ℕ) (j : Fin (2 * R)) : ℝ := 1 - ConvexMeasureNs826.matrixLinearDef_900 (z.step (R - j))

theorem sum_mem_lem_1032 (j : Fin (2 * R)) : IsCoreArithmeticLePred112 z R j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 ((ConvexMeasureNs826.core_arithmetic_le_lem_1328 le_top).trans_eq A.mass), sub_le_self _ (ConvexMeasureNs826.matrix_le_lem_220 _)⟩

theorem sum_mem_lem_1492 (hz : ConvexMeasureNs2026.ConvexMeasureNs836 z R) : ∑ j, IsCoreArithmeticLePred112 z R j = R - z.integrable_integral_eq_of_tendsto_lem := by
  have h := hz.integral_eq_lem_234
  rw [← Fin.sum_univ_eq_sum_range fun i => ConvexMeasureNs826.matrixLinearDef_900 (z.step (R - i)), A.mass] at h
  simp only [IsCoreArithmeticLePred112, Finset.sum_sub_distrib, ← h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

def core_arithmetic_iff_lem_726 (z : A.M.F) (R : ℕ) : ℝ := ∑ j : Fin (2 * R), IsCoreArithmeticLePred112 z R j * j

theorem witt_subspace_le_lem_550 : 0 ≤ core_arithmetic_iff_lem_726 z R := Finset.sum_nonneg fun j _ => mul_nonneg (sum_mem_lem_1032 j).1 (Nat.cast_nonneg _)

theorem sum_le_lem_428 : core_arithmetic_iff_lem_726 z R ≤ 2 * R ^ 2 := by
  refine (Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (by positivity) (sum_mem_lem_1032 j).2).trans ?_
  rw [Fin.sum_univ_eq_sum_range fun j => (j : ℝ), ← Nat.cast_sum]
  have h : (∑ i ∈ Finset.range (2 * R), i) * 2 ≤ 2 * R ^ 2 * 2 := (Finset.sum_range_id_mul_two (2 * R)).trans_le
    ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_eq (by ring))
  exact_mod_cast Nat.le_of_mul_le_mul_right h two_pos

theorem sum_eq_lem_1642 (hz : ConvexMeasureNs2026.ConvexMeasureNs836 z R) {f : Fin (2 * R) → ℝ} (α β : ℝ) (hf : ∀ j, f j = α - β * j) :
    ∑ j, IsCoreArithmeticLePred112 z R j * f j = α * (R - z.integrable_integral_eq_of_tendsto_lem) - β * core_arithmetic_iff_lem_726 z R := by
  rw [← sum_mem_lem_1492 hz, core_arithmetic_iff_lem_726, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [hf]; ring

theorem log_le_lem_942 {m n : ℕ} (hn : 1 ≤ n) (h : m ≤ 8 * n ^ 2) : coreArithmeticDef_2634 m ≤ 32 * n ^ 2 * Real.log (2 * n) := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine (mono_abs_le_lem_30 h).trans ?_
  have : Real.log (2 * (8 * n ^ 2)) ≤ 4 * Real.log (2 * n) :=
    calc Real.log (2 * (8 * n ^ 2)) ≤ Real.log ((2 * n) ^ 4) := by
          refine Real.log_le_log (by positivity) ?_
          nlinarith [pow_le_pow_right₀ hn (show 2 ≤ 4 by norm_num)]
      _ = 4 * Real.log (2 * n) := by rw [Real.log_pow]; norm_num
  rw [coreArithmeticDef_2634]
  push_cast
  nlinarith [sq_nonneg (n : ℝ)]

end CoreArithmeticNs1568
end PlacedTensorLiouville
