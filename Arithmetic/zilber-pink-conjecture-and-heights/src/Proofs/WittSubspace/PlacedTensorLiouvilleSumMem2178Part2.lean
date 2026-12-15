module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogLePrime
import Proofs.ConvexMeasure.PlacedTensorLiouvilleComputableExists38Part4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart54
import Proofs.WittSubspace.PlacedTensorLiouvillePadicSumLogPart2
import Proofs.CoreArithmetic.CoreArithmeticUnitPart16

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticNs1568
open CoreArithmeticNs3666 MatrixLinearNs110

theorem sum_mem_lem_2178 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j : Fin (2 * R), f (R - j) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => f (R - j))]
  refine Finset.sum_nbij' (fun i => ((R : ℤ) - i).toNat) (fun j => R - j) ?_ ?_ ?_ ?_ ?_ <;>
    intro i hi <;> simp only [Finset.mem_Ioc, Finset.mem_range] at hi ⊢
  all_goals try omega
  rw [← Int.cast_natCast (R := ℝ) ((R : ℤ) - i).toNat, Int.toNat_of_nonneg (by omega)]
  push_cast; ring_nf

def IsDisjointAbsPrimeEventuallyPred (u : ℕ) : Finset Nat.Primes := u.primeFactors.subtype Nat.Prime

theorem coprime_disjoint_iff_of_prime_lem {u : ℕ} (hu : u ≠ 0) {ℓ : Nat.Primes} : ℓ ∈ IsDisjointAbsPrimeEventuallyPred u ↔ (ℓ : ℕ) ∣ u :=
  Finset.mem_subtype.trans (by simp [ℓ.2, hu])

theorem disjoint_abs_eventually_lem {u v : ℕ} (hu : u ≠ 0) (core_arithmetic_eq_lem_15176 : v ≠ 0) (h : u.Coprime v) :
    Disjoint (IsDisjointAbsPrimeEventuallyPred u) (IsDisjointAbsPrimeEventuallyPred v) :=
  Finset.disjoint_left.2 fun ℓ hu' hv' => ℓ.2.ne_one
    (Nat.eq_one_of_dvd_coprimes h ((coprime_disjoint_iff_of_prime_lem hu).1 hu') ((coprime_disjoint_iff_of_prime_lem core_arithmetic_eq_lem_15176).1 hv'))

theorem padic_val_log_sum_mem_lem_8 {u : ℕ} (hu : u ≠ 0) :
    ∑ ℓ ∈ IsDisjointAbsPrimeEventuallyPred u, Real.log ℓ * padicValInt ℓ u = Real.log u := by
  refine ((hasSum_sum_of_ne_finset_zero fun ℓ hℓ => ?_).unique (padic_val_has_sum_log_eq_lem u)).trans
    (by simp)
  rw [padicValInt.eq_zero_of_not_dvd fun d => hℓ ((coprime_disjoint_iff_of_prime_lem hu).2 (Int.natCast_dvd_natCast.1 d))]
  simp

variable {A : MatrixLinearNs110}

theorem sum_le_lem_1100 {u : ℕ} (hu : u ≠ 0) (y z : A.M.F) :
    A.wittSubspaceDef_534 u y z = ∑ ℓ ∈ IsDisjointAbsPrimeEventuallyPred u, A.padicValLogPrimeDef ℓ u y z :=
  sum_mem_of_prime_lem_6 (by exact_mod_cast hu) y z _ fun _ h =>
    (coprime_disjoint_iff_of_prime_lem hu).2 (Int.natCast_dvd_natCast.1 h)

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
  have hm : PlacedTensorLiouville.mass_2 (A.M.Sub Unit) = 1 := A.mass
  have W := (convex_measure_iff_lem_166.2 hz).computable_exists_lem_38
  have hc : (Finset.Ioc (-(R : ℤ)) R).filter (· ≤ 0) = Finset.Ioc (-(R : ℤ)) 0 := by
    ext; simp; omega
  rw [FilteredRingGrading.abs_integral_le_lem, sum_integral_mem_lem_2 one_pos (r := R) (fun a => ?_) (fun a ha => ?_)
    (fun a ha => ?_)]
  · simp [IsCoreArithmeticLePred112, ← sum_mem_lem_2178 R fun a => ConvexMeasureNs826.matrixLinearDef_900 (z.step a), hc, hm, ConvexMeasureNs826.convex_measure_eq_lem_1920,
      Finset.sum_sub_distrib]; ring
  · simp only [one_mul, div_one, ← hz.1 a, Int.cast_nonpos, Int.ceil_le, Int.cast_zero]
  · simp [W.low a (by simpa using ha), (ha.trans (by simp) : a ≤ 0), mass_2]
  · simp [W.high a (by simpa using ha), CoreArithmeticExtendNs4.val_bot, (by simpa using ha : (R : ℝ) < a).trans_le']

def core_arithmetic_iff_lem_726 (z : A.M.F) (R : ℕ) : ℝ := ∑ j : Fin (2 * R), IsCoreArithmeticLePred112 z R j * j

theorem witt_subspace_le_lem_550 : 0 ≤ core_arithmetic_iff_lem_726 z R :=
  Finset.sum_nonneg fun j _ => mul_nonneg (sum_mem_lem_1032 j).1 (Nat.cast_nonneg _)

theorem sum_le_lem_428 : core_arithmetic_iff_lem_726 z R ≤ 2 * R ^ 2 := by
  refine (Finset.sum_le_sum fun j _ =>
    mul_le_of_le_one_left (Nat.cast_nonneg _) (sum_mem_lem_1032 j).2).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)), ← Nat.cast_sum]
  exact_mod_cast (by nlinarith [Finset.sum_range_id_mul_two (2 * R),
    Nat.mul_le_mul_left (2 * R) (Nat.sub_le (2 * R) 1)] : ∑ i ∈ Finset.range (2 * R), i ≤ 2 * R ^ 2)

theorem sum_eq_lem_1642 (hz : ConvexMeasureNs2026.ConvexMeasureNs836 z R) {f : Fin (2 * R) → ℝ} (α β : ℝ)
    (hf : ∀ j, f j = α - β * j) :
    ∑ j, IsCoreArithmeticLePred112 z R j * f j = α * (R - z.integrable_integral_eq_of_tendsto_lem) - β * core_arithmetic_iff_lem_726 z R := by
  rw [← sum_mem_lem_1492 hz, core_arithmetic_iff_lem_726, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [hf]; ring

theorem log_le_lem_942 {m n : ℕ} (hn : 1 ≤ n) (h : m ≤ 8 * n ^ 2) :
    coreArithmeticDef_2634 m ≤ 32 * n ^ 2 * Real.log (2 * n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : (m : ℝ) ≤ 8 * n ^ 2 := by exact_mod_cast h
  have hL := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * n)
  obtain rfl | h0 := m.eq_zero_or_pos
  · simp [coreArithmeticDef_2634]; nlinarith [sq_nonneg (n : ℝ)]
  have := Real.log_le_log (by positivity)
    (by nlinarith [pow_le_pow_right₀ hn' (by norm_num : 2 ≤ 4)] : 2 * (m : ℝ) ≤ (2 * n) ^ 4)
  push_cast [Real.log_pow] at this
  unfold coreArithmeticDef_2634; nlinarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg m)]

end CoreArithmeticNs1568
end PlacedTensorLiouville
