module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLtPart28
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart125

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

theorem sum_mem_of_norm_lem_6 {a : ℕ → ℤ}
    (ha : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (a n : ℂ) * q ^ n) {h : ℕ} (hh : 0 < h) (τ : ℍ) :
    ∑ i ∈ Finset.range h, abelianHeightsDef_800 a (IsCoreArithmeticLtPred58 h i τ) = abelianHeightsDef_800 (fun n => a (h * n)) τ := by
  have infPlaceFinPlaceDiscrDef : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  set ζ : ℂ := Complex.exp (2 * π * Complex.I / h) with h_step_hyp_40152
  set w : ℂ := Function.Periodic.qParam (h : ℝ) τ with h_step_hyp_24272
  have hζ : IsPrimitiveRoot ζ h := Complex.isPrimitiveRoot_exp h hh.ne'
  have hw1 : ‖w‖ < 1 := Function.Periodic.norm_qParam_lt_one (by exact_mod_cast hh) τ.im_pos
  have h_step_hyp_18508 : w ^ h = Function.Periodic.qParam 1 τ := by
    simp only [h_step_hyp_24272, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have matrix_linear_exists_lem_288 : ∀ i : ℕ, Function.Periodic.qParam 1 (IsCoreArithmeticLtPred58 h i τ) = ζ ^ i * w := by
    intro i
    simp only [Function.Periodic.qParam, core_arithmetic_eq_lem_17812 hh, h_step_hyp_40152, h_step_hyp_24272, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have hnorm : ∀ i : ℕ, ‖ζ ^ i * w‖ < 1 := by
    intro i
    rw [norm_mul, norm_pow, hζ.norm'_eq_one hh.ne', one_pow, one_mul]
    exact hw1
  have h_eq_hyp_9550 : ∀ n : ℕ, ∑ i ∈ Finset.range h, (ζ ^ n) ^ i = if h ∣ n then (h : ℂ) else 0 := by
    intro n
    split_ifs with hdvd
    · rw [(hζ.pow_eq_one_iff_dvd n).mpr hdvd]
      simp
    · have coeff_ne_zero_of_val_lem : ζ ^ n ≠ 1 := fun h1 => hdvd ((hζ.pow_eq_one_iff_dvd n).mp h1)
      rw [geom_sum_eq coeff_ne_zero_of_val_lem, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
        zero_div]
  set g : ℕ → ℂ := fun n => if h ∣ n then (h : ℂ) * ((a n : ℂ) / n * w ^ n) else 0 with h_step_hyp_50890
  have hswap : ∑ i ∈ Finset.range h, abelianHeightsDef_800 a (IsCoreArithmeticLtPred58 h i τ) = ∑' n : ℕ, g n := by
    simp only [abelianHeightsDef_800, sumDef_622, matrix_linear_exists_lem_288]
    rw [← Summable.tsum_finsetSum (fun i _ => core_arithmetic_eq_lem_20728 (ha _ (hnorm i)))]
    refine tsum_congr fun n => ?_
    have h_abs_hyp_36 : ∀ i : ℕ, (a n : ℂ) / n * (ζ ^ i * w) ^ n = (a n : ℂ) / n * w ^ n * (ζ ^ n) ^ i := by
      intro i
      rw [mul_pow, ← pow_mul, mul_comm i n, pow_mul]
      ring
    simp only [h_abs_hyp_36, ← Finset.mul_sum, h_eq_hyp_9550, h_step_hyp_50890]
    split_ifs <;> ring
  have hsupp : Function.support g ⊆ Set.range (fun m : ℕ => h * m) := by
    intro n hn
    by_contra hnot
    apply hn
    have hdvd : ¬ h ∣ n := fun ⟨m, hm⟩ => hnot ⟨m, hm.symm⟩
    simp [h_step_hyp_50890, hdvd]
  rw [hswap, ← (mul_right_injective₀ hh.ne').tsum_eq hsupp]
  simp only [abelianHeightsDef_800, sumDef_622]
  refine tsum_congr fun m => ?_
  simp only [h_step_hyp_50890, dvd_mul_right, ite_true, ← h_step_hyp_18508]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    push_cast
    rw [← pow_mul]
    field_simp

end Corollaries
