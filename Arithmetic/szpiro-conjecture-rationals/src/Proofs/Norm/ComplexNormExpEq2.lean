module
public import Proofs.Matrix.MatrixComplex18
public import Proofs.Norm.SubgroupComplexNorm

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

theorem finset_sum_eq_of_complex_lem_4 {a : ℕ → ℤ}
    (ha : ∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => (a n : ℂ) * q ^ n) {h : ℕ} (hh : 0 < h) (τ : ℍ) :
    ∑ i ∈ Finset.range h, aux_sym_10246 a (complexDef_398 h i τ) = aux_sym_10246 (fun n => a (h * n)) τ := by
  have aux_sym_8602 : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  set ζ : ℂ := Complex.exp (2 * π * Complex.I / h) with h_step_35449
  set w : ℂ := Function.Periodic.qParam (h : ℝ) τ with h_step_21501
  have hζ : IsPrimitiveRoot ζ h := Complex.isPrimitiveRoot_exp h hh.ne'
  have hw1 : ‖w‖ < 1 := Function.Periodic.norm_qParam_lt_one (by exact_mod_cast hh) τ.im_pos
  have h_step_16362 : w ^ h = Function.Periodic.qParam 1 τ := by
    simp only [h_step_21501, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have aux_sym_2202 : ∀ i : ℕ, Function.Periodic.qParam 1 (complexDef_398 h i τ) = ζ ^ i * w := by
    intro i
    simp only [Function.Periodic.qParam, complex_eq_lem_522 hh, h_step_35449, h_step_21501, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have hnorm : ∀ i : ℕ, ‖ζ ^ i * w‖ < 1 := by
    intro i
    rw [norm_mul, norm_pow, hζ.norm'_eq_one hh.ne', one_pow, one_mul]
    exact hw1
  have h_step_54523 : ∀ n : ℕ, ∑ i ∈ Finset.range h, (ζ ^ n) ^ i = if h ∣ n then (h : ℂ) else 0 := by
    intro n
    split_ifs with hdvd
    · rw [(hζ.pow_eq_one_iff_dvd n).mpr hdvd]
      simp
    · have aux_sym_8036 : ζ ^ n ≠ 1 := fun h1 => hdvd ((hζ.pow_eq_one_iff_dvd n).mp h1)
      rw [geom_sum_eq aux_sym_8036, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
        zero_div]
  set g : ℕ → ℂ := fun n => if h ∣ n then (h : ℂ) * ((a n : ℂ) / n * w ^ n) else 0 with h_step_45057
  have hswap : ∑ i ∈ Finset.range h, aux_sym_10246 a (complexDef_398 h i τ) = ∑' n : ℕ, g n := by
    simp only [aux_sym_10246, complexSumDef_70, aux_sym_2202]
    rw [← Summable.tsum_finsetSum (fun i _ => complex_lem_304 (ha _ (hnorm i)))]
    refine tsum_congr fun n => ?_
    have h_step_12338 : ∀ i : ℕ, (a n : ℂ) / n * (ζ ^ i * w) ^ n = (a n : ℂ) / n * w ^ n * (ζ ^ n) ^ i := by
      intro i
      rw [mul_pow, ← pow_mul, mul_comm i n, pow_mul]
      ring
    simp only [h_step_12338, ← Finset.mul_sum, h_step_54523, h_step_45057]
    split_ifs <;> ring
  have hsupp : Function.support g ⊆ Set.range (fun m : ℕ => h * m) := by
    intro n hn
    by_contra hnot
    apply hn
    have hdvd : ¬ h ∣ n := fun ⟨m, hm⟩ => hnot ⟨m, hm.symm⟩
    simp [h_step_45057, hdvd]
  rw [hswap, ← (mul_right_injective₀ hh.ne').tsum_eq hsupp]
  simp only [aux_sym_10246, complexSumDef_70]
  refine tsum_congr fun m => ?_
  simp only [h_step_45057, dvd_mul_right, ite_true, ← h_step_16362]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    push_cast
    rw [← pow_mul]
    field_simp

end AuxNs3019
