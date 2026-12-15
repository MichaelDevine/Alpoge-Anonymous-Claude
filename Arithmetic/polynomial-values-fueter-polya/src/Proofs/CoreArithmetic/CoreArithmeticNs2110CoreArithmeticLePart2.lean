module
public import Proofs.CoreArithmetic.CoreArithmeticNs2110NcardAbsNe

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.CoreArithmeticNs2110

namespace CoreArithmeticNs3362

variable {d : ℕ}

theorem core_arithmetic_le_lem_1354 (x : Fin d → ℤ) : 0 ≤ coreArithmeticDef_150 x :=
  Int.nonneg_of_normalize_eq_self (Finset.normalize_gcd (s := Finset.univ) (f := x))

theorem core_arithmetic_iff_lem_810 (x : Fin d → ℤ) (i : Fin d) : coreArithmeticDef_150 x ∣ x i :=
  Finset.gcd_dvd (Finset.mem_univ i)

theorem core_arithmetic_iff_lem_548 (x : Fin d → ℤ) : coreArithmeticDef_150 x = 0 ↔ x = 0 := by
  unfold coreArithmeticDef_150
  rw [Finset.gcd_eq_zero_iff, funext_iff]
  simp

theorem core_arithmetic_ne_zero_lem_458 (x : Fin d → ℤ) : x = coreArithmeticDef_150 x • coreArithmeticDef_130 x := by
  funext i
  simp only [coreArithmeticDef_130, Pi.smul_apply, smul_eq_mul]
  exact (Int.mul_ediv_cancel' (core_arithmetic_iff_lem_810 x i)).symm

theorem core_arithmetic_exists_lem_1294 {x : Fin d → ℤ} (hx : x ≠ 0) : coreArithmeticDef_150 (coreArithmeticDef_130 x) = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.1 hx
  exact Finset.gcd_div_eq_one (Finset.mem_univ i) hi

theorem core_arithmetic_eq_lem_1156 (x : Fin d → ℤ) : coreArithmeticDef_150 (-x) = coreArithmeticDef_150 x := by
  apply Int.dvd_antisymm (core_arithmetic_le_lem_1354 _) (core_arithmetic_le_lem_1354 _)
  · exact Finset.dvd_gcd fun i _ => by simpa using core_arithmetic_iff_lem_810 (-x) i
  · exact Finset.dvd_gcd fun i _ => by simpa using (core_arithmetic_iff_lem_810 x i).neg_right

theorem core_arithmetic_eq_lem_1994 (x : Fin d → ℤ) : coreArithmeticDef_130 (-x) = -coreArithmeticDef_130 x := by
  funext i
  simp only [coreArithmeticDef_130, core_arithmetic_eq_lem_1156, Pi.neg_apply]
  exact Int.neg_ediv_of_dvd (core_arithmetic_iff_lem_810 x i)

theorem core_arithmetic_le_lem_98 (x y : Fin d → ℤ) : x ⬝ᵥ y = coreArithmeticDef_150 x * (coreArithmeticDef_130 x ⬝ᵥ y) := by
  conv_lhs => rw [core_arithmetic_ne_zero_lem_458 x]
  rw [smul_dotProduct, smul_eq_mul]

theorem core_arithmetic_le_lem_5190 (x : Fin d → ℤ) : 0 ≤ coreArithmeticDef_812 x := by
  unfold coreArithmeticDef_812 dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem core_arithmetic_eq_lem_15382 (x : Fin d → ℤ) : coreArithmeticDef_812 x = coreArithmeticDef_150 x ^ 2 * coreArithmeticDef_812 (coreArithmeticDef_130 x) := by
  unfold coreArithmeticDef_812
  conv_lhs => rw [core_arithmetic_ne_zero_lem_458 x]
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, sq, mul_assoc]

end CoreArithmeticNs3362

open CoreArithmeticNs3362 in
theorem abs_eq_zero_lem_58 : CoreArithmeticNs3362 := by
  intro d x y
  refine ⟨core_arithmetic_le_lem_1354 x, core_arithmetic_iff_lem_810 x, fun hx => ⟨?_, core_arithmetic_exists_lem_1294 hx⟩,
    core_arithmetic_ne_zero_lem_458 x, ?_, ?_, ?_⟩
  · exact lt_of_le_of_ne (core_arithmetic_le_lem_1354 x) fun h => hx ((core_arithmetic_iff_lem_548 x).1 h.symm)
  · rw [core_arithmetic_eq_lem_1994]
    simp [coreArithmeticDef_812]
  · rw [core_arithmetic_le_lem_98, mul_eq_zero, core_arithmetic_iff_lem_548, or_comm]
  · rcases eq_or_ne x 0 with hx | hx
    · have h0 : coreArithmeticDef_130 x = 0 := by
        funext i
        simp [coreArithmeticDef_130, hx]
      rw [h0, hx]
    · have hg : 1 ≤ coreArithmeticDef_150 x := lt_of_le_of_ne (core_arithmetic_le_lem_1354 x)
        (fun h => hx ((core_arithmetic_iff_lem_548 x).1 h.symm))
      rw [core_arithmetic_eq_lem_15382 x]
      have hp := core_arithmetic_le_lem_5190 (coreArithmeticDef_130 x)
      have : 1 ≤ coreArithmeticDef_150 x ^ 2 := one_le_pow₀ hg
      nlinarith

end Arithmetic2.TorusFourierNs28.CoreArithmeticNs2110
