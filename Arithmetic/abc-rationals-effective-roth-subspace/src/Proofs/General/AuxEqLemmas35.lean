import Proofs.General.AuxLemmas1344
import Proofs.Measure.MeasureIntegrableIntegral8

section

noncomputable section
namespace aux_sym_4781.AuxNs2032.AuxNs4465
open aux_sym_4249

theorem aux_eq_lem_6231 : integralDef = 3 := by
  have h := aux_sym_4249.integral_eq_lem_57 2
  norm_num [Nat.doubleFactorial] at h
  simpa [aux_sym_4249.integralDef] using h

theorem aux_le_lem_4278 : (3 + 4 * √integralDef) * Real.pi ≤ 2000 := by
  rw [aux_eq_lem_6231]
  have s0 : 0 ≤ √(3 : ℝ) := Real.sqrt_nonneg 3
  have s2 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s : √(3 : ℝ) ≤ 2 := by nlinarith
  have h := mul_le_mul (by linarith : 3 + 4 * √(3 : ℝ) ≤ 11) Real.pi_le_four
                             Real.pi_pos.le (by norm_num)
  linarith

theorem aux_lem_7009 {A : aux_sym_279} (d : AuxNs273 A) : d.aux_decl_646 2000 :=
  aux_lem_10631 d aux_le_lem_4278 (by norm_num)

end aux_sym_4781.AuxNs2032.AuxNs4465
