module
public import Proofs.CoreArithmetic.MatrixLinearNs12CoreArithmeticNs2520

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Matrix

namespace CoreArithmeticNs2950

variable {p : ℕ} [Fact p.Prime]

def zmodZmodDef_102 (a b t : ZMod p) : Fin 3 → ZMod p :=
  ![(1 + t ^ 2) * a - 2 * (a + b * t), (1 + t ^ 2) * b - 2 * t * (a + b * t), 1 + t ^ 2]

theorem zmod_ne_zero_lem_142 (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 :=
  Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact hp)

theorem core_arithmetic_eq_zero_of_zmod_lem_2 {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = -1) (t : ZMod p) :
    zmodZmodDef_102 a b t ⬝ᵥ zmodZmodDef_102 a b t = 0 := by
  simp only [zmodZmodDef_102, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one,
    cons_val_two, head_cons, tail_cons]
  linear_combination (1 + t ^ 2) ^ 2 * hab

theorem core_arithmetic_not_of_zmod_lem {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = -1) {t : ZMod p}
    (hm : a + b * t = 0) (hs : 1 + t ^ 2 = 0) : False := by
  have h : (-1 : ZMod p) = 0 := by linear_combination -hab + (a - b * t) * hm + b ^ 2 * hs
  exact neg_ne_zero.mpr one_ne_zero h

theorem core_arithmetic_ne_zero_of_zmod_lem_2 (hp : p ≠ 2) {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = -1) (t : ZMod p) :
    zmodZmodDef_102 a b t ≠ 0 := by
  intro h
  have h0 : (1 + t ^ 2) * a - 2 * (a + b * t) = 0 := by simpa [zmodZmodDef_102] using congrFun h 0
  have h2 : 1 + t ^ 2 = 0 := by simpa [zmodZmodDef_102] using congrFun h 2
  have h_le_hyp_4158 : 2 * (a + b * t) = 0 := by linear_combination -h0 + a * h2
  exact core_arithmetic_not_of_zmod_lem hab ((mul_eq_zero.mp h_le_hyp_4158).resolve_left (zmod_ne_zero_lem_142 hp)) h2

theorem core_arithmetic_ne_of_zmod_lem_6 (hp : p ≠ 2) {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = -1)
    {t t' : ZMod p} (h_ne_hyp_304 : t ≠ t') (c : ZMod p) : zmodZmodDef_102 a b t' ≠ c • zmodZmodDef_102 a b t := by
  intro h
  have h0 : (1 + t' ^ 2) * a - 2 * (a + b * t') = c * ((1 + t ^ 2) * a - 2 * (a + b * t)) := by
    simpa [zmodZmodDef_102] using congrFun h 0
  have h1 : (1 + t' ^ 2) * b - 2 * t' * (a + b * t') =
      c * ((1 + t ^ 2) * b - 2 * t * (a + b * t)) := by
    simpa [zmodZmodDef_102] using congrFun h 1
  have h2 : 1 + t' ^ 2 = c * (1 + t ^ 2) := by simpa [zmodZmodDef_102] using congrFun h 2
  have htwo := zmod_ne_zero_lem_142 hp
  have hm : a + b * t' = c * (a + b * t) := by
    have h_le_hyp_4158 : 2 * (a + b * t' - c * (a + b * t)) = 0 := by linear_combination -h0 + a * h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h_le_hyp_4158).resolve_left htwo)
  have abs_eq_lem_1044 : c * (a + b * t) = 0 := by
    have h_step_hyp_60864 : 2 * (c * (a + b * t)) * (t' - t) = 0 := by
      linear_combination -h1 + b * h2 - 2 * t' * hm
    have h_step_hyp_27612 : 2 * (c * (a + b * t)) = 0 :=
      (mul_eq_zero.mp h_step_hyp_60864).resolve_right (sub_ne_zero.mpr h_ne_hyp_304.symm)
    exact (mul_eq_zero.mp h_step_hyp_27612).resolve_left htwo
  rcases mul_eq_zero.mp abs_eq_lem_1044 with hc | hm0
  · exact core_arithmetic_ne_zero_of_zmod_lem_2 hp hab t' (by rw [h, hc, zero_smul])
  · have hm' : a + b * t' = 0 := by rw [hm, abs_eq_lem_1044]
    have hb : b * (t' - t) = 0 := by linear_combination hm' - hm0
    have polynomial_rings_eq_lem_496 : b = 0 := (mul_eq_zero.mp hb).resolve_right (sub_ne_zero.mpr h_ne_hyp_304.symm)
    have ha0 : a = 0 := by linear_combination hm0 - t * polynomial_rings_eq_lem_496
    have h : (-1 : ZMod p) = 0 := by linear_combination -hab + a * ha0 + b * polynomial_rings_eq_lem_496
    exact neg_ne_zero.mpr one_ne_zero h

end CoreArithmeticNs2950

theorem core_arithmetic_eq_lem_10646 : CoreArithmeticNs2950 := by
  intro p _ hp
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p (-1)
  exact ⟨CoreArithmeticNs2950.zmodZmodDef_102 a b,
    fun t => ⟨CoreArithmeticNs2950.core_arithmetic_ne_zero_of_zmod_lem_2 hp hab t, CoreArithmeticNs2950.core_arithmetic_eq_zero_of_zmod_lem_2 hab t⟩,
    fun t t' c h_ne_hyp_304 => CoreArithmeticNs2950.core_arithmetic_ne_of_zmod_lem_6 hp hab h_ne_hyp_304 c⟩

end Arithmetic2.Variants.MatrixLinearNs12
