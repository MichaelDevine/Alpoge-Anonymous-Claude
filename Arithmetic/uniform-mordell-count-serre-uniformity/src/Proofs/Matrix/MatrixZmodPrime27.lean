module
public import Proofs.Matrix.MatrixDetTrace26

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open Matrix

namespace AuxNs5019

variable {p : ℕ} [Fact p.Prime]

def zmodDef_100 (a b t : ZMod p) : Fin 3 → ZMod p :=
  ![(1 + t ^ 2) * a - 2 * (a + b * t), (1 + t ^ 2) * b - 2 * t * (a + b * t), 1 + t ^ 2]

theorem zmod_ne_zero_lem_30 (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 :=
  Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact hp)

theorem eq_zero_of_zmod_lem_33 {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = -1) (t : ZMod p) :
    zmodDef_100 a b t ⬝ᵥ zmodDef_100 a b t = 0 := by
  simp only [zmodDef_100, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one,
    cons_val_two, head_cons, tail_cons]
  linear_combination (1 + t ^ 2) ^ 2 * hab

theorem of_zmod_lem_39 {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = -1) {t : ZMod p}
    (hm : a + b * t = 0) (hs : 1 + t ^ 2 = 0) : False := by
  have h : (-1 : ZMod p) = 0 := by linear_combination -hab + (a - b * t) * hm + b ^ 2 * hs
  exact neg_ne_zero.mpr one_ne_zero h

theorem ne_zero_of_zmod_lem_23 (hp : p ≠ 2) {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = -1) (t : ZMod p) :
    zmodDef_100 a b t ≠ 0 := by
  intro h
  have h0 : (1 + t ^ 2) * a - 2 * (a + b * t) = 0 := by simpa [zmodDef_100] using congrFun h 0
  have h2 : 1 + t ^ 2 = 0 := by simpa [zmodDef_100] using congrFun h 2
  have h_step_15217 : 2 * (a + b * t) = 0 := by linear_combination -h0 + a * h2
  exact of_zmod_lem_39 hab ((mul_eq_zero.mp h_step_15217).resolve_left (zmod_ne_zero_lem_30 hp)) h2

theorem ne_of_zmod_lem_14 (hp : p ≠ 2) {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = -1)
    {t t' : ZMod p} (h_step_36891 : t ≠ t') (c : ZMod p) : zmodDef_100 a b t' ≠ c • zmodDef_100 a b t := by
  intro h
  have h0 : (1 + t' ^ 2) * a - 2 * (a + b * t') = c * ((1 + t ^ 2) * a - 2 * (a + b * t)) := by
    simpa [zmodDef_100] using congrFun h 0
  have h1 : (1 + t' ^ 2) * b - 2 * t' * (a + b * t') =
      c * ((1 + t ^ 2) * b - 2 * t * (a + b * t)) := by
    simpa [zmodDef_100] using congrFun h 1
  have h2 : 1 + t' ^ 2 = c * (1 + t ^ 2) := by simpa [zmodDef_100] using congrFun h 2
  have htwo := zmod_ne_zero_lem_30 hp
  have hm : a + b * t' = c * (a + b * t) := by
    have h_step_15217 : 2 * (a + b * t' - c * (a + b * t)) = 0 := by linear_combination -h0 + a * h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h_step_15217).resolve_left htwo)
  have aux_sym_7610 : c * (a + b * t) = 0 := by
    have h_step_53852 : 2 * (c * (a + b * t)) * (t' - t) = 0 := by
      linear_combination -h1 + b * h2 - 2 * t' * hm
    have h_step_24419 : 2 * (c * (a + b * t)) = 0 :=
      (mul_eq_zero.mp h_step_53852).resolve_right (sub_ne_zero.mpr h_step_36891.symm)
    exact (mul_eq_zero.mp h_step_24419).resolve_left htwo
  rcases mul_eq_zero.mp aux_sym_7610 with hc | hm0
  · exact ne_zero_of_zmod_lem_23 hp hab t' (by rw [h, hc, zero_smul])
  · have hm' : a + b * t' = 0 := by rw [hm, aux_sym_7610]
    have hb : b * (t' - t) = 0 := by linear_combination hm' - hm0
    have aux_sym_989 : b = 0 := (mul_eq_zero.mp hb).resolve_right (sub_ne_zero.mpr h_step_36891.symm)
    have ha0 : a = 0 := by linear_combination hm0 - t * aux_sym_989
    have h : (-1 : ZMod p) = 0 := by linear_combination -hab + a * ha0 + b * aux_sym_989
    exact neg_ne_zero.mpr one_ne_zero h

end AuxNs5019

theorem aux_lem_13795 : AuxNs5019 := by
  intro p _ hp
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p (-1)
  exact ⟨AuxNs5019.zmodDef_100 a b,
    fun t => ⟨AuxNs5019.ne_zero_of_zmod_lem_23 hp hab t, AuxNs5019.eq_zero_of_zmod_lem_33 hab t⟩,
    fun t t' c h_step_36891 => AuxNs5019.ne_of_zmod_lem_14 hp hab h_step_36891 c⟩

end aux_sym_5167.AuxNs105.aux_sym_66
