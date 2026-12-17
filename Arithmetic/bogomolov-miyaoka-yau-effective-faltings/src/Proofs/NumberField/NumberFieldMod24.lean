import Proofs.NumberField.NumberFieldPlaceFinrank28

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs9

open Module NumberField AuxNs5946
open scoped Classical

namespace AuxNs3140

def auxDef_11834 (v : AbsoluteValue aux_sym_7787 ℝ) (aux_sym_6589 : IsNonarchimedean v) (s : ℝ) (hs : 0 < s) :
    AbsoluteValue aux_sym_7787 ℝ where
  toFun x := v x ^ s
  map_mul' x y := by
    simp only [map_mul]
    exact Real.mul_rpow (v.nonneg x) (v.nonneg y)
  nonneg' x := Real.rpow_nonneg (v.nonneg x) s
  eq_zero' x := by
    rw [Real.rpow_eq_zero (v.nonneg x) hs.ne']
    exact v.eq_zero
  add_le' x y := by
    have h1 : v (x + y) ^ s ≤ (max (v x) (v y)) ^ s :=
      Real.rpow_le_rpow (v.nonneg _) (aux_sym_6589 x y) hs.le
    have h2 : (max (v x) (v y)) ^ s ≤ v x ^ s + v y ^ s := by
      rcases le_total (v x) (v y) with h | h
      · rw [max_eq_right h]
        linarith [Real.rpow_nonneg (v.nonneg x) s]
      · rw [max_eq_left h]
        linarith [Real.rpow_nonneg (v.nonneg y) s]
    exact h1.trans h2

theorem aux_eq_lem_1826 (v : AbsoluteValue aux_sym_7787 ℝ) (aux_sym_6589 : IsNonarchimedean v) (s : ℝ) (hs : 0 < s)
    (x : aux_sym_7787) : auxDef_11834 v aux_sym_6589 s hs x = v x ^ s := rfl

end AuxNs3140

theorem AuxNs3140 : auxDef_10650 := by
  intro F _ _ _ v l hA
  obtain ⟨aux_sym_6589, t, ht, h_step_756⟩ := hA
  refine ⟨AuxNs3140.auxDef_11834 v aux_sym_6589 t⁻¹ (inv_pos.mpr ht), fun a => ?_, fun a => ?_⟩
  · rw [AuxNs3140.aux_eq_lem_1826, h_step_756 a]
    exact Real.rpow_rpow_inv (AbsoluteValue.nonneg _ a) ht.ne'
  · rw [AuxNs3140.aux_eq_lem_1826]
    conv_lhs => rw [← Real.one_rpow t⁻¹]
    exact Real.rpow_le_rpow_iff (v.nonneg a) zero_le_one (inv_pos.mpr ht)

end aux_sym_5167.AuxNs6225.AuxNs9
