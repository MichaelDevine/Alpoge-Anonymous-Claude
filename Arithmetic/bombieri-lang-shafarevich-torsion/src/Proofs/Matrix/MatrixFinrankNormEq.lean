import Proofs.NumberField.NumberFieldFinrankNorm2

open scoped ENNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328
open aux_sym_4249 aux_sym_5167.aux_sym_10058

namespace AuxNs6369

private theorem aux_eq_lem_5373 {T : aux_sym_223} {B S' : T.Sub Unit} (le : S' ≤ B) (W : T.Sub Unit) :
    T.rel B W = T.rel B (S' ⊔ W) + T.rel S' W := by
  rw [← T.aux_eq_lem_15046 B, T.rel_add (le_sup_right : W ≤ S' ⊔ W) (sup_le_sup_right le _), T.aux_eq_lem_15046, sup_comm B,
    T.aux_eq_lem_8750 le_sup_right]

private theorem ennreal_le_lem_11 {T : aux_sym_223} {B S S' W : T.Sub Unit} (le : S' ≤ B) {c x y : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y)
    (hB : T.rel B W = ENNReal.ofReal (c * x)) (hS' : T.rel S' W = ENNReal.ofReal (c * y)) :
    ENNReal.ofReal (c * (x - y)) ≤ T.rel S (S' ⊔ W) + T.rel B (S ⊔ S') := by
  have split := aux_eq_lem_5373 le W
  rw [hB, hS'] at split
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hc hy), split, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  have zero : T.rel S' (S' ⊔ W) = 0 := T.aux_sym_7315 le_sup_left
  simpa only [zero, add_zero] using AuxNs6456.aux_le_lem_9290 B S S' (S' ⊔ W)

end AuxNs6369

open AuxNs6369 in
theorem aux_lem_18419 (h : AuxNs3717) : AuxNs6369 := by
  intro A ℓ a U U' ha hU hU'
  set T := (A.B.pl ℓ).T
  set W := A.B.op ℓ (Matrix.of fun _ _ : Unit => a) T.o
  set c : ℝ := (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F
  have hc : 0 ≤ c := by positivity
  have le : A.B.aux_sym_2528 ℓ U' ≤ A.B.aux_sym_2528 ℓ (U ⊔ U') := (A.B.aux_sym_2528 ℓ).monotone le_sup_right
  have h_step_31029 : A.B.aux_sym_2528 ℓ U ≤ A.B.aux_sym_2528 ℓ (U ⊔ U') := (A.B.aux_sym_2528 ℓ).monotone le_sup_left
  have key := ennreal_le_lem_11 (S := A.B.aux_sym_2528 ℓ U) le hc (aux_sym_3844.aux_le_lem_9167 U') (A.B.fld_1415 ℓ a (U ⊔ U') ha)
    (A.B.fld_1415 ℓ a U' ha)
  have h_step_13902 : T.rel (A.B.aux_sym_2528 ℓ (U ⊔ U')) (A.B.aux_sym_2528 ℓ U ⊔ A.B.aux_sym_2528 ℓ U') ≠ ∞ := (h A U U' hU hU').1 ℓ
  have h_step_4803 : T.rel (A.B.aux_sym_2528 ℓ U) (A.B.aux_sym_2528 ℓ U' ⊔ W) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ ((T.aux_le_lem_5168 h_step_31029 _).trans (T.aux_le_lem_9646 _ le_sup_right))
    exact (A.B.fld_1415 ℓ a (U ⊔ U') ha).trans_ne ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.2 ⟨h_step_4803, h_step_13902⟩),
    ENNReal.toReal_add h_step_4803 h_step_13902] at key
  rw [AuxStruct315.aux_eq_lem_12754, aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150]
  exact key

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328
