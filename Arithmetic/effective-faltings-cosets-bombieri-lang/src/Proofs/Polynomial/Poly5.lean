module
public import Proofs.Polynomial.PolyExpLog

@[expose] public section

namespace aux_sym_5167.AuxNs6011.AuxNs3439
open Polynomial aux_sym_5167.AuxNs3164.AuxNs3439

theorem aux_lem_12073 (hE : AuxNs4742) (hL : AuxNs1412) (hM : AuxNs5551) :
    auxDef_8695 := by
  intro T hT q n f hsep hq H h_step_43708 hH a b hab aux_sym_8036
  subst hq
  have h_step_3470 : (0 : ℝ) ≤ (aux_sym_4157.aux_sym_9553 (b * AuxNs3019.aux_decl_911 f a b).natAbs : ℝ) := Nat.cast_nonneg _
  unfold auxDef_6347
  rcases le_or_gt f.natDegree 1 with hd | hd
  · have aux_sym_3753 : (1 : ℝ) ≤ (H : ℝ) ^ (3 * f.natDegree * T (f.natDegree + 1) n) :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ H))
    calc _ ≤ (aux_sym_4157.aux_sym_9553 (b * AuxNs3019.aux_decl_911 f a b).natAbs : ℝ) := hL f hd n a b aux_sym_8036
      _ = 1 * (aux_sym_4157.aux_sym_9553 (b * AuxNs3019.aux_decl_911 f a b).natAbs : ℝ) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right aux_sym_3753 h_step_3470
  · calc _ ≤ _ := hE T hT f hsep hd H n hH a b hab aux_sym_8036
      _ ≤ _ := mul_le_mul_of_nonneg_right (hM f.natDegree H (T (f.natDegree + 1) n) n h_step_43708) h_step_3470

end aux_sym_5167.AuxNs6011.AuxNs3439
