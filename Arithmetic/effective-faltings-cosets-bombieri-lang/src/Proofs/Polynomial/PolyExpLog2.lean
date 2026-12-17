module
public import Proofs.Polynomial.PolyExpLog

@[expose] public section

namespace aux_sym_5167.AuxNs6011.AuxNs3439
open Polynomial aux_sym_5167.AuxNs3164.AuxNs3439

theorem aux_lem_18526 (hE : AuxNs4742) (hL : AuxNs1412) (hP : expLogDef_4) :
    auxDef_12265 := by
  intro T hT f hsep H n hH a b hab aux_sym_8036
  have h_step_3470 : (0 : ℝ) ≤ (aux_sym_4157.aux_sym_9553 (b * AuxNs3019.aux_decl_911 f a b).natAbs : ℝ) := Nat.cast_nonneg _
  rcases le_or_gt f.natDegree 1 with hd | hd
  · have hK : (1 : ℝ) ≤ (auxDef_3431 T f.natDegree H n : ℝ) := by
      unfold auxDef_3431
      exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
    calc max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1))
        ≤ (aux_sym_4157.aux_sym_9553 (b * AuxNs3019.aux_decl_911 f a b).natAbs : ℝ) := hL f hd n a b aux_sym_8036
      _ ≤ (auxDef_3431 T f.natDegree H n : ℝ) *
            (aux_sym_4157.aux_sym_9553 (b * AuxNs3019.aux_decl_911 f a b).natAbs : ℝ) := le_mul_of_one_le_left h_step_3470 hK
  · calc max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1))
        ≤ Real.exp (((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * T (f.natDegree + 1) n * (1 + Real.log H)) *
            (aux_sym_4157.aux_sym_9553 (b * AuxNs3019.aux_decl_911 f a b).natAbs : ℝ) := hE T hT f hsep hd H n hH a b hab aux_sym_8036
      _ ≤ (auxDef_3431 T f.natDegree H n : ℝ) *
            (aux_sym_4157.aux_sym_9553 (b * AuxNs3019.aux_decl_911 f a b).natAbs : ℝ) :=
        mul_le_mul_of_nonneg_right (hP f.natDegree H (T (f.natDegree + 1) n) n) h_step_3470

end aux_sym_5167.AuxNs6011.AuxNs3439
