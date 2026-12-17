module
public import Proofs.NumberField.NumberFieldLogSumLe
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq33

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open NumberField IsDedekindDomain aux_sym_4157 Module

private lemma AuxNs5508.mono {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {n : ℕ}
    {B B' : ℝ} (h : AuxNs5508 F K n B) (hB : B ≤ B') : AuxNs5508 F K n B' := by
  obtain ⟨z, G, hz, hG, h_step_21571, aux_sym_8921, h_step_43670⟩ := h
  exact ⟨z, G, hz, hG, h_step_21571, aux_sym_8921, h_step_43670.trans hB⟩

theorem aux_lem_618 (h : AuxNs42) : auxDef_10040 := by
  intro g d hg
  obtain ⟨c, C, -, hadm⟩ := h.aux_lem_1419 (d := d) hg
  obtain ⟨C', hC', aux_sym_6094⟩ := aux_le_lem_1253 hg d
  refine ⟨C' * max 1 C * (1 + Real.log c.factorial), ?_⟩
  intro F _ _ hd K L _ _ _ _ _ _ _ _ _ _ hgen S hS
  obtain ⟨S', h_step_28015, h_step_37850, hsize⟩ := log_finset_le_lem_14 c S
  obtain ⟨x, hx, r, J, e, he⟩ :=
    exists_of_number_field_finrank_lem hg F hd K L hgen S' fun l hl => hS l fun h => hl (h_step_28015 h)
  obtain ⟨e', aux_sym_7719⟩ := hadm (aux_sym_2482.mk F K L hd hgen x hx S' r) h_step_37850 ⟨J, e, he⟩
  refine (aux_sym_6094 _ _ e' aux_sym_7719.toAuxStruct).mono ?_
  have h1 := le_of_finset_lem_147 S'
  have hmax : max 1 (C * conductorSize_2 F S') ≤ max 1 C * conductorSize_2 F S' :=
    max_le (by nlinarith [le_max_left 1 C]) (by nlinarith [le_max_right 1 C])
  calc C' * max 1 (C * conductorSize_2 F S') ≤ C' * (max 1 C * conductorSize_2 F S') :=
        mul_le_mul_of_nonneg_left hmax hC'
    _ ≤ C' * (max 1 C * ((1 + Real.log c.factorial) * conductorSize_2 F S)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsize (by positivity)) hC'
    _ = C' * max 1 C * (1 + Real.log c.factorial) * conductorSize_2 F S := by ring

end aux_sym_5167.aux_sym_3096
