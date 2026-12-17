import Proofs.NumberField.NumberFieldMod20
import Proofs.NumberField.NumberFieldFinrankIdeal15

namespace aux_sym_5167.AuxNs6225

open NumberField IsDedekindDomain

def auxDef_12831 : Prop := ∃ (C : AuxNs2369 ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.aux_sym_2928 ∧ aux_decl_114 C l ≠ 0 ∧
  auxDef_7554 C l ≤ 3 / 2 ∧ 3 ≤ aux_sym_4185 C l

theorem AuxNs1309.aux_sym_5421 (h : numberFieldDef_216) : auxDef_4635 → auxDef_12831 := by
  rintro ⟨C, l, h3, h1, h0, -⟩
  have h4 : 1 ≤ aux_decl_114 C l := le_iInf₂ fun ν hν => by
    exact_mod_cast Nat.pos_of_ne_zero fun e => h0 (e ▸ hν)
  refine ⟨C, l, h3, (zero_lt_one.trans_le h4).ne', ((h ℚ C l (by omega)).2.2 _ h1).trans ?_, ?_⟩
  · have : (3 : ℝ) ≤ C.aux_sym_2928 := by exact_mod_cast h3
    rw [aux_sym_2102, if_pos (by linarith)]
    norm_num
  · refine ENat.toNat_le_toNat (m := 3) (le_min ?_ (le_mul_of_one_le_right' h4))
      ((min_le_left _ _).trans_lt (ENat.coe_lt_top _)).ne
    exact_mod_cast (by omega : 3 ≤ 2 * C.aux_sym_2928 - 2)

end aux_sym_5167.AuxNs6225
