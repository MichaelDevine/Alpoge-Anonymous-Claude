import Proofs.Galois.GaloisIntermediateFieldNumberField17
import Proofs.NumberField.NumberFieldFinrankLinearMapLe2

set_option autoImplicit false
namespace aux_sym_4033.aux_sym_7037

theorem aux_lem_25751 : numberFieldFinrankAlgHomDef_4 → numberFieldFinrankExpDef_2 := by
  intro sh K _ _ B hB
  obtain ⟨m, h1, h2⟩ := aux_sym_3454.aux_sym_373 hB (Module.finrank_pos (R := ℚ) (M := K))
  obtain ⟨T, h3, h4⟩ := aux_sym_3454.aux_sym_4293 K (Real.exp B) m (Real.one_le_exp (zero_le_one.trans hB)) h1 {x | Height.logHeight₁ x ≤ B}
    fun x hx => by
      obtain ⟨⟨b, aux_sym_3389, aux_sym_8407, aux_sym_6691⟩, c⟩ := (sh K x).1
      have e : Real.exp (Height.logHeight₁ x) ≤ Real.exp B := Real.exp_le_exp.2 hx
      exact ⟨⟨b, aux_sym_3389, aux_sym_8407.trans e, aux_sym_6691⟩, fun ι => (c ι).trans e⟩
  exact ⟨T, (Nat.cast_le.2 h3).trans h2, h4⟩

end aux_sym_4033.aux_sym_7037
