module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly41
public import Proofs.Scheme.SchemeSheafNumberField2
public import Proofs.NumberField.NumberFieldPlaceNorm

@[expose] public section

namespace aux_sym_5167.AuxNs416

theorem aux_lem_27517 : AuxNs1281 := by
  intro hL k _ _ V D l hl F _ _ _ P hP
  obtain ⟨U, f, s, t, hxU, hf, -, hb⟩ := hl P.pt
  obtain ⟨N, hN⟩ := AuxNs1281.norm_le_of_number_field_lem_7 fun j => P.aux_sym_42 (t j)
  obtain ⟨N', hN'⟩ := hb N
  have hD : AuxNs4790.AuxNs5534 P.pt (D.eqn P.pt) := not_not.1 hP
  have hu : AuxNs4790.AuxNs5534 P.pt f := by
    simpa [div_mul_cancel₀ _ (D.aux_ne_zero_lem_859 P.pt)] using (hf P.pt hxU).mul hD
  have aux_sym_6589 : P.aux_sym_42 f ≠ 0 := P.aux_sym_6882.2 hu
  have h_step_38428 : ((N' : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 N'.ne_zero
  refine (((hL F).2.2.1 _ aux_sym_6589).1.union ((hL F).2.2.1 _ h_step_38428).1).subset fun w hw => ?_
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
  have hB : w.bound N' = 1 := by simp [aux_sym_9762.bound, hc.2]
  have h := hN' F P w hxU hP fun j => hN w j
  rw [hB, Real.log_one, hc.1, Real.log_one, add_zero] at h
  exact hw (abs_nonpos_iff.1 h)

end aux_sym_5167.AuxNs416
