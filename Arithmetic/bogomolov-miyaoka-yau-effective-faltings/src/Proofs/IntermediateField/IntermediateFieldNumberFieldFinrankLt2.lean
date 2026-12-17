import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation29
import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHomMem3

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

theorem aux_lem_23551 (hp : AuxNs9.AuxNs1230) (Z : Finset aux_sym_7787) : ∃ (E : Type) (_ : Field E) (_ : NumberField E)
    (_ : Algebra E aux_sym_7787) (_ : Ext E), (0 : ℝ) < finrank ℚ E ∧ ∀ a ∈ Z, AuxStruct101 E a := by
  obtain ⟨E, _, _, _, -, h⟩ := (hp.plain ℚ).2.1 Z
  obtain ⟨T, -⟩ := hp.ext E
  exact ⟨E, _, inferInstance, _, T, by exact_mod_cast finrank_pos, h⟩

theorem log_le_lem_59 {κ : Type} [Fintype κ] (x : κ → ℝ) :
    Real.log (max 1 (⨆ t, x t)) ≤ ∑ t, Real.log (max 1 (x t)) := by
  have h0 (t) : 0 ≤ Real.log (max 1 (x t)) := Real.log_nonneg (le_max_left _ _)
  cases isEmpty_or_nonempty κ
  · simp
  · obtain ⟨t, ht⟩ := exists_eq_ciSup_of_finite (f := x)
    rw [← ht]
    exact Finset.single_le_sum (fun t _ => h0 t) (Finset.mem_univ t)

theorem finrank_log_eq_of_number_field_lem (hp : AuxNs9.AuxNs1230) {E : Type} [Field E] [NumberField E] [Algebra E aux_sym_7787] (T : Ext E) {c : aux_sym_7787}
    (hc : AuxStruct101 E c) : auxDef_241 T (fun v => Real.log (max 1 (v c))) ∧
      T.aux_sym_134 (fun v => Real.log (max 1 (v c))) = finrank ℚ E * ht ![c] := by
  simpa [auxDef_241] using (hp.sum E T (Fin 1) ![c] fun i => by simpa using hc).2

theorem aux_lem_10118 : auxDef_2368 := by
  intro hp aux_sym_6786 κ _ a h ha
  obtain ⟨E, _, _, _, T, hE, aux_sym_5944⟩ := aux_lem_23551 hp (Finset.univ.image a)
  have hi (t) : AuxStruct101 E (a t) := aux_sym_5944 _ (Finset.mem_image_of_mem a (Finset.mem_univ t))
  obtain ⟨-, s1, -, s2, -⟩ := aux_sym_6786 E T
  obtain ⟨a1, a2⟩ := (hp.sum E T κ a hi).2
  replace a1 : auxDef_241 T fun v => Real.log (max 1 (⨆ i, v (a i))) := a1
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := s2 κ _ fun t => (finrank_log_eq_of_number_field_lem hp T (hi t)).1
  have := (s1 _ _ a1 aux_sym_8407).2.2 0 (fun v => by simpa using log_le_lem_59 _) fun v => log_le_lem_59 _
  rw [a2, aux_sym_6691, mul_zero, add_zero, Finset.sum_congr rfl fun t _ => (finrank_log_eq_of_number_field_lem hp T (hi t)).2, ← Finset.mul_sum] at this
  refine (le_of_mul_le_mul_left this hE).trans ?_
  simpa using Finset.sum_le_card_nsmul Finset.univ _ h fun t _ => ha t

end aux_sym_5167.AuxNs6225.AuxStruct29
