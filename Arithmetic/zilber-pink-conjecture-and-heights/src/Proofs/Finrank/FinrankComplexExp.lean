import Mathlib
import Proofs.IntermediateField.IntermediateFieldMatrixFinrank15
import Proofs.IntermediateField.IntermediateFieldMatrixDetDefs2

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs4685

theorem of_complex_lem_718 {R R' : ℕ} {x : ℂ} (h : aux_sym_1701 R x) (l : R ≤ R') : aux_sym_1701 R' x := by
  obtain ⟨P, p0, p1, p2, aux_sym_838⟩ := h
  exact ⟨P, p0, p1.trans l, fun i => (p2 i).trans (by exact_mod_cast l), aux_sym_838⟩

theorem aux_le_lem_9516 (R : ℕ) : A 1 R ≤ A 3 R := by
  show ack 6 R ≤ ack 6 (ack 6 (ack 6 R))
  exact ack_mono_right 6 ((lt_ack_right 6 R).le.trans (lt_ack_right 6 _).le)

theorem aux_lem_3405 : intermediateFieldFinrankComplexDef_5 := by
  intro R k z _ hf hr hz hH
  haveI := hf
  have l : (Module.finrank ℚ k : ℝ) ≤ Real.exp R :=
    (Nat.cast_le.2 hr).trans (by linarith [Real.add_one_le_exp (R : ℝ)])
  exact of_complex_lem_718 (aux_sym_6671.aux_sym_7303.P.aux_decl_274 (aux_sym_6671.aux_sym_7303.P.aux_sym_377 hH hz l) le_rfl) (aux_le_lem_9516 R)

end aux_sym_4729.AuxNs4685
