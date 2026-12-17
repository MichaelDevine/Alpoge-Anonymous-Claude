import Mathlib
import Proofs.Matrix.MatrixDetRingHom46
import Proofs.Norm.NormLe3

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs5718.AuxStruct4
open Polynomial

theorem of_complex_lem_659 {R R' : ℕ} (l : R ≤ R') {z : ℂ} (h : aux_sym_1701 R z) : aux_sym_1701 R' z := by
  obtain ⟨P, p0, d, c, e⟩ := h
  exact ⟨P, p0, d.trans l, fun i => (c i).trans (by exact_mod_cast l), e⟩

theorem aux_le_lem_2287 (R : ℕ) : A 1 R ≤ A 9 R := by
  have h : id ≤ ack 6 := fun x => (lt_ack_right 6 x).le
  have := Function.id_le_iterate_of_id_le h 8 (A 1 R)
  simpa [A, ← Function.iterate_add_apply] using this

theorem aux_lem_31725 : auxDef_11241 := by
  intro R a b hR ha hb
  obtain ⟨-, -, ζ, hζ, -, -, hq, -⟩ := aux_sym_4729.K.AuxNs366.aux_sym_4696 R {a, b} hR (by
    rintro z (rfl | rfl)
    · exact ha
    · simpa using hb)
  refine ⟨ζ, of_complex_lem_659 (aux_le_lem_2287 R) hζ, fun σ hσ => ?_⟩
  have fix : ∀ z ∈ ({a, b} : Set ℂ), σ z = z := fun z m => by
    obtain ⟨q, -, -, e⟩ := hq z m
    rw [← e, aux_sym_6671.AuxNs5964.aux_sym_5461 σ ζ q, hσ]
  exact ⟨fix a (by simp), fix b (by simp)⟩

end aux_sym_4729.AuxNs5718.AuxStruct4
