import Proofs.Scheme.SchemeIntermediateFieldNumberField34

noncomputable section
namespace aux_sym_5167.AuxNs99.aux_sym_5586
open CategoryTheory AlgebraicGeometry Module IntermediateField KaehlerDifferential
open AuxNs2369 AuxNs2369.AuxNs409 AuxNs2369.aux_sym_126

namespace AuxNs5503
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {q : Spec (.of L) ⟶ X} {f g : X.functionField} {a b : L}

theorem mul (h : algHomDef_4 q f a) (h' : algHomDef_4 q g b) : algHomDef_4 q (f * g) (a * b) := aux_lem_4472 q h h'

theorem pow (h : algHomDef_4 q f a) (m : ℕ) : algHomDef_4 q (f ^ m) (a ^ m) := aux_lem_19803 q h m

theorem aux_decl_130 (h : algHomDef_4 q f a) (h' : a ≠ 0) : algHomDef_4 q f⁻¹ a⁻¹ := aux_lem_22401 q aux_sym_6007.fld_782 h h'

theorem aux_lem_392 (h : algHomDef_4 q f a) (h' : algHomDef_4 q g b) (e : f = g) : a = b :=
  aux_eq_lem_4184 q aux_sym_6007.fld_782 h (e ▸ h')

theorem aux_sym_208 (h : algHomDef_4 q f a) : f ∈ aux_sym_5398 (aux_sym_234 q) := aux_mem_lem_630 q h

theorem ex (h : f ∈ aux_sym_5398 (aux_sym_234 q)) : ∃ a, algHomDef_4 q f a := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨_, a, rfl, rfl⟩

theorem aux_iff_lem_6 (h : algHomDef_4 q f a) : a ≠ 0 ↔ AuxNs5534 (aux_sym_234 q) f := by
  obtain ⟨φ, hφ, h_step_1004⟩ := (aux_sym_6007.fld_782 X L q).1
  obtain ⟨m, rfl⟩ := (hφ _ _).1 h
  exact h_step_1004 _

theorem aux_sym_288 {n : ℕ} {s : Fin n → X.functionField} {u : X.functionField} (h : AuxNs564 (aux_sym_234 q) s u) :
    ∃ a : Fin n → L, (∀ i, algHomDef_4 q (u * s i) (a i)) ∧ ∃ i, a i ≠ 0 := by
  choose a ha using fun i => ex (h.1 i)
  obtain ⟨i, hi⟩ := h.2
  exact ⟨a, ha, i, (aux_iff_lem_6 (ha i)).2 hi⟩

end AuxNs5503
end aux_sym_5167.AuxNs99.aux_sym_5586
