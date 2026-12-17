import Proofs.Complex.PrimeComplex2
import Proofs.General.AuxLeLemmas198
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyMem8

set_option autoImplicit false
namespace aux_sym_4729.AuxNs4961
open aux_sym_6671
variable {D : AuxStruct54} {R j k : ℕ} {z : ℂ}
theorem aux_decl_311 {P : ℕ → Prop} (h : ∃ c ≤ A j (A k R), P c) {i : ℕ} (e : j + k ≤ i := by decide) : ∃ c ≤ A i R, P c :=
  h.imp fun _ h => ⟨up (h.1.trans_eq aux_eq_lem_6854) e, h.2⟩
theorem aux_sym_4565 {P : ℕ → Prop} (h : ∃ c ≤ A j R, P c) (e : j ≤ k := by decide) : ∃ c ≤ A k R, P c := h.imp fun _ h => ⟨up h.1 e, h.2⟩
theorem aux_sym_7933 {P : ℕ → Prop} (h : ∃ c ≤ R, P c) : ∃ c ≤ A k R, P c := h.imp fun _ h => ⟨aux_sym_151 h.1, h.2⟩
theorem aux_sym_7446 {R' : ℕ} (h : aux_sym_1701 R z) (e : R ≤ R') : aux_sym_1701 R' z :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans e, fun i => (h.2.2.1 i).trans (by exact_mod_cast e), h.2.2.2⟩
theorem det_le_lem_20 (B : aux_sym_6058 R) (h : aux_sym_1601 D R) : (aux_sym_9261 D.L ℤ).det.natAbs ≤ A 6 R := (det_le_lem_21 h.2).trans
  (aux_sym_255 B (aux_sym_3081 B (aux_sym_151 h.1)) (aux_sym_9569 B (aux_sym_255 B (aux_sym_151 h.1) (aux_sym_255 B (aux_sym_151 h.1) (aux_sym_255 B (aux_sym_151 le_rfl) (aux_sym_151 le_rfl)))) (aux_sym_151 h.1)))
end aux_sym_4729.AuxNs4961
