import Proofs.Galois.GaloisIntermediateFieldNumberField58
import Proofs.Galois.GaloisNumberFieldMatrix41

set_option autoImplicit false
namespace aux_sym_6671.E7.aux_sym_9640
open aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2639

theorem aux_lem_14916 (lv : F.aux_sym_3085) (c2 : F.aux_sym_2246) (m0 : aux_sym_67) (aux_sym_8421 : aux_sym_3388) : auxDef_8059 := by
  intro D C k y M h p
  obtain ⟨k₂, f, e⟩ := R.aux_sym_10587 lv c2 m0 aux_sym_8421 h (M := 3 * M) (by omega) ⟨M, rfl⟩
  haveI := h.2.1
  have a : k ≤ k ⊔ k₂ := le_sup_left
  have b : k₂ ≤ k ⊔ k₂ := le_sup_right
  refine ⟨k ⊔ k₂, a, ⟨h.1, inferInstance, a h.2.2.1, fun i j => a (h.2.2.2 i j)⟩, ?_⟩
  rintro u ⟨σ, s, m⟩
  exact aux_lem_30736 ((C.wf _ _ _ _ m).2.2.2.1 M (3 * M) (by omega) ⟨3, mul_comm _ _⟩)
    (aux_sym_9260 ⟨3, mul_comm _ _⟩ (e σ (R.aux_iff_lem_440.2 fun x hx => s x (b hx)) u m))

end aux_sym_6671.E7.aux_sym_9640
