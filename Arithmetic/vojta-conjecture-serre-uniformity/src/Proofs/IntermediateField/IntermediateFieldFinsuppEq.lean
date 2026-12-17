module
public import Proofs.IntermediateField.IntermediateFieldFinrank

@[expose] public section

noncomputable section

open aux_sym_6463.V IntermediateField
open scoped WithZero

namespace AuxNs4718

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

theorem aux_eq_lem_5940 {D : aux_sym_4569 k F} (hD : 2 * (aux_sym_2928 k F : ℤ) + 1 ≤ D.degree) (P Q : aux_sym_360 k F) :
    (aux_sym_284 (D - aux_sym_283 P - aux_sym_283 Q) : ℤ) = aux_sym_284 D - 2 := by
  obtain ⟨ω, W, hW⟩ := linear_map_lem_14 (k := k) (F := F)
  have hC := hW.aux_decl_273
  have h_step_16 := hC.aux_sym_377.1
  have key : ∀ E : aux_sym_4569 k F, 2 * (aux_sym_2928 k F : ℤ) - 2 < E.degree →
      (aux_sym_284 E : ℤ) + aux_sym_2928 k F = E.degree + 1 := fun E hE => by
    have h := hC E
    have : aux_sym_284 (W - E) = 0 := by
      rw [aux_sym_284, aux_eq_lem_15831 (by rw [map_sub]; omega), finrank_bot]
    rw [this] at h
    simpa using h
  have hP : (aux_sym_283 P : aux_sym_4569 k F).degree = 1 := Finsupp.degree_single P 1
  have hQ : (aux_sym_283 Q : aux_sym_4569 k F).degree = 1 := Finsupp.degree_single Q 1
  have a := key D (by omega)
  have b := key (D - aux_sym_283 P - aux_sym_283 Q) (by rw [map_sub, map_sub]; omega)
  rw [map_sub, map_sub] at b
  omega

end AuxNs4718
