import Proofs.NumberField.NumberFieldMatrixDet2
import Proofs.Matrix.MatrixDetFinrankEq3
set_option autoImplicit false

namespace aux_sym_3085.P
theorem aux_sym_3986 : aux_sym_3085.auxDef_11769 := by
  intro v r r' A A' S T l l' α α' d d' t aux_sym_7933 h h' α0 b
  have n : ∀ (B : Matrix (Fin r) (Fin r) Q) i j, v (B i j) ≤ aux_sym_225 v (B i) := fun B i j => le_ciSup (f := fun j => v (B i j)) (Finite.bddAbove_range _) j
  by_cases u : IsNonarchimedean v
  · exact AuxNs5436.aux_decl_21 v (w := fun _ => 1) (fun _ => zero_le_one) (AuxNs5436.aux_sym_2268 v u) (fun _ => by rw [wt, if_pos u, one_pow, mul_one]) (n A) (n A') d d' t aux_sym_7933 h h' α0 b
  · exact AuxNs5436.aux_decl_21 v (w := fun m => m) (fun _ => Nat.cast_nonneg _) (AuxNs5436.aux_decl_340 v) (fun q => by
      rw [wt, if_neg u]
      exact_mod_cast AuxNs5436.aux_sym_373 q) (n A) (n A') d d' t aux_sym_7933 h h' α0 b
end aux_sym_3085.P
