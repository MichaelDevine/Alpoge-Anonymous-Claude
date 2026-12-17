import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

namespace aux_sym_5167.AuxNs5216.AuxNs3137

open Polynomial

private theorem alg_hom_aeval_eq_of_poly_lem_23 {E L : Type} [Field E] [IsAlgClosed E] [Field L]
    [Algebra E L] (p : E[X]) (t : L) :
    aeval t p = algebraMap E L p.leadingCoeff * (p.roots.map fun a => t - algebraMap E L a).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.splits p).natDegree_eq_card_roots.symm]
  simp [map_multiset_prod, Multiset.map_map]

theorem aux_lem_6728 (E L : Type) [Field E] [IsAlgClosed E] [Field L] [Algebra E L] (t z : L)
    (hz : z ∈ IntermediateField.adjoin E {t}) (h_step_18726 : z ≠ 0) :
    ∃ (c : E) (P Q : Multiset E), c ≠ 0 ∧
      z = algebraMap E L c * (P.map fun a => t - algebraMap E L a).prod /
        (Q.map fun a => t - algebraMap E L a).prod := by
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := E) z).1 hz
  have hp : p ≠ 0 := by rintro rfl; simp at h_step_18726
  have hq : q ≠ 0 := by rintro rfl; simp at h_step_18726
  refine ⟨p.leadingCoeff / q.leadingCoeff, p.roots, q.roots,
    div_ne_zero (leadingCoeff_ne_zero.2 hp) (leadingCoeff_ne_zero.2 hq), ?_⟩
  rw [alg_hom_aeval_eq_of_poly_lem_23, alg_hom_aeval_eq_of_poly_lem_23, map_div₀]
  ring

end aux_sym_5167.AuxNs5216.AuxNs3137
