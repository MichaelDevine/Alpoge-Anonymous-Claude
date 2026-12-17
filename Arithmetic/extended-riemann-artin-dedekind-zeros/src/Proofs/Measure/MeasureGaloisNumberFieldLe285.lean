module
public import Proofs.Measure.MeasureGaloisNumberField141
public import Proofs.Galois.GaloisNumberFieldNnrealEq5

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace aux_sym_10207.AuxNs214.aux_sym_7961.AuxNs5629

open aux_sym_4249 aux_sym_9833 aux_sym_9833.Field aux_sym_10020
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem finset_sum_le_lem_45 {k : ℕ} (z : Fin k → h.W.M.F) (b : ℕ) :
    (aux_sym_3844.aux_sym_6360 (aux_decl_228 h (nnrealDef_59 h z (2 * b)) (2 * b)) -
        aux_sym_3844.aux_sym_6360 (aux_decl_228 h (nnrealDef_59 h z (2 * b)) (2 * b) ⊓ aux_decl_228 h (nnrealDef_59 h z b) (2 * b))) +
      (aux_sym_3844.aux_sym_6360 (aux_decl_228 h (nnrealDef_59 h z b) (2 * b)) -
        aux_sym_3844.aux_sym_6360 (aux_decl_228 h (nnrealDef_59 h z (2 * b)) (2 * b) ⊓ aux_decl_228 h (nnrealDef_59 h z b) (2 * b))) ≤
      ∑ v, ∑ a ∈ Finset.Ioc b (2 * b),
        (aux_sym_3844.aux_sym_6360 ((z v).step (a : ℝ)) + 1 - aux_sym_3844.aux_sym_6360 ((z v).step (1 - (a : ℝ)))) := by
  apply le_of_eq
  rw [show aux_decl_228 h (nnrealDef_59 h z (2 * b)) (2 * b) ⊓ aux_decl_228 h (nnrealDef_59 h z b) (2 * b) =
      aux_sym_10033.aux_sym_3244 (fun p : Fin k × Fin (2 * (2 * b)) =>
        ((z p.1).aux_decl_133 ((2 * b : ℕ) : ℝ≥0)).step (((2 * b : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ)) ⊓
          ((z p.1).aux_decl_133 (b : ℝ≥0)).step (((2 * b : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ))) from aux_sym_10033.aux_eq_lem_2707 _ _]
  simp only [aux_decl_228, nnrealDef_59, aux_sym_10033.sum_eq_lem_866]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun v _ => nnreal_finset_mem_lem_3 h (z v) b

end aux_sym_10207.AuxNs214.aux_sym_7961.AuxNs5629
