module
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureDistNnreal

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1923

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200

theorem aux_le_lem_9314 (β : ℝ) (r : ℕ) (l : Fin (aux_sym_637 β r + 1)) : nnrealDef_89 β r l ≤ 1 := by
  unfold nnrealDef_89
  refine div_le_one_of_le₀ ?_ (by positivity)
  unfold aux_sym_3513
  exact_mod_cast (show aux_sym_637 β r - (l : ℕ) + r ≤ aux_sym_637 β r + 2 * r by omega)

theorem aux_lem_26590 {w : aux_sym_9833.AuxNs1686} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {q : ℕ} [NeZero q]
    {y : AuxStruct302 w (aux_sym_5838.Box fun _ : Φ × Fin (r + 1) => q)} {S Λ e : ℝ} (hΛ : 0 ≤ Λ) (he : 0 ≤ e)
    (h : AuxNs462 y S Λ e) :
    AuxNs462 (aux_decl_291 (β := β) y) S ((aux_sym_637 β r + 1) * Λ) ((aux_sym_637 β r + 1) * e) := by
  have hl : ∀ l : Fin (aux_sym_637 β r + 1), AuxNs462 (AuxStruct302.smul (nnrealDef_89 β r l) y) S Λ e := fun l => by
    have ht : ((nnrealDef_89 β r l : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast aux_le_lem_9314 β r l
    exact aux_lem_4921 (of_nnreal_lem_76 _ h) (mul_le_of_le_one_left hΛ ht) (mul_le_of_le_one_left he ht)
  have hp := aux_lem_9926 hl
  push_cast at hp
  exact aux_lem_29905 _ hp

end aux_sym_10207.AuxNs200.AuxNs1923
