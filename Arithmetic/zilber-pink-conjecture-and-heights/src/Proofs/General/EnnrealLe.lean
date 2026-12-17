module
public import Proofs.Polynomial.PolyMatrixEnnrealDefs
import Proofs.Matrix.MatrixSubmoduleLinearMapEqZero5

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace aux_sym_9833.Field.AuxNs4887
open aux_sym_4249

variable {T : aux_sym_223} {ι : Type} [Fintype ι]

theorem aux_le_lem_7560 {R B B' : T.Sub ι} (hR : R ∈ T.C ι) (hB : B ∈ T.C ι) (hB' : B' ∈ T.C ι)
    (h_step_45557 : B ≤ B') (hfin : T.rel (R ⊓ B') B ≠ ⊤) {s : ℝ} (hs : 0 ≤ s) :
    T.rel (R ⊓ B') (T.aux_sym_9569 s B') ≤ T.rel (R ⊓ B) (T.aux_sym_9569 s B) := by
  have h_step_30675 : R ⊓ B ∈ T.C ι := (T.C ι).inf_mem hR hB
  have h_step_37831 : R ⊓ B' ∈ T.C ι := (T.C ι).inf_mem hR hB'
  have h_step_55255 : T.aux_sym_9569 s B ≤ B := T.aux_sym_2354 s hs B hB
  have h_step_28961 : T.aux_sym_9569 s B' ≤ B' := T.aux_sym_2354 s hs B' hB'
  have h_step_40482 : T.aux_sym_9569 s B ≤ T.aux_sym_9569 s B' := (aux_sym_223.aux_sym_4375 s hB hB').2 h_step_45557
  have h_step_10213 : R ≤ T.aux_sym_9569 (-s) R := by
    have h := aux_sym_223.aux_sym_9837 (S := R) (show -s ≤ 0 by linarith) hR
    rwa [aux_sym_223.aux_eq_lem_845 hR] at h
  have hR' : T.aux_sym_9569 s (T.aux_sym_9569 (-s) R) = R := by
    rw [← aux_sym_223.aux_lem_19528 s (-s) hR, add_neg_cancel, aux_sym_223.aux_eq_lem_845 hR]
  have aux_sym_8077 : R ⊓ T.aux_sym_9569 s B' = T.aux_sym_9569 s (T.aux_sym_9569 (-s) R ⊓ B') := by
    rw [aux_sym_223.aux_eq_lem_5686 s (T.aux_sym_7336 _ R hR) hB', hR']
  have aux_sym_5336 : T.rel (R ⊓ B') (R ⊓ B) = T.rel (R ⊓ B') B := by
    rw [← T.fld_2898 (R ⊓ B') B, inf_assoc, inf_eq_right.2 h_step_45557]
  have aux_sym_5555 : T.rel (R ⊓ B) (R ⊓ T.aux_sym_9569 s B) = T.rel (R ⊓ B) (T.aux_sym_9569 s B) := by
    rw [← T.fld_2898 (R ⊓ B) (T.aux_sym_9569 s B), inf_assoc, inf_eq_right.2 h_step_55255]
  have aux_sym_3657 : T.rel (R ⊓ B') (R ⊓ T.aux_sym_9569 s B') = T.rel (R ⊓ B') (T.aux_sym_9569 s B') := by
    rw [← T.fld_2898 (R ⊓ B') (T.aux_sym_9569 s B'), inf_assoc, inf_eq_right.2 h_step_28961]
  have aux_sym_9236 : T.rel (R ⊓ T.aux_sym_9569 s B') (R ⊓ T.aux_sym_9569 s B) = T.rel (R ⊓ T.aux_sym_9569 s B') (T.aux_sym_9569 s B) := by
    rw [← T.fld_2898 (R ⊓ T.aux_sym_9569 s B') (T.aux_sym_9569 s B), inf_assoc, inf_eq_right.2 h_step_40482]
  have aux_sym_4183 : T.rel (R ⊓ B') B ≤ T.rel (R ⊓ T.aux_sym_9569 s B') (T.aux_sym_9569 s B) := by
    rw [aux_sym_8077, aux_sym_223.aux_eq_lem_9031 s ((T.C ι).inf_mem (T.aux_sym_7336 _ R hR) hB') hB]
    exact aux_sym_4249.AuxNs2399.aux_le_lem_5168 _ (inf_le_inf_right B' h_step_10213) B
  have h1 := T.rel_add (A := R ⊓ B') (B := R ⊓ B) (C := R ⊓ T.aux_sym_9569 s B)
    (inf_le_inf_left R h_step_55255) (inf_le_inf_left R h_step_45557)
  have h2 := T.rel_add (A := R ⊓ B') (B := R ⊓ T.aux_sym_9569 s B') (C := R ⊓ T.aux_sym_9569 s B)
    (inf_le_inf_left R h_step_40482) (inf_le_inf_left R h_step_28961)
  rw [aux_sym_5336, aux_sym_5555] at h1
  rw [aux_sym_3657, aux_sym_9236] at h2
  have key : T.rel (R ⊓ B') B + T.rel (R ⊓ B') (T.aux_sym_9569 s B') ≤
      T.rel (R ⊓ B') B + T.rel (R ⊓ B) (T.aux_sym_9569 s B) := by
    rw [← h1, h2, add_comm]
    gcongr
  exact ENNReal.le_of_add_le_add_left hfin key

end aux_sym_9833.Field.AuxNs4887
