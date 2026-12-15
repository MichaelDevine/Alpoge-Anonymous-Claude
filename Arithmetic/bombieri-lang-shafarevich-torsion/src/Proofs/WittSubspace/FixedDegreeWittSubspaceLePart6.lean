import Proofs.WittSubspace.FixedDegreeDefsCoreArithmetic724

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Matrix

namespace WittSubspaceNs758

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {s : ℕ}

theorem witt_subspace_le_of_inf_place_matrix_lem_2 (V : Matrix ι (Fin s) F) (a : Fin s → F) (w : InfinitePlace F) (l : ι) :
    w ((V *ᵥ a) l) ≤ infPlaceFinPlaceMatrixDef V a :=
  (le_ciSup (f := fun l => w ((V *ᵥ a) l)) (Set.finite_range _).bddAbove l).trans
    (le_ciSup (f := fun w : InfinitePlace F => ⨆ l, w ((V *ᵥ a) l))
      (Set.finite_range _).bddAbove w)

theorem witt_subspace_lt_of_matrix_inj_lem (V : Matrix ι (Fin s) F) (a : Fin s → F) (hV : Function.Injective V.mulVec)
    (ha : a ≠ 0) : 0 < infPlaceFinPlaceMatrixDef V a := by
  have polynomial_rings_le_lem_1622 : V *ᵥ a ≠ 0 := fun h => ha (hV (by rw [h, Matrix.mulVec_zero]))
  obtain ⟨l, hl⟩ := Function.ne_iff.mp polynomial_rings_le_lem_1622
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  exact (w.pos_iff.mpr hl).trans_le (witt_subspace_le_of_inf_place_matrix_lem_2 V a w l)

end WittSubspaceNs758

theorem witt_subspace_eq_lem_1282 : WittSubspaceNs758 := fun _ _ _ _ _ _ _ V a =>
  ⟨WittSubspaceNs758.witt_subspace_le_of_inf_place_matrix_lem_2 V a, WittSubspaceNs758.witt_subspace_lt_of_matrix_inj_lem V a⟩

end Arithmetic2.FixedDegree
