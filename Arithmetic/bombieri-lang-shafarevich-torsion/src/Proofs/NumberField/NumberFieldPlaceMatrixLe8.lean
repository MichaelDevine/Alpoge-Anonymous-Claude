import Proofs.NumberField.NumberFieldPlaceMatrix15

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Matrix

namespace AuxNs4426

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {s : ℕ}

theorem le_of_place_matrix_lem_3 (V : Matrix ι (Fin s) F) (a : Fin s → F) (w : InfinitePlace F) (l : ι) :
    w ((V *ᵥ a) l) ≤ placeMatrixISupDef V a :=
  (le_ciSup (f := fun l => w ((V *ᵥ a) l)) (Set.finite_range _).bddAbove l).trans
    (le_ciSup (f := fun w : InfinitePlace F => ⨆ l, w ((V *ᵥ a) l))
      (Set.finite_range _).bddAbove w)

theorem lt_of_matrix_lem_3 (V : Matrix ι (Fin s) F) (a : Fin s → F) (hV : Function.Injective V.mulVec)
    (ha : a ≠ 0) : 0 < placeMatrixISupDef V a := by
  have aux_sym_9141 : V *ᵥ a ≠ 0 := fun h => ha (hV (by rw [h, Matrix.mulVec_zero]))
  obtain ⟨l, hl⟩ := Function.ne_iff.mp aux_sym_9141
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  exact (w.pos_iff.mpr hl).trans_le (le_of_place_matrix_lem_3 V a w l)

end AuxNs4426

theorem aux_lem_12372 : AuxNs4426 := fun _ _ _ _ _ _ _ V a =>
  ⟨AuxNs4426.le_of_place_matrix_lem_3 V a, AuxNs4426.lt_of_matrix_lem_3 V a⟩

end aux_sym_5167.AuxNs1036
