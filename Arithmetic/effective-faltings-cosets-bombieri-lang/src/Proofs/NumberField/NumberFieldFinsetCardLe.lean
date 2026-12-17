module
public import Proofs.NumberField.NumberFieldMvpolyPoly86

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open NumberField IsDedekindDomain

open scoped Classical in
private theorem i_union_sum_le_of_number_field_lem {F ι : Type} [Field F] [NumberField F] (Y : Finset ι)
    (f : ι → Finset (HeightOneSpectrum (𝓞 F))) :
    aux_decl_841 (Y.biUnion f) ≤ ∑ y ∈ Y, aux_decl_841 (f y) := by
  classical
  induction Y using Finset.induction_on with
  | empty => simp [aux_decl_841]
  | insert a Y ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (le_of_finset_lem_10 _ _).trans (add_le_add le_rfl ih)

theorem aux_lem_33158 : numberFieldFinsetCardDef_2 := by
  classical
  intro F _ _ Y b hY
  refine ⟨Y.biUnion finsetDef_122, ?_, fun v aux_sym_6589 y hy hy0 ↦ ?_⟩
  · calc aux_decl_841 (Y.biUnion finsetDef_122)
        ≤ ∑ y ∈ Y, aux_decl_841 (finsetDef_122 y) := i_union_sum_le_of_number_field_lem Y finsetDef_122
      _ ≤ ∑ _y ∈ Y, 2 * b :=
        Finset.sum_le_sum fun y hy ↦ (aux_sym_8866 y).trans (by linarith [hY y hy])
      _ = 2 * Y.card * b := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  · by_contra h
    exact aux_sym_6589 (Finset.mem_biUnion.mpr ⟨y, hy, (aux_iff_lem_416 hy0).mpr h⟩)

end AuxNs3019.AuxNs1893
