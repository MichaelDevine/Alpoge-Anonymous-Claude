module
public import Proofs.Galois.GaloisNumberFieldMatrixDefs2
public import Proofs.Galois.GaloisNumberFieldMatrixEq20

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NumberField
namespace aux_sym_9833.Field
open aux_sym_4249

theorem Ext.aux_eq_lem_10308 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (A : aux_sym_279) (deg : AuxNs273 A)
    (aux_sym_8186 : deg.aux_decl_646 2000) (exact : auxDef_3585 A) (frob : matrixDef_145 A) (input : galoisNumberFieldMatrixDef_2) :
    ∃ h : Ext L, h.A = A ∧ HEq h.deg deg := by
  classical
  let ω : Module.Basis (Fin (Module.finrank ℚ L)) ℤ (𝓞 L) :=
    Module.finBasisOfFinrankEq ℤ (𝓞 L) (NumberField.RingOfIntegers.rank L)
  obtain ⟨b, hb, aux_sym_6979, hwe, hwx, hd, aux_sym_9897, h_step_23599⟩ := input L A ω
  refine ⟨
    { D := Fin (Module.finrank ℚ L)
      ω := ω
      b := b
      b_eq := hb
      A := A
      deg := deg
      aux_sym_8186 := aux_sym_8186
      exact := exact
      frob := frob
      W := aux_sym_6979.W
      dense := fun κ _ S ε hε => hd S ε hε
      e := aux_sym_6979.e
      e_inj := aux_sym_6979.e_inj
      card_fld_10 := aux_sym_6979.card_fld_10
      e_map := aux_sym_6979.e_map
      matrix_fld_15 := aux_sym_6979.matrix_fld_15
      fld_320 := aux_sym_6979.fld_320
      aux_sym_10225 := aux_sym_6979.aux_sym_10225
      ext := aux_sym_6979.ext
      aux_sym_2495 := aux_sym_6979.aux_sym_2495
      fld_1952 := aux_sym_6979.fld_1952
      aux_sym_10175 := fun S hS => hwe S hS
      aux_sym_11001 := fun U hU => hwx U hU
      aux_sym_7594 := fun σ κ _ S => by
        letI := Classical.decEq κ
        exact (aux_sym_6979.matrix_eq_of_number_field_alg_hom_lem σ S).choose
      alg_hom_fld_7 := by
        intro σ κ _ inst S
        obtain rfl : inst = Classical.decEq κ := Subsingleton.elim _ _
        exact (aux_sym_6979.matrix_eq_of_number_field_alg_hom_lem σ S).choose_spec
      scalar := by
        intro ℓ κ _ _ S a ha
        exact aux_sym_9897 ℓ S a ha
      aux_sym_510 := by
        intro P hP ι g κ _ _ S
        exact (h_step_23599 P hP ι).1 g S
      aux_sym_1430 := by
        intro P hP ι κ κ' _ _ _ _ S S'
        exact (h_step_23599 P hP ι).2.1 S S'
      aux_sym_8319 := by
        intro P hP ι κ κ' _ _ _ _ t S
        exact (h_step_23599 P hP ι).2.2.1 t S
      fld_80 := by
        intro P hP ι U
        exact (h_step_23599 P hP ι).2.2.2 U }, rfl, HEq.rfl⟩

end aux_sym_9833.Field
