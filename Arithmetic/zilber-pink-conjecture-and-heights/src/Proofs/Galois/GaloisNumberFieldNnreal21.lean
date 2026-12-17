module
public import Proofs.Galois.GaloisNumberFieldAlgHomEq29

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs2043
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem of_finset_lem_203 (I : Finset aux_sym_247) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ)
    (hS : AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 h.W.F I) κ S) :
    AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 h.A.F I) (κ × h.D) (h.e κ S) := by
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, hxI, rfl⟩ := hU
    rw [h.fld_1952 x a hx, h.aux_sym_2495]
    exact AuxStruct26.AuxNs457.aux_decl_151 fun _ => AuxStruct26.AuxNs457.gen ⟨x, a, hx, hxI, rfl⟩
  | bot ι => rw [map_bot]; exact AuxStruct26.AuxNs457.bot _
  | inf _ _ h_step_34693 h_step_53008 => rw [map_inf]; exact AuxStruct26.AuxNs457.inf h_step_34693 h_step_53008
  | sup _ _ h_step_34693 h_step_53008 => rw [map_sup]; exact AuxStruct26.AuxNs457.sup h_step_34693 h_step_53008
  | map t _ ih => rw [h.e_map]; exact AuxStruct26.AuxNs457.map _ ih
  | comap t _ ih => rw [h.matrix_fld_15]; exact AuxStruct26.AuxNs457.comap _ ih

end aux_sym_9833.Field.AuxNs2043
