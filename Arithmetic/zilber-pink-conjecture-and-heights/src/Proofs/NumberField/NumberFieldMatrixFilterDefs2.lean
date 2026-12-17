module
public import Proofs.NumberField.NumberFieldMatrixTendstoNeZero2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
open Filter Topology
namespace aux_sym_9833.Field
open aux_sym_4249

structure AuxNs6022 (L : Type) [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) (A : aux_sym_279) where
  M : aux_sym_3844.{0} L
  mass : M.aux_sym_127 = 1
  e : ∀ (κ : Type) [Fintype κ], BoundedLatticeHom (M.Sub κ) (A.M.Sub (κ × D))
  e_inj : ∀ (κ : Type) [Fintype κ], Function.Injective (e κ)
  card_fld_10 : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), aux_sym_3844.aux_sym_6360 (e κ S) = Fintype.card D * aux_sym_3844.aux_sym_6360 S
  e_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : M.Sub κ),
    e κ' (S.map t) = (e κ S).map (aux_decl_305 b t)
  matrix_fld_15 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : M.Sub κ'),
    e κ (S.aux_sym_254 t) = (e κ' S).aux_sym_254 (aux_decl_305 b t)
  aux_sym_10776 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : M.Sub κ), AuxNs99 b A (e κ S)
  fld_320 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)), AuxNs99 b A S → ∃ S', e κ S' = S

theorem AuxNs6022.aux_nonempty_lem (L : Type) [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) (A : aux_sym_279) : Nonempty (AuxNs6022 L b A) := by
  exact ⟨⟨AuxNs3450.auxDef_3507 b A, AuxNs3450.aux_eq_lem_2475,
    fun κ _ => AuxNs3450.auxDef_4603 κ, fun _ _ => AuxNs3450.aux_injective_lem_333,
    fun S => AuxNs3450.card_eq_lem_21 S, fun t S => AuxNs3450.eq_of_matrix_lem_148 t S,
    fun t S => AuxNs3450.eq_of_matrix_lem_808 t S, fun S => AuxNs3450.aux_lem_9278 S,
    fun S h => ⟨AuxNs3450.submoduleDef_117 S h, AuxNs3450.aux_eq_lem_16073 S h⟩⟩⟩

end aux_sym_9833.Field
