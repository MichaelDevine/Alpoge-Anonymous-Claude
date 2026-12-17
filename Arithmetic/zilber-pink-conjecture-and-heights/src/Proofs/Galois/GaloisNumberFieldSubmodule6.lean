module
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Measure.MeasurePolyMatrixEq22
public import Proofs.Measure.MeasurePolyMatrixMono2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field
open aux_sym_4249
namespace GaloisNumberFieldNs10
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem aux_lem_16996 {k : ℕ} (E : h.AuxNs4061 k) {x : L} (hp : E.aux_sym_10349 (x, 1)) (j : ℕ) :
    E.aux_decl_973 (j + 1) ⊓ (⊥ : h.W.M.Sub Unit).aux_sym_254 (aux_sym_10033.aux_sym_8762 (x, (1 : L)) (j + 1)) =
      (E.aux_decl_973 j).map (aux_sym_10033.auxDef_4167 (1 : L) (-x) j) := by
  have hp0 : ((x, (1 : L)) : L × L) ≠ 0 := by
    intro h0
    exact one_ne_zero (congrArg Prod.snd h0)
  have aux_sym_5181 := aux_sym_10033.aux_eq_lem_10214 (M := h.W.M) hp0 j
  have aux_sym_5603 : E.aux_sym_10349 (-x, -(1 : L)) := by
    refine ⟨fun h0 => one_ne_zero (neg_eq_zero.mp (congrArg Prod.snd h0)), fun v => ?_⟩
    have := hp.2 v
    simp only [aux_sym_10033.AuxStruct29.aux_sym_378, mul_neg, mul_one] at this ⊢
    rw [← neg_add]
    exact neg_ne_zero.mpr this
  have h_step_50760 := E.toAuxStruct29.aux_eq_lem_15587 (α := (1 : L)) (β := -x) (by simpa using aux_sym_5603) j
  rw [aux_sym_5181, ← h_step_50760]
  apply Subtype.ext
  change (E.aux_decl_973 (j + 1)).1 ⊓ Submodule.map _ ⊤ =
    Submodule.map _ (Submodule.comap _ (E.aux_decl_973 (j + 1)).1)
  rw [Submodule.map_comap_eq, Submodule.map_top, inf_comm]

end GaloisNumberFieldNs10
end aux_sym_9833.Field
