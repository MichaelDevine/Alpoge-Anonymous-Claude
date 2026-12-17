module
public import Proofs.Measure.MeasureIntegrableGalois3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256
namespace AuxNs6195
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem aux_lem_29929 {k : ℕ} (E : h.AuxNs4061 k) {p : L × L} (hp : E.aux_sym_10349 p) : h.AuxNs1526 (E.aux_sym_347 p) := by
  refine ⟨?_, fun a => ?_⟩
  · refine Set.Finite.subset (((Set.finite_Iic (2 * E.aux_sym_5734)).image
      (fun e => (E.aux_decl_973 e).map (aux_sym_10033.aux_sym_8762 p e))).union (Set.finite_singleton ⊤)) ?_
    rintro _ ⟨a, rfl⟩
    rw [aux_sym_10033.AuxStruct29.aux_eq_lem_9223 E.toAuxStruct29 hp]
    by_cases he : E.aux_sym_204 a ≤ 2 * E.aux_sym_5734
    · exact Or.inl ⟨E.aux_sym_204 a, he, rfl⟩
    · exact Or.inr (aux_sym_10033.AuxStruct29.aux_eq_lem_4543 E.toAuxStruct29 hp (by omega))
  · rw [aux_sym_10033.AuxStruct29.aux_eq_lem_9223 E.toAuxStruct29 hp]
    exact AuxStruct26.AuxNs457.map _ (aux_sym_10033.AuxStruct29.aux_lem_23312 E.toAuxStruct29 (fun v b => (E.fin v).2 b) 0 (E.aux_sym_204 a)).2

end AuxNs6195
end aux_sym_9833.Field
