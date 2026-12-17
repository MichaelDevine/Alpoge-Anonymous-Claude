module
public import Proofs.Measure.MeasureGaloisNumberField26
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasureZmodFinsetIff2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs6805
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_20466 (E : AuxNs3964 L) {ι : Type} [Fintype ι] [DecidableEq ι] (q : Option ι → ℕ)
    [∀ z, NeZero (q z)] (X : ∀ z : ι, aux_sym_1797 → aux_sym_8728 E.w.D (q (some z))) (hX : E.auxDef_4480 X) :
    ∃ X' : ∀ z, aux_sym_1797 → aux_sym_8728 E.w.D (q z), E.auxDef_4480 X' ∧ ∀ z, X' (some z) = X z := by
  have aux_sym_5944 : Loc (fun o (z : ι) => X z o) := hX.1
  obtain ⟨W, hW, aux_sym_1113⟩ := aux_lem_9289 (aux_sym_8728 E.w.D (q none)) aux_sym_5944
  have h_step_16059 : AuxNs2909 (aux_sym_352 W (fun o (z : ι) => X z o)) := aux_sym_3104.2 ⟨hW, hX, aux_sym_1113⟩
  have h := aux_sym_1069.aux_lem_17925 h_step_16059 (Equiv.piOptionEquivProd (β := fun z => aux_sym_8728 E.w.D (q z))).symm
  exact ⟨fun z o => (Equiv.piOptionEquivProd (β := fun z => aux_sym_8728 E.w.D (q z))).symm (W o, fun z => X z o) z,
    h, fun z => rfl⟩

theorem aux_ne_lem_201 (E : AuxNs3964 L) {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℕ) [∀ z, NeZero (q z)]
    (X : ∀ z, aux_sym_1797 → aux_sym_8728 E.w.D (q z)) (hX : E.auxDef_4480 X) (x : ι) :
    E.auxDef_4480 (fun z : {z // z ≠ x} => X z.1) := by
  have h := aux_sym_1069.aux_lem_17925 hX (Equiv.piEquivPiSubtypeProd (fun z => z ≠ x) (fun z => aux_sym_8728 E.w.D (q z)))
  exact aux_sym_1069.aux_sym_9113 (E := fun o (z : {z // z ≠ x}) => X z.1 o)
    (E' := fun o (z : {z // ¬ z ≠ x}) => X z.1 o) h

theorem aux_lem_30892 (E : AuxNs3964 L) {ι : Type} [Fintype ι] [DecidableEq ι] [IsEmpty ι] (q : ι → ℕ)
    [∀ z, NeZero (q z)] (X : ∀ z, aux_sym_1797 → aux_sym_8728 E.w.D (q z)) : E.auxDef_4480 X := by
  refine ⟨⟨∅, fun _ _ _ => funext fun i => isEmptyElim i⟩, fun c => ?_⟩
  have hc : ∀ ω : aux_sym_1797, (fun i => X i ω) = c := fun ω => funext fun i => isEmptyElim i
  simp [aux_sym_297, hc]

end aux_sym_10207.AuxNs3964.AuxNs6805

end
