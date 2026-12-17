module

public import Proofs.Measure.MeasureGaloisNumberFieldExists15

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs3204
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : AuxNs3964 L} (F : E.AuxNs6642)

def finsetDef_124 : E.w.W.M.F := aux_sym_4518 Finset.univ fun k => E.ℛ.aux_sym_3555 F.s F.q₁ (F.aux_sym_2741 k)

def aux_sym_9758 (j : Fin F.M) : aux_sym_1797 → aux_sym_8728 E.w.D F.q := E.aux_sym_10502 F.X (F.aux_sym_2741 j)

def auxDef_1587 (X₀ : aux_sym_1797 → aux_sym_8728 E.w.D F.q) : E.w.W.M.F := E.ℛ.aux_sym_3555 F.y F.q X₀ ⊞₂ F.aux_sym_7479

def auxDef_3906 (X₀ : aux_sym_1797 → aux_sym_8728 E.w.D F.q) : E.w.W.M.F :=
  (E.ℛ.aux_sym_3555 F.aux_sym_5344 F.q X₀ ⊞₂ finsetDef_124 F) ⊞₂ E.ℛ.aux_sym_3555 F.c F.q X₀



end aux_sym_10207.AuxNs3964.AuxNs3204

end
