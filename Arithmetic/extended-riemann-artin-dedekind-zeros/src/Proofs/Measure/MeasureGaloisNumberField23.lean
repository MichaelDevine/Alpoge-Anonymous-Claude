module

public import Proofs.Measure.MeasureGaloisNumberField210

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs6460
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : AuxNs3964 L}

def finsetDef_164 (F : E.AuxNs1635) : E.w.W.M.F :=
  aux_sym_4518 Finset.univ fun j : Fin F.S.r => (F.σ j).toNNReal • aux_sym_9505 E.w.W fun ω => (F.X.δ j ω, F.X.H j ω)

def finsetDef_405 (F : E.AuxNs1635) {m : ℕ} (C : aux_sym_1797 → Fin m) : E.w.W.M.F :=
  (aux_sym_4518 Finset.univ fun j : Fin F.S.r => (F.σ 0 - F.σ j).toNNReal • aux_sym_9505 E.w.W (F.X.H j)) ⊞₂
    (F.σ 0).toNNReal • aux_sym_9505 E.w.W C

def auxDef_2059 (F : E.AuxNs1635) : E.w.W.M.F := F.auxDef_5833 ⊞₂ (F.σ 0).toNNReal • aux_sym_9505 E.w.W F.X.A

end aux_sym_10207.AuxNs3964.AuxNs6460

end
