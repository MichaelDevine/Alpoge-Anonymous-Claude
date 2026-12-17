module

public import Proofs.Measure.MeasureGaloisNumberField210

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2213
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : AuxNs3964 L}

def aux_sym_9732 (F : E.AuxNs1635) (j : Fin F.S.r) : aux_sym_1797 → aux_sym_8728 E.w.D (F.S.N j) :=
  fun ω => F.X.X' j ω - aux_sym_141.AuxNs5544.zmodDef_91 (F.S.N j) (F.X.U ω j)

def finsetDef_253 (F : E.AuxNs1635) : E.w.W.M.F :=
  aux_sym_4518 Finset.univ fun j : Fin F.S.r => (F.σ j).toNNReal • aux_sym_9505 E.w.W (aux_sym_9732 F j)

def finsetDef_158 (F : E.AuxNs1635) : E.w.W.M.F :=
  aux_sym_4518 Finset.univ fun j : Fin F.S.r => (F.σ j).toNNReal • aux_sym_9505 E.w.W (fun ω => F.X.U ω j)

def aux_sym_5034 (F : E.AuxNs1635) : E.w.W.M.F :=
  E.A • E.finsetDef_88 (fun j : Fin F.S.r => F.e j) (fun _ => F.S.aux_sym_3030) (fun j ω => F.X.U ω j)

end aux_sym_10207.AuxNs3964.AuxNs2213

end
