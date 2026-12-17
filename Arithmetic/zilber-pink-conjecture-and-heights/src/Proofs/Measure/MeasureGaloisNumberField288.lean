module
public import Proofs.Measure.MeasureIntegrableGalois3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs5846
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

def aux_sym_4076 (ν : h.AuxNs3) (s : Finset (aux_sym_360 L)) (u : ∀ p : aux_sym_360 L, (h.A.res p.1.P).M.F) (S : h.W.M.Sub Unit) : ℝ :=
  h.auxDef_6549 S + ∑ p ∈ ν.supp, h.logCardDef_9 p * (h.aux_sym_195 p).T.aux_sym_6907 ((h.aux_sym_195 p).aux_sym_2528 S) (ν.n p).pt.1 +
    ∑ p ∈ s, h.logCardDef_9 p * aux_sym_6129 (aux_sym_6440.aux_sym_294 ((h.res p).red S)) (u p)

end aux_sym_9833.Field.AuxNs5846
