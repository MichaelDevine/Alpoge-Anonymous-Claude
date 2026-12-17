module

public import Proofs.Measure.MeasureGaloisNumberFieldDefs11
public import Proofs.Convex.ConvexIdealDist
public import Proofs.Ideal.IdealFilterContinuousLe
public import Proofs.Matrix.MatrixIdealRingHom
public import Proofs.Galois.GaloisNumberField2
public import Proofs.Finset.FinsetMod30
public import Proofs.Galois.GaloisNumberFieldContinuousLe

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824.AuxNs5086

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_10207.AuxNs1824 aux_sym_10207.AuxNs1824.aux_sym_223
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem le_of_finset_lem_78 (h : Ext L) {y z : h.W.M.F} (hy : y.aux_sym_181 = 0) (hz : auxDef_1821 z) {J : Finset aux_sym_247}
    (aux_sym_5952 : AuxNs3832 J) (hzJ : AuxNs6681 J z) :
    -(aux_sym_2804 (aux_sym_10645 y) * aux_sym_2804 z) ≤ aux_sym_6129 ((auxDef_8594 h).φ y) z :=
  le_of_finset_lem_39 h aux_sym_5952 hzJ y

end aux_sym_10207.AuxNs1824.AuxNs5086
