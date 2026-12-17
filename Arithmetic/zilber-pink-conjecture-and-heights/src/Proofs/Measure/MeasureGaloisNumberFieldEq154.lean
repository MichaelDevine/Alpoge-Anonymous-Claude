module
public import Proofs.Measure.MeasureGaloisNumberField363
import Proofs.Galois.GaloisNumberFieldMatrix42
import Proofs.Measure.MeasurableMeasureIntegrableEq42
import Proofs.Measure.MeasurableMeasureIntegrableLe44
import Proofs.Measure.MeasureIntegrableIntegralLe42
import Proofs.Finset.FinsetMod34
import Proofs.Measure.MeasureMatrixEventuallyMem2
import Proofs.Measure.MeasureMatrixZmod14
import Proofs.Measure.MeasurableMeasureIntegrableEq43
import Proofs.Measure.MeasureIntegralEventuallyLe
import Proofs.Measure.MeasurableMeasureIntegralIff3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.MeasureGaloisNs98
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L) (p : aux_sym_360 L) {y z : h.W.M.F}

theorem aux_lem_31005 (g : aux_sym_4202 aux_sym_247) (y : h.W.M.F) : h.auxDef_6224 p (h.W.aux_sym_192 g y) = (h.A.res p.1.P).aux_sym_192 g (h.auxDef_6224 p y) := by
  apply aux_sym_6440.ext; funext a
  simp only [AuxStruct6.auxDef_6224, aux_sym_5890.auxDef_6224, aux_sym_6440.aux_sym_824, AuxStruct53.aux_sym_4406]
  rw [h.aux_sym_5909, h.aux_sym_5909]
  exact h.aux_sym_510 p.1.P p.2 p.1.ι g _

theorem aux_eq_lem_3563 (y : h.W.M.F) : (h.auxDef_6224 p y).aux_sym_181 = y.aux_sym_181 ∧ aux_sym_2804 (h.auxDef_6224 p y) = aux_sym_2804 y := by
  exact ⟨aux_sym_6440.aux_eq_lem_4859 (h.res p).red (fun S => (h.res p).aux_sym_9838 S) (h.res p).aux_sym_8649 y,
    (aux_sym_6440.AuxNs820.aux_le_lem_396 (h.res p).red (fun S => (h.res p).aux_sym_9838 S) (h.res p).aux_sym_8649 y y).2⟩

theorem aux_lem_20003 (y z : h.W.M.F) : dist (h.auxDef_6224 p y) (h.auxDef_6224 p z) ≤ dist y z := by
  unfold AuxStruct6.auxDef_6224 aux_sym_5890.auxDef_6224
  simpa using (aux_sym_6440.aux_lem_22837 (h.res p).red (fun S => (h.res p).aux_sym_9838 S) (h.res p).aux_sym_8649).dist_le_mul y z

theorem aux_lem_19495 {δ R : ℝ} :
    (aux_sym_740 y R → aux_sym_740 (h.auxDef_6224 p y) R) ∧ (auxDef_4865 y δ R → auxDef_4865 (h.auxDef_6224 p y) δ R) := by
  exact aux_sym_1256.aux_lem_23010 (h.res p).red (fun S => (h.res p).aux_sym_9838 S) (h.res p).aux_sym_8649

theorem aux_eq_lem_9831 (x : aux_sym_1917 aux_sym_247) (hx : x.AuxNs392) : h.auxDef_6224 p (h.W.F x) = (h.A.res p.1.P).F x := by
  apply aux_sym_6440.ext; funext a
  simp only [AuxStruct6.auxDef_6224, aux_sym_5890.auxDef_6224, aux_sym_6440.aux_sym_824]
  rw [h.fld_1952 x a hx, h.aux_sym_5909, h.fld_80 p.1.P p.2 p.1.ι, ← h.A.aux_eq_lem_9831 p.1.P hx, aux_sym_279.aux_sym_4084]

end aux_sym_9833.Field.MeasureGaloisNs98
