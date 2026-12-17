module
public import Proofs.Measure.MeasureGaloisNumberField288
import Proofs.Matrix.MatrixIdealRingHomDefs
import Proofs.Measure.MeasureIntegralFilterExists2
import Proofs.Measure.MeasureMatrixTendsto15
import Proofs.Measure.MeasurableMeasureIntegrableEq39
import Proofs.Measure.MeasurableMeasureIntegrableEq41
import Proofs.Measure.MeasurableMeasureIntegrable148
import Proofs.Measure.MeasureFilterEnnrealLe7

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

theorem integral_sum_eq_of_finset_lem (ν : h.AuxNs3) (s : Finset (aux_sym_360 L)) (u : ∀ p : aux_sym_360 L, (h.A.res p.1.P).M.F)
    (h_step_47938 : ∀ p, (u p).aux_sym_181 = 0) {y : h.W.M.F} (hy : h.AuxNs1526 y) :
    ∫ a, aux_sym_4076 h ν s u (y.step a) = -h.aux_sym_7532 ν y + ∑ p ∈ s, h.logCardDef_9 p * aux_sym_6129 (h.auxDef_6224 p y) (u p) := by
  classical
  have hfin := hy.1
  have hb : ∀ p, Integrable fun a =>
      (h.aux_sym_195 p).T.aux_sym_6907 ((h.aux_sym_195 p).aux_sym_2528 (y.step a)) (ν.n p).pt.1 := fun p =>
    aux_sym_6440.integrable_lem_55 hfin (fun S => (h.aux_sym_195 p).T.aux_sym_6907 ((h.aux_sym_195 p).aux_sym_2528 S) (ν.n p).pt.1)
      (by rw [aux_sym_9762.aux_eq_lem_7196]; exact aux_sym_223.aux_eq_zero_lem_1671 (ν.n p).pt.2)
      (by rw [aux_sym_9762.aux_eq_lem_9487, aux_sym_223.AuxNs2376.aux_eq_lem_6685 (ν.n p).pt.2]; exact ν.aux_sym_10069 p)
  have aux_sym_5024 : ∀ p a, (h.auxDef_6224 p y).step a = (h.res p).red (y.step a) := fun p a => by
    simp [AuxStruct6.auxDef_6224, aux_sym_5890.auxDef_6224, aux_sym_6440.aux_sym_824]
  have hip : ∀ p, Integrable fun a => aux_sym_6129 (aux_sym_6440.aux_sym_294 ((h.res p).red (y.step a))) (u p) := fun p => by
    simpa [aux_sym_5024, h_step_47938] using aux_sym_6440.integrable_le_lem_5 (h.auxDef_6224 p y) (u p)
  have h_step_6085 : ∀ p, aux_sym_6129 (h.auxDef_6224 p y) (u p) = ∫ a, aux_sym_6129 (aux_sym_6440.aux_sym_294 ((h.res p).red (y.step a))) (u p) :=
    fun p => by rw [aux_sym_6440.integral_lem_11]; simp [aux_sym_5024, h_step_47938]
  have h_step_8698 : ∀ p, (h.aux_sym_195 p).b y (ν.n p) =
      ∫ a, (h.aux_sym_195 p).T.aux_sym_6907 ((h.aux_sym_195 p).aux_sym_2528 (y.step a)) (ν.n p).pt.1 :=
    fun p => (h.aux_sym_195 p).integral_eq_lem_105 y hfin _ (ν.aux_sym_10069 p)
  have hd := Ext.integrable_lem_16 h.toExt hy
  have hB := integrable_finset_sum ν.supp fun p _ => (hb p).const_mul (h.logCardDef_9 p)
  have hI := integrable_finset_sum s fun p _ => (hip p).const_mul (h.logCardDef_9 p)
  have h_step_33835 : Integrable fun a => h.auxDef_6549 (y.step a) +
      ∑ p ∈ ν.supp, h.logCardDef_9 p * (h.aux_sym_195 p).T.aux_sym_6907 ((h.aux_sym_195 p).aux_sym_2528 (y.step a)) (ν.n p).pt.1 :=
    hd.add hB
  simp only [aux_sym_4076]
  rw [integral_add h_step_33835 hI, integral_add hd hB,
    integral_finset_sum _ fun p _ => (hb p).const_mul (h.logCardDef_9 p),
    integral_finset_sum _ fun p _ => (hip p).const_mul (h.logCardDef_9 p)]
  simp only [integral_const_mul, ← h_step_8698, ← h_step_6085, AuxStruct6.aux_sym_7532, Ext.aux_decl_136]
  ring

end aux_sym_9833.Field.AuxNs5846
