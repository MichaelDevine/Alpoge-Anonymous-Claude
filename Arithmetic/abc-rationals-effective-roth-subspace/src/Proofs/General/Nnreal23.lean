import Proofs.Measure.MeasureMatrixDetDefs3
import Proofs.Finset.NnrealFinsetSumEq12
import Proofs.Metric.ZmodPrimeDist15
import Proofs.Metric.ZmodDistExpEq
import Proofs.Metric.ZmodDistLog
import Proofs.Matrix.MatrixDistLog
import Proofs.General.LogNnrealSum

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4781.AuxNs3552

open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4781.AuxNs6801

def auxDef_5309 : Prop :=
  zmodPrimeDistDef_4 ∧ zmodDistLogDef ∧ expDef_38 ∧ auxDef_11998 ∧ auxDef_10734 ∧
    auxDef_4174 ∧ logNnrealCardDef ∧ distLogNnrealDef_4 ∧ nnrealDef_194

theorem aux_lem_28725 : auxDef_5309 :=
  ⟨aux_lem_27456, aux_lem_8739, aux_lem_25850, aux_lem_2138, aux_lem_3292,
    aux_lem_32412, aux_lem_23504, aux_lem_23296, aux_lem_29910⟩

def auxDef_6976 : Prop :=
  nnrealSumDef

theorem aux_lem_11736 : auxDef_6976 :=
  aux_lem_10329

end aux_sym_4781.AuxNs3552
