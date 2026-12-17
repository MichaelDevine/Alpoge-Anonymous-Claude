import Proofs.Matrix.MatrixZmodExpLe2
import Proofs.Metric.DistLogFinset2
import Proofs.Measure.MeasureZmodPrime53
import Proofs.Metric.ZmodDistCard
import Proofs.Metric.ZmodDistExp3
import Proofs.Metric.ZmodDistNnrealLe3
import Proofs.Metric.DistNnrealFinset7
import Proofs.Finset.NnrealFinsetCard16

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4781.AuxNs6801

open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

def auxDef_5394 : Prop :=
  expSumDef_6 ∧ expDef_22 ∧ matrixZmodSumDef_5 ∧ distDef_4 ∧ zmodDistNnrealDef_8 ∧
      zmodDistNnrealDef ∧ nnrealSumDef_9 ∧ distNnrealDef_4 ∧ nnrealCardSumDef_2 ∧
      nnrealDef_18 ∧
  auxDef_13831 ∧ auxDef_3482 ∧ distDef_5 ∧ auxDef_6734 ∧ auxDef_4743 ∧ distDef_12 ∧
      distDef_24 ∧ zmodDef_245 ∧ auxDef_8828 ∧ distCardDef ∧
  nnrealDef_163 ∧ nnrealDef_207 ∧ expNnrealDef_2 ∧ expNnrealProdDef_2 ∧
      nnrealDef_205 ∧ nnrealDef_199 ∧ distNnrealCardDef ∧ nnrealCardDef_2 ∧
      nnrealSumDef_4 ∧ auxDef_3381 ∧ nnrealCardDef_3 ∧ auxDef_13456 ∧ nnrealDef_73

theorem aux_lem_16667 : auxDef_5394 :=
  ⟨aux_lem_5819, aux_lem_30664, aux_lem_29415, aux_lem_21663, aux_lem_20848,
    aux_lem_17417, aux_lem_19857, aux_lem_19574, aux_lem_15739,
    aux_lem_28780, aux_lem_9148, aux_lem_33062, aux_lem_16243, aux_lem_2338, aux_lem_12800,
    aux_lem_2695, aux_lem_29700, aux_lem_1247, aux_lem_12975, aux_lem_18781,
    aux_lem_25637, aux_lem_7008, aux_lem_30380, aux_lem_7737,
    aux_lem_27552, aux_lem_28586, aux_lem_8545, aux_lem_28505,
    aux_lem_31293, aux_lem_1665, aux_lem_15799, aux_lem_8302, aux_lem_18163⟩

def auxDef_4353 : Prop :=
  cardDef_127 ∧ nnrealCardSumDef_5

theorem aux_lem_20859 : auxDef_4353 :=
  ⟨aux_lem_12775, aux_lem_14326⟩

end aux_sym_4781.AuxNs6801
