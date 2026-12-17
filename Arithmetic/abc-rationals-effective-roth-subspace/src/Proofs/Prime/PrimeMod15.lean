import Proofs.WittVector.WittMvpolyPrime20
import Proofs.Norm.ComplexNormExp5
import Proofs.Matrix.MatrixFinsetCard11
import Proofs.MvPolynomial.MvpolyLinearMapPrime3

namespace aux_sym_4781

theorem aux_lem_17406 : aux_sym_8528.wittMvpolyPrimeDef_3 :=
  AuxNs5543.aux_sym_6476

theorem aux_lem_21965 : matrixDetCardDef :=
  aux_sym_4781.aux_lem_17018 aux_sym_4781.aux_lem_11671

theorem aux_lem_7104 :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
      aux_sym_8528.cardCoeffEvalDef p K :=
  AuxNs3761.aux_sym_1567

end aux_sym_4781
