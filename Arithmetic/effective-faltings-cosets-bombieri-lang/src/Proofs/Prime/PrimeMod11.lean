import Proofs.Prime.PrimeMod7
import Proofs.Complex.ComplexExpFinset
import Proofs.Matrix.MatrixDetFinset10
import Proofs.Finset.FinsetCardSum52
import Proofs.WittVector.WittMvpolyPrime2
import Proofs.WittVector.WittPrimeFinsetEq
import Proofs.WittVector.WittSubmodulePrime
import Proofs.WittVector.WittMvpolyAlgHomLe2
import Proofs.WittVector.WittMvpolySubmoduleMem5
import Proofs.General.Coeff
import Proofs.WittVector.WittMvpolyLocalizationEq2
import Proofs.WittVector.WittMvpolySubmoduleEq
import Proofs.WittVector.WittMvpolySubmoduleEqZero2
import Proofs.WittVector.WittMvpolySubmoduleEq5
import Proofs.WittVector.WittMvpolySubmodule46
import Proofs.WittVector.WittMvpolySubmoduleEq17
import Proofs.WittVector.WittMvpolyEval
import Proofs.MvPolynomial.MvpolySubmoduleFinsetEq5
import Proofs.WittVector.WittMvpolySubmoduleMem16
import Proofs.WittVector.WittMvpolySubmoduleLe17
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapMem9
import Proofs.WittVector.WittMvpolySubmoduleLe16
import Proofs.General.AuxLemmas1102
import Proofs.WittVector.WittMvpolyMatrixLe5
import Proofs.MvPolynomial.MvpolySubmodulePrimeLe6
import Proofs.WittVector.WittMvpolySubmodule71
import Proofs.General.ExpLogEq2
import Proofs.MvPolynomial.MvpolyExpLogLe5
import Proofs.MvPolynomial.MvpolyMatrixDet163
import Proofs.General.CardOption
import Proofs.WittVector.WittMvpolyPrimeLe2
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq18
import Proofs.MvPolynomial.MvpolyLogCoeffLe
import Proofs.Prime.PrimeLogFinset
import Proofs.Prime.PrimeCoprimeLogLe2
import Proofs.Prime.PrimeLogNeZero
import Proofs.WittVector.WittMvpolySubmodule74
import Proofs.Prime.PrimeMod3
import Proofs.WittVector.WittPrimeFinset2
import Proofs.Derivation.DerivationMvpolyRingHom3
import Proofs.WittVector.WittMvpolyRingHom17
import Proofs.MvPolynomial.MvpolySubmodulePrimeEq2
import Proofs.WittVector.WittMvpolySubmoduleLe9
import Proofs.MvPolynomial.MvpolyPrimeFinsetMem
import Proofs.MvPolynomial.MvpolyRingHomAlgHomMem
import Proofs.WittVector.WittMvpolySubmodule
import Proofs.Prime.PrimeEnnrealNnrealEq3
import Proofs.Prime.PrimeEnnrealNnrealEq
import Proofs.Prime.PrimeEnnrealNnrealEq2
import Proofs.Prime.PrimeEnnrealNnreal
import Proofs.Submodule.FinrankSubmoduleLinearMapLe
import Proofs.MvPolynomial.MvpolyRingHomPrimeEq
import Proofs.MvPolynomial.MvpolyLinearMapPrime

namespace aux_sym_5167.aux_sym_10678

theorem aux_lem_21965 : Core.matrixDetCardDef :=
  AuxNs460.aux_lem_17018 AuxNs460.aux_lem_11671

theorem aux_sym_6476 : AuxNs243.AuxNs210 :=
  AuxNs2322.aux_lem_27563 (AuxNs2322.witt_mvpoly_lem_10 AuxNs2322.aux_lem_6692 AuxNs2322.aux_lem_30621 AuxNs2322.aux_decl_865
    AuxNs2322.aux_lem_32422 AuxNs2322.aux_lem_8447 AuxNs2322.aux_lem_15033 AuxNs2322.aux_lem_22400 AuxNs2322.aux_lem_2935
    AuxNs2322.aux_lem_5197 AuxNs2322.aux_lem_31612) AuxNs2322.aux_lem_25882 AuxNs2322.aux_lem_13761 AuxNs2322.aux_sym_6574 AuxNs2322.clear

theorem aux_lem_15693 : AuxNs243.auxDef_10144 :=
  AuxNs2322.aux_lem_21529 AuxNs2322.aux_lem_5807 AuxNs2322.aux_lem_5324 AuxNs2322.aux_lem_9946 AuxNs2322.aux_lem_15923
    AuxNs2322.aux_lem_12512 AuxNs2143.aux_lem_114

theorem aux_sym_10878 : AuxNs243.auxDef_11634 :=
  AuxNs2143.aux_lem_33482 AuxNs2143.aux_lem_26456 AuxNs2143.aux_lem_16787 AuxNs2143.aux_lem_3150 AuxNs2143.aux_lem_29969
    AuxNs2143.aux_sym_4085 AuxNs2143.aux_lem_29413

theorem aux_lem_27642 : AuxNs243.auxDef_10201 :=
  AuxNs2143.aux_lem_25513 AuxNs2143.aux_lem_16096 AuxNs2143.aux_lem_30299 AuxNs2143.aux_lem_33052 AuxNs2143.aux_lem_1876 AuxNs2143.aux_lem_11103
    AuxNs2143.aux_decl_453 AuxNs2143.aux_lem_17596 AuxNs2143.aux_sym_4085 AuxNs2143.aux_lem_15175

theorem aux_sym_1567 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], AuxNs27.AuxNs2379 p K :=
  fun p _ K _ _ => AuxNs27.aux_lem_32905 p K (AuxNs27.prime_lem_26 p) AuxNs27.aux_lem_25092 (AuxNs27.prime_lem_15 p)
    (AuxNs27.aux_decl_708 p K) (AuxNs27.of_prime_lem_4 p K) (AuxNs27.prime_lem_2 p K) (AuxNs27.prime_lem_19 p K)
    (AuxNs27.aux_decl_568 p K) (AuxNs27.prime_lem_7 p) (AuxNs27.prime_lem_11 p) (AuxNs27.prime_lem_22 p) (AuxNs27.prime_lem_20
    p) (AuxNs27.aux_lem_6922 K) (AuxNs27.prime_lem_14 p K) (AuxNs27.prime_lem_9 p K)

end aux_sym_5167.aux_sym_10678
