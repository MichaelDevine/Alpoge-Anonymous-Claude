module
public import Proofs.General.AuxLemmas1253
public import Proofs.General.AuxLemmas1250
public import Proofs.Matrix.MatrixFinsetLe
public import Proofs.Norm.ComplexNormFinsetLe2
public import Proofs.Norm.NormFinsetLe
public import Proofs.General.AuxModule115
public import Proofs.Complex.ComplexLe3
public import Proofs.Matrix.MatrixFinset7
public import Proofs.Matrix.MatrixFinsetLe2
public import Proofs.Matrix.MatrixComplexFinset13
public import Proofs.Measure.MeasureIntegrableIntegral54
public import Proofs.Matrix.MatrixSqrtFinset
public import Proofs.Measure.MeasureIntegrableComplex
public import Proofs.Matrix.MatrixComplexNorm29
public import Proofs.Measure.MeasureIntegralComplexEq11
public import Proofs.Matrix.MatrixSqrtFinsetLe
public import Proofs.Matrix.MatrixComplexNormMem
public import Proofs.MvPolynomial.MvpolyIdealExp
public import Proofs.Prime.PrimeLogFinsetLe11
public import Proofs.Matrix.MatrixFinsetCard8
public import Proofs.Matrix.MatrixFinsetCard9
public import Proofs.General.Card25
public import Proofs.NumberField.NumberFieldMvpolyFinrankLe63
public import Proofs.NumberField.NumberFieldPlaceMvpoly117
public import Proofs.Derivation.DerivationMvpolyMatrix75
public import Proofs.MvPolynomial.MvpolyMatrixPrime3
public import Proofs.MvPolynomial.MvpolyPolyAevalLe
public import Proofs.MvPolynomial.MvpolyPolyMatrix133
public import Proofs.Ideal.IdealLe
public import Proofs.MvPolynomial.MvpolyPolyIdealLe6
public import Proofs.MvPolynomial.MvpolyIdealRingHom35
public import Proofs.MvPolynomial.MvpolyMatrixExp
public import Proofs.General.ExpLe4
public import Proofs.General.Card24
public import Proofs.Measure.MeasureLog
public import Proofs.Integration.IntegralComplexNorm
public import Proofs.Measure.MeasureIntegrableIntegralEq33
public import Proofs.Measure.MeasureIntegrableIntegral55
public import Proofs.Measure.MeasureComplexNormEq
public import Proofs.Finset.FinsetMod27
public import Proofs.General.LogLe29
public import Proofs.Finset.FinsetSumLe26
public import Proofs.Measure.MeasureIntegrableIntegral53
public import Proofs.General.LogLe30
public import Proofs.Matrix.MatrixFinsetCard10
public import Proofs.Finset.FinsetLe9
public import Proofs.Prime.PrimeCoprimeFinsetLe3
public import Proofs.Finset.FinsetCardSum53
public import Proofs.MvPolynomial.MvpolyFinsetCardLe12
public import Proofs.Finset.FinsetCardLe13
public import Proofs.Polynomial.PolyFinsetCardLe10

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxNs142
open aux_sym_5167.AuxNs6785.aux_sym_5642 aux_sym_5167.AuxNs6785.AuxNs4048 aux_sym_5167.AuxNs6785.AuxNs771

theorem aux_lem_4161 (C : ℝ → ℝ) (hP : auxDef_4977 C) :
    complexDef_512 fun ε => 3 + 3 * C ε * 4 ^ ε :=
  aux_lem_16727 aux_lem_3720 (aux_lem_164 aux_sym_9457 aux_lem_3720) cases (aux_lem_2954 aux_sym_9457 aux_lem_302 aux_lem_6317)
    (aux_lem_10957 aux_sym_9457 aux_lem_302 aux_lem_6317 aux_lem_3720) (aux_lem_12548 aux_sym_9457 aux_lem_302 aux_lem_6317) C hP

theorem aux_lem_1661 (C : ℝ → ℝ) (hP : auxDef_4977 C) :
    integralComplexNormDef_4 fun ε => 3 + 3 * C ε * 4 ^ ε :=
  aux_lem_32544 aux_lem_13318 aux_lem_22209 aux_lem_30593 _ (aux_lem_27968 _ (aux_lem_4161 C hP))
    (aux_lem_4161 C hP)

theorem aux_lem_12380 (K : ℕ → ℕ) (hK : finsetCardDef_66 K) :
    complexNormFinsetDef fun n => ⌈3 + 3 * (K ⌈1 / (1 / ((n : ℝ) + 1))⌉₊ : ℝ) * 4 ^ (1 / ((n : ℝ) + 1))⌉₊ :=
  aux_lem_9136 _ (aux_lem_4161 _ (aux_lem_14632 K hK))

theorem aux_lem_26473 (G G' : ℕ → ℕ) (lift : aux_sym_5167.V.aux_sym_7037.Lift G G') (fibre : AuxNs3019.aux_sym_2892.auxDef_1089 G)
    (aux_sym_5632 : aux_sym_5167.AuxNs6785.AuxNs66.AuxNs5628 G) : aux_sym_5167.AuxNs6785.AuxNs6869.finsetCardDef_56 G' :=
  aux_sym_5167.AuxNs6785.AuxNs6869.aux_lem_30401 aux_sym_5167.AuxNs6785.Pair.aux_lem_5766 aux_sym_5167.AuxNs6785.AuxNs6869.aux_lem_31999
    aux_sym_5167.AuxNs6785.AuxNs6869.aux_lem_27568 aux_sym_5167.AuxNs6785.AuxNs6869.aux_lem_7584
    (aux_sym_5167.AuxNs6785.AuxNs66.aux_lem_17321 aux_sym_5167.AuxNs6785.AuxNs100.aux_lem_21383) aux_sym_5167.AuxNs6785.AuxNs6869.aux_lem_17720
    aux_sym_5167.AuxNs6785.AuxNs6869.aux_lem_14349 aux_sym_5167.AuxNs6785.AuxNs6869.aux_lem_28917
    (aux_sym_5167.AuxNs6785.AuxNs6869.aux_lem_1079 aux_sym_5167.AuxNs6785.AuxNs66.aux_lem_21776 aux_sym_5167.AuxNs6785.AuxNs66.aux_lem_2827
      aux_sym_5167.AuxNs6785.AuxNs66.aux_lem_32254)
    aux_sym_5167.AuxNs6785.AuxNs6869.aux_lem_23616 aux_sym_5167.AuxNs6785.AuxNs6869.aux_lem_29526 aux_sym_5167.AuxNs6785.AuxNs6869.aux_lem_21205 G G' lift fibre aux_sym_5632

theorem aux_lem_7450 (K G' : ℕ → ℕ) (hP : aux_sym_5167.AuxNs6785.AuxNs3261.primeFinsetCardDef_2 K)
    (lift : aux_sym_5167.V.aux_sym_7037.Lift (fun n => 8 * aux_sym_5167.AuxNs6785.auxDef_2057 n * K (2 * n + 1)) G') :
    aux_sym_5167.AuxNs6785.AuxNs3261.integralComplexNormDef_7 G' :=
  aux_sym_5167.AuxNs6785.AuxNs3261.aux_lem_14487
    (aux_sym_5167.AuxNs6785.AuxNs3261.aux_lem_17019 aux_sym_5167.AuxNs6785.AuxNs3261.aux_lem_23071 aux_sym_5167.AuxNs6785.AuxNs3261.aux_decl_518
      aux_sym_5167.AuxNs6785.AuxNs3261.aux_lem_8203 aux_sym_5167.AuxNs6785.AuxNs3261.aux_sym_11027 aux_sym_5167.AuxNs6785.AuxNs3261.aux_lem_17242)
    aux_sym_5167.AuxNs6785.AuxNs3261.aux_lem_6111 aux_sym_5167.AuxNs6785.AuxNs3261.aux_lem_2959 aux_sym_5167.AuxNs6785.AuxNs3261.aux_decl_725 _ G' lift
    (aux_sym_5167.AuxNs6785.AuxNs3261.aux_lem_28253 aux_sym_5167.AuxNs6785.aux_lem_5766 aux_sym_5167.AuxNs6785.AuxNs3261.aux_sym_9165 K hP)

theorem aux_lem_4099 : aux_sym_5167.AuxNs6785.AuxNs6598.auxDef_5995 :=
  aux_sym_5167.AuxNs6785.AuxNs6598.aux_lem_22124 aux_sym_5167.AuxNs6785.AuxNs6598.aux_lem_5336
    aux_sym_5167.AuxNs6785.AuxNs6598.aux_lem_29047 aux_sym_5167.AuxNs6785.AuxNs6598.aux_lem_8979

end aux_sym_5167.AuxNs6785.AuxNs142
