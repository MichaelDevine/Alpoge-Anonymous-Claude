import Proofs.MvPolynomial.MvpolyFinsetCardEq10
import Proofs.Derivation.DerivationMvpolyMatrixEq51
import Proofs.NumberField.NumberFieldPlaceMatrix40
import Proofs.MvPolynomial.MvpolyLogFinsetLe9
import Proofs.MvPolynomial.MvpolyMatrixLog
import Proofs.MvPolynomial.MvpolyLinIndepLog
import Proofs.MvPolynomial.MvpolyMatrixPrime4
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEqZero
import Proofs.MvPolynomial.MvpolyFinsetCardEq11
import Proofs.MvPolynomial.MvpolyExpFinsetEq
import Proofs.NumberField.NumberFieldMvpolyExpLt
import Proofs.Finset.ExpFinsetCardLe2
import Proofs.MvPolynomial.MvpolyCardCoeffLe
import Proofs.MvPolynomial.MvpolyFinsetCardEqZero2
import Proofs.MvPolynomial.MvpolyFinsetCardLe16
import Proofs.NumberField.NumberFieldPlaceMvpolyEq33
import Proofs.MvPolynomial.MvpolyPolyRingHomEq45
import Proofs.MvPolynomial.MvpolyPolyComplexLe7
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankLe18
import Proofs.General.AuxLeLemmas134
import Proofs.NumberField.NumberFieldPolyIdeal3
import Proofs.NumberField.NumberFieldPlacePolyIff2
import Proofs.MvPolynomial.MvpolyPolyRingHom75
import Proofs.Derivation.DerivationMvpolyPolyEq37
import Proofs.Matrix.MatrixFinsetCardEq3
import Proofs.NumberField.NumberFieldPlaceMvpolyEq35
import Proofs.MvPolynomial.MvpolyPolyRingHomEq48
import Proofs.MvPolynomial.MvpolyFinsetCard29
import Proofs.MvPolynomial.MvpolyPolyMatrix151
import Proofs.MvPolynomial.MvpolyAlgHomFinsetEq14
import Proofs.Finset.FinsetSumLe30
import Proofs.Polynomial.PolySubmoduleAlgHomLt
import Proofs.NumberField.NumberFieldPolyAlgHom14
import Proofs.Polynomial.PolyFinsetCard13
import Proofs.Norm.ComplexNormFinsetLe3
import Proofs.NumberField.NumberFieldComputable5
import Proofs.Matrix.MatrixDetSubmoduleEq22
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly97
import Proofs.Polynomial.PolyAlgHomComplexLe
import Proofs.NumberField.NumberFieldPlaceMatrix41
import Proofs.Prime.PrimeLogFinsetEqZero2
import Proofs.NumberField.NumberFieldPlaceIdealEq15
import Proofs.NumberField.NumberFieldPlaceIdealEq14

namespace aux_sym_4781.aux_sym_2335.AuxStruct14
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

def auxDef_5311 (g : ℕ) : ℕ := aux_sym_4157.aux_sym_8097 6 ((g + 2) ^ 27)

theorem computable_lem_593 (h : ℕ) : Primrec (aux_sym_4157.aux_sym_8097 h) := by
  induction h with
  | zero => exact Primrec.id
  | succ h ih => exact AuxNs239.computable_lem_48.comp (Primrec.const 2) ih

theorem computable_lem_507 : Computable auxDef_5311 :=
  ((computable_lem_593 6).comp (AuxNs239.computable_lem_48.comp
    (Primrec.nat_add.comp Primrec.id (Primrec.const 2)) (Primrec.const 27))).to_comp

theorem aux_lem_25807 : aux_sym_9190.AuxNs4048.matrixDef_47 := by
  rintro σ ι ι' _ _ f x V G G' hG ⟨S, o, o', h₀, h₁, h₂⟩
  refine ⟨S, o, o', h₀, hG.trans h₁, fun C hC => ⟨fun q hq => (h₂ C hC).1 q fun a => ?_,
    fun h => (h₂ C hC).2 fun a l => h a (f l)⟩⟩
  obtain ⟨c, hc, hl⟩ := hq a
  exact ⟨c, hc, fun l => hl (f l)⟩

open AuxNs609 in
theorem aux_sym_6007 (aux_sym_8186 : AuxNs3435) : AuxStruct341 :=
  ⟨aux_sym_8186, AuxNs2616.AuxNs370.aux_lem_25216, AuxNs2616.aux_sym_340.aux_decl_551,
    AuxNs2405.aux_lem_10830, AuxNs2405.aux_lem_20960,
    aux_sym_2335.aux_lem_22301, aux_sym_2335.aux_lem_25145,
    aux_sym_2335.aux_lem_17161 AuxNs2616.AuxNs370.aux_lem_25216 AuxNs2616.aux_sym_66.aux_sym_2113
      aux_sym_2335.aux_lem_15356,
    ⟨aux_lem_23384, aux_lem_14363, aux_sym_5765, aux_lem_29829, aux_sym_20, aux_lem_17507,
      aux_lem_7300, aux_sym_943, aux_sym_1280, aux_lem_10477, aux_lem_14421, aux_lem_26893,
      aux_lem_14850, aux_lem_14611⟩,
    aux_lem_25807⟩

theorem aux_sym_7389 : AuxNs5867 :=
  ⟨aux_lem_22751, aux_lem_15287, aux_lem_28308, aux_decl_1023, aux_lem_16786, aux_lem_25931, aux_lem_29267,
    aux_lem_6512, aux_sym_9998, aux_lem_4023, aux_lem_15194, aux_lem_12243, aux_lem_7614,
    aux_lem_30634, aux_lem_16423, aux_lem_25471, aux_lem_19020, aux_lem_4438,
    aux_lem_30280, aux_lem_5663⟩

theorem aux_sym_9500 (aux_sym_2624 : aux_sym_9190.AuxNs4048.auxDef_12697) : auxDef_6399 :=
  aux_lem_25931 aux_lem_22751 (aux_lem_16786 aux_lem_15287
    (aux_lem_28308 AuxNs2616.AuxNs370.aux_lem_25216) aux_lem_25807 aux_decl_1023 aux_sym_2624)

theorem aux_lem_4125 (aux_sym_8186 : AuxNs3435) (aux_sym_2624 : aux_sym_9190.AuxNs4048.auxDef_12697) :
    aux_sym_2335.AllCountsWithInternal auxDef_5311 :=
  aux_lem_1253 (aux_sym_6007 aux_sym_8186) aux_sym_7389 aux_sym_2624

end aux_sym_4781.aux_sym_2335.AuxStruct14
