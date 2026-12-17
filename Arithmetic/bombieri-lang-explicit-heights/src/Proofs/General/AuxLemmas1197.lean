import Proofs.NumberField.NumberFieldMvpolyMatrixEq31
import Proofs.MvPolynomial.MvpolyMatrixDet165
import Proofs.MvPolynomial.MvpolyMatrixDetEqZero6
import Proofs.MvPolynomial.MvpolyMatrixDet156
import Proofs.MvPolynomial.MvpolyFinsetCoeffNeZero3
import Proofs.NumberField.NumberFieldMvpolyFinsetEq8
import Proofs.Matrix.MatrixDetLinIndepEq6
import Proofs.Matrix.MatrixDetFinsetInjective
import Proofs.MvPolynomial.MvpolyPolyMatrix124
import Proofs.General.AuxLemmas1088
import Proofs.General.AuxLemmas1161
import Proofs.General.AuxLemmas1196
import Proofs.MvPolynomial.Mvpoly40
import Proofs.General.AuxLemmas1194
import Proofs.General.AuxLemmas1119
import Proofs.NumberField.NumberFieldMvpolyFinrankLe54
import Proofs.Computability.ComputableFinset5
import Proofs.NumberField.NumberFieldMvpolyMatrixLe37
import Proofs.NumberField.NumberFieldPlaceMvpolyLe60
import Proofs.General.AuxLemmas1089
import Proofs.NumberField.NumberFieldMvpolyMatrix98
import Proofs.NumberField.NumberFieldMvpolyFinrankLe52
import Proofs.General.AuxLemmas1093

noncomputable section
namespace aux_sym_5167.AuxNs409
open V V.AuxNs417

theorem aux_decl_435 : AuxNs3439 := fun aux_sym_889 𝒟 e B C h =>
  aux_sym_9178 aux_lem_30386 (aux_lem_8575 (aux_lem_24758 aux_lem_7117)) aux_sym_889 𝒟 e B C
    (aux_lem_22731 aux_sym_1777 aux_lem_671 aux_lem_31670 aux_lem_9891 aux_lem_8751 aux_lem_25365
      (aux_lem_12588 aux_lem_31785 aux_lem_19087) aux_sym_889 𝒟 e B C h)

theorem aux_lem_24630 : auxDef_5765 :=
  aux_lem_24459 aux_lem_13578 aux_lem_1934 aux_lem_31620 aux_lem_22297 aux_lem_5039
    (aux_lem_2461 aux_decl_433 exit) aux_lem_3206 aux_lem_15452

theorem aux_sym_250 (h : numberFieldFinrankFinsetDef_17 Set.univ fun C L => C * (1 + L)) : auxDef_122 :=
  aux_lem_11626 aux_decl_435 aux_lem_24630 h

theorem aux_sym_8652 (h : ∀ d, numberFieldFinrankFinsetDef_17 {d} fun C L => L + C) : aux_sym_6479 :=
  aux_lem_13400 aux_decl_435 aux_lem_24630 h

theorem aux_lem_483 (h : AuxNs2565.computableDef_110) : AuxNs2938 :=
  aux_lem_19710 aux_decl_435 aux_lem_1384 aux_lem_6039 h

theorem aux_lem_30246 {e B : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : numberFieldMvpolyMatrixDef_3 True Set.univ e (fun n _ => B n) C) :
    aux_sym_10058 :=
  aux_lem_1495 aux_decl_435 h

end aux_sym_5167.AuxNs409
