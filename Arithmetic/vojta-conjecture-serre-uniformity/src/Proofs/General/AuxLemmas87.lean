import Proofs.General.AuxLemmas392
import Proofs.General.AuxLemmas657
import Proofs.MvPolynomial.MvpolyPolyAlgHom5
import Proofs.MvPolynomial.MvpolyAlgHomExpEq
import Proofs.Derivation.DerivationMvpolyPolyEqZero2
import Proofs.Derivation.DerivationMvpolyPolyEq13
import Proofs.MvPolynomial.MvpolyAlgHomCard3
import Proofs.NumberField.NumberFieldMvpolyAlgHomEq
import Proofs.NumberField.NumberFieldFinrankRingHomLe2
import Proofs.NumberField.NumberFieldMvpolyPolyEq4
import Proofs.NumberField.NumberFieldPlaceMvpolyEq8
import Proofs.NumberField.NumberFieldMvpolyAlgHom7
import Proofs.NumberField.NumberFieldPlaceMvpolyEqZero
import Proofs.Derivation.DerivationMvpolyMatrix32
import Proofs.NumberField.NumberFieldMvpolyPoly37

namespace aux_sym_5167.V.AuxNs1303
open aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs105.AuxNs6835

theorem aux_lem_25837 (a : ℕ) : numberFieldFinrankAlgHomDef_3 a (aux_sym_6031 a)^[9 ^ 5] :=
  have rank := AuxNs333.aux_lem_29096
    (AuxNs333.aux_lem_33523 AuxNs333.aux_lem_3911 AuxNs333.aux_decl_865)
  have aux_sym_7596 := aux_lem_12591 a _ _ (aux_lem_22057 (i := 0) (j := 4) aux_sym_7066)
  aux_lem_17371 aux_sym_7066 (AuxNs333.aux_sym_6893 rank) (AuxNs285.AuxNs333.aux_lem_21730 rank) a _ _
    (aux_lem_22057 (i := 4) (j := 5) aux_sym_7066)
    (aux_lem_28655 (AuxNs5957.aux_lem_10528 AuxNs5957.aux_lem_7385 AuxNs5957.aux_lem_18846 AuxNs5957.aux_sym_5419
      AuxNs5957.aux_lem_28544) AuxNs5957.aux_lem_7385 AuxNs5957.aux_lem_4631 a _ _ (aux_lem_22057 (i := 1) aux_sym_7066)
      (aux_lem_6327 AuxNs333.aux_lem_3911 AuxNs32.aux_lem_30382 a _ _ (aux_lem_22057 (i := 0) aux_sym_7066)))
    aux_sym_7596.1 aux_sym_7596.2

theorem aux_lem_495 : auxDef_218 :=
  have parameters := aux_lem_4743 aux_sym_6476.reg
  aux_sym_5840 aux_sym_7066 aux_sym_6476.reg (aux_lem_26772 aux_sym_6476.reg aux_sym_6476.extension aux_sym_6476.above)
    (aux_lem_15155 aux_sym_7066 (aux_lem_6590 (aux_sym_2892.aux_lem_1603 aux_sym_7066)) aux_sym_6476.reg aux_sym_6476.dependent parameters)
    (aux_lem_15345 AuxNs285.aux_lem_16938 aux_sym_6476.reg aux_sym_6476.linear parameters) aux_lem_1566 aux_lem_25837
    (aux_lem_33387 aux_lem_7262 aux_lem_23660 aux_decl_630) aux_lem_27854

end aux_sym_5167.V.AuxNs1303
