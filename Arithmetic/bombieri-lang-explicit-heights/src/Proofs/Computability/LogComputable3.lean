import Proofs.NumberField.NumberFieldPlaceMvpolyLe68
import Proofs.MvPolynomial.MvpolyIdealRingHom36
import Proofs.MvPolynomial.MvpolyDetAlgHom
import Proofs.MvPolynomial.MvpolyPolyRingHomEqZero3
import Proofs.MvPolynomial.MvpolyRingHomComplex12
import Proofs.Derivation.DerivationMvpolyPolyNeZero4
import Proofs.MvPolynomial.MvpolyAlgHomComplexEq
import Proofs.Computability.ComputableListOption6
import Proofs.NumberField.NumberFieldDerivationMvpolyMem3
import Proofs.MvPolynomial.MvpolyPolyIdealEqZero4
import Proofs.Computability.ComputableFinsetMultisetEq
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly129
import Proofs.MvPolynomial.MvpolyComplexFinsetEq6
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly117
import Proofs.NumberField.NumberFieldMvpolyComplex3
import Proofs.MvPolynomial.MvpolyPolyComputable3
import Proofs.MvPolynomial.MvpolyDetComplexEq
import Proofs.Complex.ComplexComputableList3
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq52
import Proofs.NumberField.NumberFieldMvpolyFinrankEq16
import Proofs.Derivation.DerivationMvpolyFinsetEq9
import Proofs.MvPolynomial.MvpolyPolyMatrix83

namespace aux_sym_5167.AuxNs5782

open V.aux_sym_956 V.aux_sym_7037

theorem aux_lem_12064 : MvpolyMatrixDetStruct3 := aux_lem_6279 aux_lem_18667 aux_lem_2944

theorem aux_lem_20140 : RingHomComplexComputableStruct := aux_lem_30569 aux_lem_18667 aux_lem_12064

theorem aux_lem_12154 : MatrixDetComputableStruct := aux_lem_30081 aux_lem_18667 aux_lem_12064 aux_lem_20140

theorem AuxNs5342.mono {G G' : ℕ → ℕ} (h : AuxNs5342 G) (le : ∀ g, G g ≤ G' g) : AuxNs5342 G' :=
  fun g P T m f a b c d e i j k l F _ _ y s => (h g P T m f a b c d e i j k l F y s).imp
    (Exists.imp fun H p => ⟨p.1, (aux_lem_31905 _ Unit _ _ H H).1 (le g) p.2.1, p.2.2⟩) fun p =>
      p.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le _))
        (add_nonneg zero_le_one ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm)))

theorem of_log_lem_3 {k : ℕ} (bound : AuxNs5342 fun g => ack k (g + 5)) (log : matrixDetSumDef_7)
    (basis : derivationDef_58) (aux_sym_4531 : numberFieldDerivationMatrixDef_2) (model : algHomDef_266) : AuxNs255 :=
  have dual := aux_lem_6449 aux_lem_18667 basis
  have clear := aux_lem_10170 aux_lem_18667
  aux_lem_2245 ⟨_, computable₂_ack.comp (.const k) (Primrec.nat_add.comp .id (.const 5)).to_comp,
      fun _ _ h => ack_mono_right k (Nat.add_le_add_right h 5), bound⟩ aux_lem_31905 aux_lem_2944
    (aux_lem_32013 aux_lem_18667 aux_lem_31905 aux_lem_12064 aux_lem_2944) aux_lem_24866
    (aux_lem_6868 aux_lem_18667 aux_lem_31905 aux_lem_12064 aux_lem_2944 aux_lem_20140 aux_lem_12154 clear
      (aux_lem_30457 aux_lem_18667 aux_lem_12064 aux_lem_2944 aux_lem_20140 aux_lem_12154 clear)
      (aux_lem_9761 aux_lem_12064 aux_lem_20140 aux_lem_12154)
      (aux_lem_4217 aux_lem_18667 aux_lem_31905 aux_lem_12064 log dual)
      (aux_lem_22644 aux_lem_18667 dual (aux_lem_12897 aux_sym_4531 model))
      (aux_lem_32198 aux_lem_18667) (aux_lem_2570 aux_lem_18667))

end aux_sym_5167.AuxNs5782
