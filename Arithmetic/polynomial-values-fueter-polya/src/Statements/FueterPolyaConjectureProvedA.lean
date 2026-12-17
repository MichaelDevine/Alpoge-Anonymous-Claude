import Statements.FueterPolyaConjecture
import Proofs.General.AuxLemmas1240

theorem AuxNs6694.aux_eq_lem_11606 :
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.BinaryPolynomial = @_root_.aux_sym_5167.AuxNs288.AuxNs4518.aux_sym_3199 ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.evaluation = @_root_.aux_sym_5167.AuxNs288.AuxNs4518.ev ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.integerEvaluation = @_root_.aux_sym_5167.AuxNs288.AuxNs4518.val ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.NotOntoNat = @_root_.aux_sym_5167.AuxNs288.AuxNs4518.NotOntoNatInternal ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.PairingUnique = @_root_.aux_sym_5167.AuxNs288.AuxNs4518.PairingUniqueInternal ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.NoIntPairing = @_root_.aux_sym_5167.AuxNs288.AuxNs4518.NoIntPairingInternal :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem AuxNs6694.aux_sym_1626 :
    FueterPolyaConjecture.IntegerStatement = ((type_of% @aux_sym_5167.AuxNs288.AuxNs4518.pairingUnique) ∧
      (type_of% @aux_sym_5167.AuxNs288.AuxNs4518.notOntoNat) ∧
      (type_of% @aux_sym_5167.AuxNs288.AuxNs4518.noIntPairing)) :=
  rfl

theorem AuxNs6694.aux_sym_8590 : FueterPolyaConjecture.IntegerStatement :=
  ⟨@aux_sym_5167.AuxNs288.AuxNs4518.pairingUnique,
    @aux_sym_5167.AuxNs288.AuxNs4518.notOntoNat,
    @aux_sym_5167.AuxNs288.AuxNs4518.noIntPairing⟩
