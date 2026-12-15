import Statements.FueterPolyaConjecture
import Proofs.CoreArithmetic.BinaryValuesCoreArithmeticEq

theorem CoreArithmeticNs3896.definitions_rfl_bridge :
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.BinaryPolynomial = @_root_.Arithmetic2.Deduction.BinaryValues.BinaryPolynomial ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.evaluation = @_root_.Arithmetic2.Deduction.BinaryValues.ev ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.integerEvaluation = @_root_.Arithmetic2.Deduction.BinaryValues.val ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.NotOntoNat = @_root_.Arithmetic2.Deduction.BinaryValues.NotOntoNat ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.PairingUnique = @_root_.Arithmetic2.Deduction.BinaryValues.PairingUnique ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.NoIntPairing = @_root_.Arithmetic2.Deduction.BinaryValues.NoIntPairing :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem CoreArithmeticNs3896.statement_type_bridge :
    FueterPolyaConjecture.IntegerStatement = ((type_of% @Arithmetic2.Deduction.BinaryValues.core_arithmetic_eq_lem_4350) ∧
      (type_of% @Arithmetic2.Deduction.BinaryValues.core_arithmetic_eq_lem_3928) ∧
      (type_of% @Arithmetic2.Deduction.BinaryValues.core_arithmetic_eq_lem_10636)) :=
  rfl

theorem CoreArithmeticNs3896.conjecture_proved_entry : FueterPolyaConjecture.IntegerStatement :=
  ⟨@Arithmetic2.Deduction.BinaryValues.core_arithmetic_eq_lem_4350,
    @Arithmetic2.Deduction.BinaryValues.core_arithmetic_eq_lem_3928,
    @Arithmetic2.Deduction.BinaryValues.core_arithmetic_eq_lem_10636⟩
