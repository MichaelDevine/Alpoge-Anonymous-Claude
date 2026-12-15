import Statements.FueterPolyaConjecture
import Proofs.CoreArithmetic.RationalValuesCoreArithmeticEqPart4

theorem CoreArithmeticNs2116.definitions_rfl_bridge :
    @FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.NoRatPairing = @_root_.Arithmetic2.Deduction.RationalValues.NoRatPairing ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.RatInjective = @_root_.Arithmetic2.Deduction.RationalValues.RatInjective :=
  ⟨rfl, rfl⟩

theorem CoreArithmeticNs2116.constantSizeC : @FueterPolyaConjecture.Arithmetic.ConstantTuple.constantSizeC = @_root_.Arithmetic2.ConstantTuple.constantSizeC := rfl

theorem CoreArithmeticNs2116.comparisonConstant : @FueterPolyaConjecture.Arithmetic.BoundConstants.ConstantFamily.comparisonConstant = @_root_.Arithmetic2.E.ConstantFamily.comparisonConstant := rfl

theorem CoreArithmeticNs2116.comparisonConstantDiagonal : @FueterPolyaConjecture.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal = @_root_.Arithmetic2.E.ConstantFamily.comparisonConstantDiagonal := by
  delta FueterPolyaConjecture.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal _root_.Arithmetic2.E.ConstantFamily.comparisonConstantDiagonal
  rw [CoreArithmeticNs2116.comparisonConstant]

theorem CoreArithmeticNs2116.auxiliaryConstant : @FueterPolyaConjecture.Arithmetic.BoundConstants.auxiliaryConstant = @_root_.Arithmetic2.E.auxiliaryConstant := rfl

theorem CoreArithmeticNs2116.constantM : @FueterPolyaConjecture.Arithmetic.BoundConstants.constantM = @_root_.Arithmetic2.E.constantM := rfl

theorem CoreArithmeticNs2116.constantC : @FueterPolyaConjecture.Arithmetic.BoundConstants.constantC = @_root_.Arithmetic2.E.constantC := by
  delta FueterPolyaConjecture.Arithmetic.BoundConstants.constantC _root_.Arithmetic2.E.constantC
  rw [CoreArithmeticNs2116.constantSizeC]

theorem CoreArithmeticNs2116.constantH : @FueterPolyaConjecture.Arithmetic.BoundConstants.constantH = @_root_.Arithmetic2.E.constantH := rfl

theorem CoreArithmeticNs2116.derivativeConstant : @FueterPolyaConjecture.Arithmetic.BoundConstants.derivativeConstant = @_root_.Arithmetic2.E.derivativeConstant := by
  delta FueterPolyaConjecture.Arithmetic.BoundConstants.derivativeConstant _root_.Arithmetic2.E.derivativeConstant
  rw [CoreArithmeticNs2116.constantM, CoreArithmeticNs2116.constantC, CoreArithmeticNs2116.constantH]

theorem CoreArithmeticNs2116.constantZero : @FueterPolyaConjecture.Arithmetic.BoundConstants.constantZero = @_root_.Arithmetic2.E.constantZero := by
  delta FueterPolyaConjecture.Arithmetic.BoundConstants.constantZero _root_.Arithmetic2.E.constantZero
  rw [CoreArithmeticNs2116.comparisonConstantDiagonal, CoreArithmeticNs2116.auxiliaryConstant, CoreArithmeticNs2116.derivativeConstant]

theorem CoreArithmeticNs2116.primitiveElementConstant : @FueterPolyaConjecture.Arithmetic.primitiveElementConstant = @_root_.Arithmetic2.primitiveElementConstant := rfl

theorem CoreArithmeticNs2116.normFormConstant : @FueterPolyaConjecture.Arithmetic.normFormConstant = @_root_.Arithmetic2.normFormConstant := rfl

theorem CoreArithmeticNs2116.cRel : @FueterPolyaConjecture.Arithmetic.kappa1 = @_root_.Arithmetic2.cRel := rfl

theorem CoreArithmeticNs2116.blockSize : @FueterPolyaConjecture.Arithmetic.blockSize = @_root_.Arithmetic2.blockSize := by
  delta FueterPolyaConjecture.Arithmetic.blockSize _root_.Arithmetic2.blockSize
  rw [CoreArithmeticNs2116.primitiveElementConstant, CoreArithmeticNs2116.normFormConstant, CoreArithmeticNs2116.cRel]

theorem CoreArithmeticNs2116.kappa2 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa2 = @_root_.Arithmetic2.Roth.Subspace2.kappa2 := rfl

theorem CoreArithmeticNs2116.kappa3 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa3 = @_root_.Arithmetic2.Roth.Subspace2.kappa3 := rfl

theorem CoreArithmeticNs2116.kappa4 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa4 = @_root_.Arithmetic2.Roth.Subspace2.kappa4 := rfl

theorem CoreArithmeticNs2116.kappa5 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa5 = @_root_.Arithmetic2.Roth.Subspace2.kappa5 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa5 _root_.Arithmetic2.Roth.Subspace2.kappa5
  rw [CoreArithmeticNs2116.kappa4]

theorem CoreArithmeticNs2116.kappa6 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa6 = @_root_.Arithmetic2.Roth.Subspace2.kappa6 := rfl

theorem CoreArithmeticNs2116.kappa7 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa7 = @_root_.Arithmetic2.Roth.Subspace2.kappa7 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa7 _root_.Arithmetic2.Roth.Subspace2.kappa7
  rw [CoreArithmeticNs2116.kappa6]

theorem CoreArithmeticNs2116.kappa8 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa8 = @_root_.Arithmetic2.Roth.Subspace2.kappa8 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa8 _root_.Arithmetic2.Roth.Subspace2.kappa8
  rw [CoreArithmeticNs2116.kappa6, CoreArithmeticNs2116.kappa7]

theorem CoreArithmeticNs2116.kappa9 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa9 = @_root_.Arithmetic2.Roth.Subspace2.kappa9 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa9 _root_.Arithmetic2.Roth.Subspace2.kappa9
  rw [CoreArithmeticNs2116.kappa8]

theorem CoreArithmeticNs2116.kappa10 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa10 = @_root_.Arithmetic2.Roth.Subspace2.kappa10 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa10 _root_.Arithmetic2.Roth.Subspace2.kappa10
  rw [CoreArithmeticNs2116.kappa6, CoreArithmeticNs2116.kappa9]

theorem CoreArithmeticNs2116.kappa11 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa11 = @_root_.Arithmetic2.Roth.Subspace2.kappa11 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa11 _root_.Arithmetic2.Roth.Subspace2.kappa11
  rw [CoreArithmeticNs2116.kappa8, CoreArithmeticNs2116.kappa9]

theorem CoreArithmeticNs2116.kappa12 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa12 = @_root_.Arithmetic2.Roth.Subspace2.kappa12 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa12 _root_.Arithmetic2.Roth.Subspace2.kappa12
  rw [CoreArithmeticNs2116.kappa5, CoreArithmeticNs2116.kappa10, CoreArithmeticNs2116.kappa11]

theorem CoreArithmeticNs2116.kappa13 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa13 = @_root_.Arithmetic2.Roth.Subspace2.kappa13 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa13 _root_.Arithmetic2.Roth.Subspace2.kappa13
  rw [CoreArithmeticNs2116.kappa8, CoreArithmeticNs2116.kappa9, CoreArithmeticNs2116.kappa10]

theorem CoreArithmeticNs2116.kappa14 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa14 = @_root_.Arithmetic2.Roth.Subspace2.kappa14 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa14 _root_.Arithmetic2.Roth.Subspace2.kappa14
  rw [CoreArithmeticNs2116.kappa8, CoreArithmeticNs2116.kappa9, CoreArithmeticNs2116.kappa12]

theorem CoreArithmeticNs2116.kappa15 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa15 = @_root_.Arithmetic2.Roth.Subspace2.kappa15 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa15 _root_.Arithmetic2.Roth.Subspace2.kappa15
  rw [CoreArithmeticNs2116.kappa5, CoreArithmeticNs2116.kappa9]

theorem CoreArithmeticNs2116.kappa16 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa16 = @_root_.Arithmetic2.Roth.Subspace2.kappa16 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa16 _root_.Arithmetic2.Roth.Subspace2.kappa16
  rw [CoreArithmeticNs2116.kappa2, CoreArithmeticNs2116.kappa10, CoreArithmeticNs2116.kappa14]

theorem CoreArithmeticNs2116.kappa17 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa17 = @_root_.Arithmetic2.Roth.Subspace2.kappa17 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa17 _root_.Arithmetic2.Roth.Subspace2.kappa17
  rw [CoreArithmeticNs2116.kappa11, CoreArithmeticNs2116.kappa12, CoreArithmeticNs2116.kappa13, CoreArithmeticNs2116.kappa16]

theorem CoreArithmeticNs2116.abs_eq_lem_790 (N q d t u : ℕ) : ∀ j : ℕ, FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa18 N q d t u j = _root_.Arithmetic2.Roth.Subspace2.kappa18 N q d t u j
  | 0 => by rw [FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa18, _root_.Arithmetic2.Roth.Subspace2.kappa18]
  | 1 => by rw [FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa18, _root_.Arithmetic2.Roth.Subspace2.kappa18, CoreArithmeticNs2116.kappa16]
  | j + 2 => by rw [FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa18, _root_.Arithmetic2.Roth.Subspace2.kappa18, CoreArithmeticNs2116.abs_eq_lem_790 N q d t u (j + 1), CoreArithmeticNs2116.kappa16, CoreArithmeticNs2116.kappa17]

theorem CoreArithmeticNs2116.kappa18 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa18 = @_root_.Arithmetic2.Roth.Subspace2.kappa18 := by
  funext N q d t u j
  exact CoreArithmeticNs2116.abs_eq_lem_790 N q d t u j

theorem CoreArithmeticNs2116.kappa19 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa19 = @_root_.Arithmetic2.Roth.Subspace2.kappa19 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa19 _root_.Arithmetic2.Roth.Subspace2.kappa19
  rw [CoreArithmeticNs2116.kappa16, CoreArithmeticNs2116.kappa17, CoreArithmeticNs2116.kappa18]

theorem CoreArithmeticNs2116.kappa20 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa20 = @_root_.Arithmetic2.Roth.Subspace2.kappa20 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa20 _root_.Arithmetic2.Roth.Subspace2.kappa20
  rw [CoreArithmeticNs2116.kappa5]

theorem CoreArithmeticNs2116.kappa21 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa21 = @_root_.Arithmetic2.Roth.Subspace2.kappa21 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa21 _root_.Arithmetic2.Roth.Subspace2.kappa21
  rw [CoreArithmeticNs2116.kappa11, CoreArithmeticNs2116.kappa13, CoreArithmeticNs2116.kappa15, CoreArithmeticNs2116.kappa20]

theorem CoreArithmeticNs2116.kappa22 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa22 = @_root_.Arithmetic2.Roth.Subspace2.kappa22 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa22 _root_.Arithmetic2.Roth.Subspace2.kappa22
  rw [CoreArithmeticNs2116.kappa5, CoreArithmeticNs2116.kappa10, CoreArithmeticNs2116.kappa11, CoreArithmeticNs2116.kappa12, CoreArithmeticNs2116.kappa13, CoreArithmeticNs2116.kappa14, CoreArithmeticNs2116.kappa15, CoreArithmeticNs2116.kappa16, CoreArithmeticNs2116.kappa17, CoreArithmeticNs2116.kappa18, CoreArithmeticNs2116.kappa19, CoreArithmeticNs2116.kappa20, CoreArithmeticNs2116.kappa21]

theorem CoreArithmeticNs2116.kappa23 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa23 = @_root_.Arithmetic2.Roth.Subspace2.kappa23 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa23 _root_.Arithmetic2.Roth.Subspace2.kappa23
  rw [CoreArithmeticNs2116.kappa5, CoreArithmeticNs2116.kappa13, CoreArithmeticNs2116.kappa15]

theorem CoreArithmeticNs2116.kappa24 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa24 = @_root_.Arithmetic2.Roth.Subspace2.kappa24 := rfl

theorem CoreArithmeticNs2116.kappa25 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa25 = @_root_.Arithmetic2.Roth.Subspace2.kappa25 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa25 _root_.Arithmetic2.Roth.Subspace2.kappa25
  rw [CoreArithmeticNs2116.kappa13, CoreArithmeticNs2116.kappa24]

theorem CoreArithmeticNs2116.kappa26 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa26 = @_root_.Arithmetic2.Roth.Subspace2.kappa26 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa26 _root_.Arithmetic2.Roth.Subspace2.kappa26
  rw [CoreArithmeticNs2116.kappa3, CoreArithmeticNs2116.kappa5, CoreArithmeticNs2116.kappa15, CoreArithmeticNs2116.kappa20]

theorem CoreArithmeticNs2116.kappa27 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa27 = @_root_.Arithmetic2.Roth.Subspace2.kappa27 := rfl

theorem CoreArithmeticNs2116.kappa28 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa28 = @_root_.Arithmetic2.Roth.Subspace2.kappa28 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa28 _root_.Arithmetic2.Roth.Subspace2.kappa28
  rw [CoreArithmeticNs2116.kappa23, CoreArithmeticNs2116.kappa25, CoreArithmeticNs2116.kappa26, CoreArithmeticNs2116.kappa27]

theorem CoreArithmeticNs2116.kappa29 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa29 = @_root_.Arithmetic2.Roth.Subspace2.kappa29 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa29 _root_.Arithmetic2.Roth.Subspace2.kappa29
  rw [CoreArithmeticNs2116.kappa22]

theorem CoreArithmeticNs2116.kappa30 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa30 = @_root_.Arithmetic2.Roth.Subspace2.kappa30 := rfl

theorem CoreArithmeticNs2116.kappa31 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa31 = @_root_.Arithmetic2.Roth.Subspace2.kappa31 := rfl

theorem CoreArithmeticNs2116.kappa32 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa32 = @_root_.Arithmetic2.Roth.Subspace2.kappa32 := rfl

theorem CoreArithmeticNs2116.kappa33 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa33 = @_root_.Arithmetic2.Roth.Subspace2.kappa33 := rfl

theorem CoreArithmeticNs2116.kappa34 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa34 = @_root_.Arithmetic2.Roth.Subspace2.kappa34 := rfl

theorem CoreArithmeticNs2116.kappa35 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa35 = @_root_.Arithmetic2.Roth.Subspace2.kappa35 := rfl

theorem CoreArithmeticNs2116.kappa36 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa36 = @_root_.Arithmetic2.Roth.Subspace2.kappa36 := rfl

theorem CoreArithmeticNs2116.kappa37 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa37 = @_root_.Arithmetic2.Roth.Subspace2.kappa37 := rfl

theorem CoreArithmeticNs2116.kappa38 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa38 = @_root_.Arithmetic2.Roth.Subspace2.kappa38 := rfl

theorem CoreArithmeticNs2116.kappa39 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa39 = @_root_.Arithmetic2.Roth.Subspace2.kappa39 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa39 _root_.Arithmetic2.Roth.Subspace2.kappa39
  rw [CoreArithmeticNs2116.kappa37, CoreArithmeticNs2116.kappa38]

theorem CoreArithmeticNs2116.kappa40 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa40 = @_root_.Arithmetic2.Roth.Subspace2.kappa40 := rfl

theorem CoreArithmeticNs2116.kappa41 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa41 = @_root_.Arithmetic2.Roth.Subspace2.kappa41 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa41 _root_.Arithmetic2.Roth.Subspace2.kappa41
  rw [CoreArithmeticNs2116.constantZero, CoreArithmeticNs2116.blockSize, CoreArithmeticNs2116.kappa28, CoreArithmeticNs2116.kappa29, CoreArithmeticNs2116.kappa30, CoreArithmeticNs2116.kappa31]

theorem CoreArithmeticNs2116.subspaceConstant : @FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.subspaceConstant = @_root_.Arithmetic2.Deduction.RationalValues.subspaceConstant := by
  delta FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.subspaceConstant _root_.Arithmetic2.Deduction.RationalValues.subspaceConstant
  rw [CoreArithmeticNs2116.kappa32, CoreArithmeticNs2116.kappa33, CoreArithmeticNs2116.kappa34, CoreArithmeticNs2116.kappa35, CoreArithmeticNs2116.kappa36, CoreArithmeticNs2116.kappa39, CoreArithmeticNs2116.kappa40, CoreArithmeticNs2116.kappa41]

theorem CoreArithmeticNs2116.sumOfTwoBounds : @FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.sumOfTwoBounds = @_root_.Arithmetic2.Deduction.RationalValues.sumOfTwoBounds := rfl

theorem CoreArithmeticNs2116.termsConst : @FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst = @_root_.Arithmetic2.Deduction.RationalValues.termsConst := by
  delta FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst _root_.Arithmetic2.Deduction.RationalValues.termsConst
  rw [CoreArithmeticNs2116.subspaceConstant, CoreArithmeticNs2116.sumOfTwoBounds]

theorem CoreArithmeticNs2116.core_arithmetic_eq_lem_18078 :
    FueterPolyaConjecture.RationalStatement _root_.Arithmetic2.Deduction.RationalValues.termsConst = ((type_of% @Arithmetic2.Deduction.RationalValues.core_arithmetic_eq_lem_15196) ∧
      (type_of% @Arithmetic2.Deduction.RationalValues.core_arithmetic_eq_lem_3120)) :=
  rfl

theorem CoreArithmeticNs2116.statement_type_bridge :
    FueterPolyaConjecture.RationalCase = ((type_of% @Arithmetic2.Deduction.RationalValues.core_arithmetic_eq_lem_15196) ∧
      (type_of% @Arithmetic2.Deduction.RationalValues.core_arithmetic_eq_lem_3120)) :=
  (congrArg FueterPolyaConjecture.RationalStatement CoreArithmeticNs2116.termsConst).trans CoreArithmeticNs2116.core_arithmetic_eq_lem_18078

theorem CoreArithmeticNs2116.conjecture_proved_entry : FueterPolyaConjecture.RationalCase :=
  CoreArithmeticNs2116.statement_type_bridge.mpr ⟨@Arithmetic2.Deduction.RationalValues.core_arithmetic_eq_lem_15196, @Arithmetic2.Deduction.RationalValues.core_arithmetic_eq_lem_3120⟩

theorem CoreArithmeticNs2116.matrix_linear_mem_lem_64 (h : FueterPolyaConjecture.IntegerStatement) : FueterPolyaConjecture.Statement :=
  ⟨h, CoreArithmeticNs2116.conjecture_proved_entry⟩
