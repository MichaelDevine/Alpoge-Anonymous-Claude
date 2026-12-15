import Statements.ErdosSzemeredi
import Proofs.CoreArithmetic.ExplicitConstantsFormMatrixLinearLe

set_option smartUnfolding false in
theorem CoreArithmeticNs2446.definitions_rfl_bridge :
    @ErdosSzemeredi.Corollaries.SumProduct.sums = @_root_.Corollaries.SumProduct.sums ∧
    @ErdosSzemeredi.Corollaries.SumProduct.prods = @_root_.Corollaries.SumProduct.prods_2 ∧
    @ErdosSzemeredi.AbcStatement.tower = @_root_.AbcStatement.tower ∧
    @ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.SumProductWith = @_root_.Corollaries.SumProduct.ExplicitConstantsForm.SumProductWith ∧
    @ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ThreeSets = @_root_.Corollaries.SumProduct.ExplicitConstantsForm.ThreeSets ∧
    @ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ManyFoldWith = @_root_.Corollaries.SumProduct.ExplicitConstantsForm.ManyFoldWith ∧
    @ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ManyTerms = @_root_.Corollaries.SumProduct.ExplicitConstantsForm.ManyTerms :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option smartUnfolding false in
theorem CoreArithmeticNs2446.statement_type_bridge : ErdosSzemeredi.Statement = 
    ((type_of% @Corollaries.SumProduct.ExplicitConstantsForm.core_arithmetic_eq_lem_2908) ∧ (type_of% @Corollaries.SumProduct.ExplicitConstantsForm.core_arithmetic_eq_lem_4604)) :=
  rfl

theorem CoreArithmeticNs2446.conjecture_proved_entry : ErdosSzemeredi.Statement :=
  CoreArithmeticNs2446.statement_type_bridge.mpr ⟨Corollaries.SumProduct.ExplicitConstantsForm.core_arithmetic_eq_lem_2908, Corollaries.SumProduct.ExplicitConstantsForm.core_arithmetic_eq_lem_4604⟩
