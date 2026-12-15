import Statements.FueterPolyaExplicit
import Proofs.CombinatoricsGraph.RationalValuesInjectiveFrom

theorem CoreArithmeticNs1080.definitions_rfl_bridge :
    @FueterPolyaExplicit.Arithmetic.Deduction.RationalValues.InjectiveFrom = @_root_.Arithmetic2.Deduction.RationalValues.InjectiveFrom :=
  rfl

theorem CoreArithmeticNs1080.statement_type_bridge : FueterPolyaExplicit.Statement = (type_of% @Arithmetic2.Deduction.RationalValues.combinatorics_graph_eq_lem_5638) :=
  congrFun CoreArithmeticNs1080.definitions_rfl_bridge 421

theorem CoreArithmeticNs1080.conjecture_proved_entry : FueterPolyaExplicit.Statement :=
  CoreArithmeticNs1080.statement_type_bridge.mpr Arithmetic2.Deduction.RationalValues.combinatorics_graph_eq_lem_5638
