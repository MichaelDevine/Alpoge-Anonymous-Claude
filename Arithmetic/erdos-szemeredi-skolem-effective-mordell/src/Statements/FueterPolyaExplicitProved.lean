import Statements.FueterPolyaExplicit
import Proofs.Finset.FinsetProd3

theorem AuxNs1975.aux_eq_lem_11606 :
    @FueterPolyaExplicit.Arithmetic.Deduction.RationalValues.InjectiveFrom = @_root_.aux_sym_5167.AuxNs288.AuxNs2543.InjectiveFromInternal :=
  rfl

theorem AuxNs1975.aux_sym_1626 : FueterPolyaExplicit.Statement = (type_of% @aux_sym_5167.AuxNs288.AuxNs2543.injectiveFrom_421) :=
  congrFun AuxNs1975.aux_eq_lem_11606 421

theorem AuxNs1975.aux_sym_8590 : FueterPolyaExplicit.Statement :=
  AuxNs1975.aux_sym_1626.mpr aux_sym_5167.AuxNs288.AuxNs2543.injectiveFrom_421
