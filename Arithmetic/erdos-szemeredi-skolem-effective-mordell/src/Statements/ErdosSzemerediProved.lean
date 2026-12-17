import Statements.ErdosSzemeredi
import Proofs.General.AuxLemmas969

set_option smartUnfolding false in
theorem AuxNs4189.aux_eq_lem_11606 :
    @ErdosSzemeredi.Corollaries.SumProduct.sums = @_root_.AuxNs3019.AuxNs6261.aux_sym_10018 ∧
    @ErdosSzemeredi.Corollaries.SumProduct.prods = @_root_.AuxNs3019.AuxNs6261.aux_decl_144 ∧
    @ErdosSzemeredi.AbcStatement.tower = @_root_.aux_sym_4157.aux_sym_8097 ∧
    @ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.SumProductWith = @_root_.AuxNs3019.AuxNs6261.AuxNs2861.SumProductWithInternal ∧
    @ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ThreeSets = @_root_.AuxNs3019.AuxNs6261.AuxNs2861.ThreeSetsInternal ∧
    @ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ManyFoldWith = @_root_.AuxNs3019.AuxNs6261.AuxNs2861.ManyFoldWithInternal ∧
    @ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ManyTerms = @_root_.AuxNs3019.AuxNs6261.AuxNs2861.ManyTermsInternal :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option smartUnfolding false in
theorem AuxNs4189.aux_sym_1626 : ErdosSzemeredi.Statement = 
    ((type_of% @AuxNs3019.AuxNs6261.AuxNs2861.sumProduct_threeSets) ∧ (type_of% @AuxNs3019.AuxNs6261.AuxNs2861.sumProduct_manyTerms)) :=
  rfl

theorem AuxNs4189.aux_sym_8590 : ErdosSzemeredi.Statement :=
  AuxNs4189.aux_sym_1626.mpr ⟨AuxNs3019.AuxNs6261.AuxNs2861.sumProduct_threeSets, AuxNs3019.AuxNs6261.AuxNs2861.sumProduct_manyTerms⟩
