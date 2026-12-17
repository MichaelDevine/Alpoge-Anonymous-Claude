import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly119
import Proofs.IntermediateField.IntermediateFieldFinrankSubmodule14
import Proofs.IntermediateField.IntermediateFieldDerivationSubmoduleEqZero
set_option autoImplicit false

noncomputable section
namespace AuxNs2186.AuxNs4407.C
open aux_sym_9017 MvPowerSeries

theorem aux_sym_8227 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_8814 : aux_sym_9017.auxDef_11301) (aux_sym_7754 : aux_sym_9017.algHomCoeffSumDef) : AuxNs2186.C.auxDef_8106 := by
  intro k K _ _ _ _ hg n t D τ U T fg b cp E q hq i p
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k E
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 (hs.cardinalMk_eq_trdeg.trans hq)
  have hz := hs.comp_equiv e.symm
  have aux_sym_9634 := aux_lem_26887 (K := K) T.fg hz
  obtain ⟨D', f, -⟩ := (aux_sym_7649 k E aux_sym_9634 (Fin q) _ hz).1
  obtain ⟨τ', T'⟩ := (aux_sym_8814.1 k E aux_sym_9634 (Fin q) _ D' f).1
  refine aux_sym_4293 τ' T'.const (fg.pow i) (fun m u c => (aux_sym_8814.2 k E K T.fg hg q _ D' τ' U T' fg m u c).1) ?_
  rintro _ ⟨m, u, c, hu, rfl⟩ s0
  have aux_sym_5086 : (aux_decl_349 τ' u c).order = (aux_decl_349 τ u fun i => algebraMap E K (c i)).order := ENat.eq_of_forall_natCast_le_iff fun N => (AuxNs2641.alg_hom_iff_of_derivation_lem_3 aux_sym_7754 T T' u c).trans (AuxNs2641.alg_hom_iff_of_derivation_lem_3 aux_sym_7754 T T u _).symm
  exact aux_sym_5086 ▸ cp i p _ ⟨m, u, _, hu, rfl⟩ fun h => s0 (order_eq_top_iff.1 (aux_sym_5086.trans (order_eq_top_iff.2 h)))
end AuxNs2186.AuxNs4407.C
