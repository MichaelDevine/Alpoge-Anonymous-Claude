import Proofs.Topology.ZmodEventuallyFilter2
import Proofs.Measure.MeasureFilterNnreal6

open Filter
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058

theorem aux_lem_11499 (comm : AuxNs1880) (aux_sym_10934 : zmodDef_115) (aux_sym_3124 : AuxNs2709) : zmodEventuallyFilterDef := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c t aux_sym_10208 N N' hc h_step_23599 hunif h_step_3933 h_step_3918 h_step_24539 h_step_29155
  obtain ⟨c', hc'⟩ := aux_sym_3124 p W Dg S U lam m hU hI ok o ho ι c aux_sym_10208 N' hc h_step_23599 hunif h_step_24539 h_step_29155
  have hC := comm p W Dg S U lam m hU hI ok o ho ι N N' h_step_3933 h_step_3918 h_step_24539 h_step_29155
  have hk := aux_sym_10934 p W Dg S U lam m hU hI ok o ho ι c aux_sym_10208 N N' hc h_step_23599 hunif h_step_3933 h_step_3918 h_step_24539 h_step_29155
  refine ⟨c' + c', hc'.mono fun D hD => ?_⟩
  have e : auxDef_10369 D t⁻¹ = (auxDef_10369 D t)⁻¹ := by simp [auxDef_10369]
  rw [e]
  exact AuxNs6226.aux_lem_20222 (Fact.out : p.Prime).ne_zero hC hk hD (auxDef_10369 D t)

end aux_sym_5167.aux_sym_10058.AuxNs4129
