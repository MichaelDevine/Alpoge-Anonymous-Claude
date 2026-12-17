module

public import Proofs.WittVector.WittPrimeFilter3
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Topology.TendstoNhdsFilter25

@[expose] public section

noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_10207.AuxNs2450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253)

namespace AuxNs5778

variable {p m : ℕ}

theorem aux_eq_lem_9919 {g : aux_sym_2902 p m} {i : ℕ} {a : aux_sym_7019 p m} (h0 : a 0 = 0) (hi : a i = 0) (hg : auxDef_2442 g i) :
    g.1 a = a := by
  conv_lhs => rw [← Finsupp.sum_single a]
  rw [map_finsuppSum]
  conv_rhs => rw [← Finsupp.sum_single a]
  refine Finsupp.sum_congr fun l hl => ?_
  have h_step_17229 : l ≠ 0 := fun e => Finsupp.mem_support_iff.1 hl (e ▸ h0)
  have hli : l ≠ i := fun e => Finsupp.mem_support_iff.1 hl (e ▸ hi)
  have hs : Finsupp.single l (a l) = a l • aux_sym_253 (p := p) (j := m) l := by simp [aux_sym_253]
  rw [hs, map_smul, hg l, Equiv.swap_apply_of_ne_of_ne h_step_17229 hli]

theorem aux_eq_lem_5195 {g : aux_sym_2902 p m} {i : ℕ} {a : aux_sym_7019 p m} (h0 : a 0 = 0) (hi : a i = 0) (hg : auxDef_2442 g i) (j : ℕ) :
    aux_sym_192 g (aux_decl_292 a j) = aux_decl_292 a j := by
  rw [aux_sym_192, aux_decl_292, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe, map_smul, aux_eq_lem_9919 h0 hi hg]

end AuxNs5778

theorem aux_lem_10333 : AuxNs5778 := by
  intro p _ m Ω κ X g i a j h0 hi hg
  rw [X.aux_eq_lem_3935 g (Or.inl (aux_lem_21026 a j)), AuxNs5778.aux_eq_lem_5195 h0 hi hg]

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
