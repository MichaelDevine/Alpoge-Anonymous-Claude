module

public import Proofs.Topology.ZmodPrimeFilter18
public import Proofs.WittVector.WittZmodPrimeEq2
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Topology.TendstoNhdsFilter25

@[expose] public section

noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs4096 aux_sym_10207.AuxNs2450 aux_sym_10207.AuxNs2450.AuxNs4129
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_253)

namespace AuxNs4194

theorem finsupp_eq_of_zmod_lem_4 {p m : ℕ} (k : ℕ) (a : ZMod (p ^ (m + 1))) :
    (Finsupp.single k a : aux_sym_7019 p m) = a • aux_sym_253 k := by
  simp [aux_sym_253, Finsupp.smul_single]

end AuxNs4194

open AuxNs4152 AuxNs4194 in
theorem aux_lem_12085 : AuxNs4194 := by
  intro hD p _ m w
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => zmodListDef l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, zmodListDef, List.mem_map,
      List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    exact ⟨l, hl, c, finsupp_eq_of_zmod_lem_4 l _⟩
  · intro l
    rw [sum_eq_of_list_lem_14, Finset.sum_map_toList w.support fun i => wittListSumDef (zmodListDef (m := m) i (t i) (m + 1))]
    simp only [witt_finsupp_lem_2 _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
