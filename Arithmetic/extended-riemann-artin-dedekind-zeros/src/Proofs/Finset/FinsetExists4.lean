module

public import Proofs.Topology.ZmodPrimeFilter18
public import Proofs.Finset.FinsetCard39
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Topology.TendstoNhdsFilter25
public import Proofs.Submodule.SubmoduleZmodPrime8
public import Proofs.LinearMap.LinearMapZmodFilterIff
public import Proofs.Finset.SubgroupFinsetIff

@[expose] public section

noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs4096 aux_sym_4249.aux_sym_1256

namespace AuxNs4101

theorem aux_lem_3416 (p m : ℕ) (ι : ℕ ↪ ℕ) (L : Finset ℕ) (I : Finset aux_sym_247) :
    ∃ i ∉ L, aux_sym_6593 p m ι i ∉ I := by
  have fin : ((L : Set ℕ) ∪ (fun l => aux_sym_6593 p m ι l) ⁻¹' (I : Set aux_sym_247)).Finite :=
    L.finite_toSet.union (I.finite_toSet.preimage fun a _ b _ e => ι.injective (AuxNs1767.aux_lem_32138.1 e))
  obtain ⟨i, hi⟩ := fin.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Finset.mem_coe, Set.mem_preimage, not_or] at hi
  exact ⟨i, hi.1, hi.2⟩

theorem eq_of_finset_lem_227 {Γ : Type} {h : auxDef_4947} {I J : Finset aux_sym_247} (hI : Renaming h.1 I) (hd : Disjoint J I)
    {Z : aux_sym_1797 → Γ} (aux_sym_5944 : DependsOn Z (J : Set aux_sym_247)) : aux_decl_574 h Z = Z := by
  have symm := (AuxNs811.iff_of_finset_lem_51.1 (AuxNs1985.aux_lem_32080 hI)).1
  refine funext fun ω => aux_sym_5944 fun n hn => symm ω n ?_
  exact Finset.disjoint_left.1 hd hn

end AuxNs4101

open AuxNs4101 in
theorem aux_lem_8157 : AuxNs4101 := by
  intro p _ _ W m ι h L
  obtain ⟨I, hI⟩ := h.2
  obtain ⟨i, h_step_52682, h_step_50391⟩ := aux_lem_3416 p m ι L I
  have hd : Disjoint {aux_sym_6593 p m ι i} I := Finset.disjoint_singleton_left.2 h_step_50391
  refine ⟨i, h_step_52682, eq_of_finset_lem_227 hI hd (of_finset_lem_47 (Finset.mem_singleton_self _)), fun x hx => ?_⟩
  exact hx h I hI hd

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
