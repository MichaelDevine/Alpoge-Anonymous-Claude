import Proofs.General.AuxLemmas429
import Proofs.Finset.SubgroupFinsetIff

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs96.aux_sym_8188.aux_sym_7357
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs96

theorem aux_lem_4828 (hV : auxDef_14202) : zmodFinsetDef_26 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_36607, -⟩ := hV
  intro σ _ _ q _ V I I' E₀ p h_step_51990 h_step_336 h_step_35869
  obtain ⟨⟨J, aux_sym_5952⟩, -⟩ := h_step_35869.1
  obtain ⟨g, K, hK, hex⟩ := aux_sym_1256.finset_exists_lem_3 (J \ I') (I ∪ I')
  have h_step_55918 := (aux_sym_1256.AuxNs4454.renaming hex).1
  have hdisj : Disjoint (J \ I' ∪ K) I' := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    rcases Finset.mem_union.1 hx with hx | hx
    · exact (Finset.mem_sdiff.1 hx).2 hx'
    · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_right _ hx'))
  have hfix : auxDef_1178 g V = V := funext fun α => aux_sym_1256.Renaming.eq_of_finset_lem_117 h_step_55918 hdisj (h_step_51990 α)
  have h_step_24901 := h_step_36607 q V E₀ p h_step_35869 (fun α => ⟨I', h_step_51990 α⟩) g
  rw [hfix] at h_step_24901
  refine ⟨fun α => aux_decl_574 g (E₀ α), h_step_24901, ?_⟩
  have hJ' : DependsOn (fun ω α => E₀ α ω) (((J ∩ I' ∪ J \ I' : Finset aux_sym_247)) : Set aux_sym_247) := by
    have e : J ∩ I' ∪ J \ I' = J := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [e]; exact aux_sym_5952
  have h_step_27322 : Disjoint (J ∩ I') (J \ I' ∪ K) := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    have h_step_29843 := (Finset.mem_inter.1 hx).2
    rcases Finset.mem_union.1 hx' with hx' | hx'
    · exact (Finset.mem_sdiff.1 hx').2 h_step_29843
    · exact hK hx' (Finset.mem_union_right _ (Finset.mem_union_right _ h_step_29843))
  have h_step_32633 : DependsOn (fun ω α => aux_decl_574 g (E₀ α) ω) (((J ∩ I' ∪ K : Finset aux_sym_247)) : Set aux_sym_247) :=
    aux_sym_1256.AuxNs4454.finset_lem hex h_step_27322 hJ'
  refine aux_sym_1256.of_finset_lem_76 h_step_32633 (aux_sym_1256.AuxNs811.of_finset_lem_354 I) ?_
  rw [Finset.disjoint_left] at hK h_step_336 ⊢
  intro x hx hxI
  rcases Finset.mem_union.1 hx with hx | hx
  · exact h_step_336 hxI (Finset.mem_inter.1 hx).2
  · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))

theorem aux_sym_4332 (hW : auxDef_8241) : finsetDef_180 := by
  obtain ⟨-, -, -, -, -, -, -, h_step_30786, hAnd, -⟩ := hW
  intro A d n S σ _ _ I F g y e p m m' hS hF
  refine h_step_30786 S (m + m') (m + m') _ _ (hAnd S m m' _ _ hS hF) le_rfl ?_
  rintro P - ⟨hSP, E, hE, hind⟩
  obtain ⟨w, hw, hd⟩ := hSP E hE
  refine ⟨σ → ZMod ((P : ℕ) ^ n), fun ω α => aux_decl_574 g⁻¹ (E α) ω, g⁻¹ • w, hind, ?_, ?_⟩
  · intro h hh
    have hT : aux_decl_574 (g * h * g⁻¹) (fun ω α => E α ω) = fun ω α => E α ω := by
      calc aux_decl_574 (g * h * g⁻¹) (fun ω α => E α ω) = aux_decl_574 g (aux_decl_574 h (aux_decl_574 g⁻¹ (fun ω α => E α ω))) := rfl
        _ = aux_decl_574 g (aux_decl_574 g⁻¹ (fun ω α => E α ω)) := congrArg (aux_decl_574 g) hh
        _ = aux_decl_574 (g * g⁻¹) (fun ω α => E α ω) := rfl
        _ = fun ω α => E α ω := by rw [mul_inv_cancel]; rfl
    have hfix : (g * h * g⁻¹) • w = w := hw _ fun α => funext fun ω => congrFun (congrFun hT ω) α
    calc h • g⁻¹ • w = g⁻¹ • ((g * h * g⁻¹) • w) := by rw [mul_smul, mul_smul, inv_smul_smul]
      _ = g⁻¹ • w := by rw [hfix]
  · have hr : A.auxDef_6224 P (g⁻¹ • y) = g⁻¹ • A.auxDef_6224 P y := aux_sym_279.aux_lem_31005 P g⁻¹ y
    rw [hr, _root_.dist_smul]
    exact hd

theorem aux_sym_4109 (hW : auxDef_8241) : auxDef_7800 := by
  obtain ⟨-, -, -, -, -, -, -, h_step_30786, -⟩ := hW
  intro A d n S σ _ _ F y e p m e' p' m' hS he hp hm
  refine h_step_30786 S m m' _ _ hS hm ?_
  intro P _ hq E hE
  obtain ⟨w, hw, hd⟩ := hq E ⟨hE.1, hE.2.trans hp⟩
  exact ⟨w, hw, hd.trans he⟩

theorem aux_lem_15483 : auxDef_9789 := fun hV _ => aux_lem_4828 hV
theorem aux_lem_4303 : auxDef_8133 := fun _ hW => aux_sym_4332 hW
theorem aux_lem_2113 : auxDef_13672 := fun _ hW => aux_sym_4109 hW

end aux_sym_5167.E.AuxNs96.aux_sym_8188.aux_sym_7357
