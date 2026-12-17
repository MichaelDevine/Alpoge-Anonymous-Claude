import Proofs.Metric.ZmodDistSqrt2
import Proofs.Finset.FinsetIff2
import Proofs.General.AuxLemmas1326
import Proofs.General.AuxLemmas1340

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxNs114
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

theorem aux_sym_2294 (hV : auxDef_14097) : zmodFinsetDef_30 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_36607, -⟩ := hV
  intro σ _ _ q _ V I I' E₀ p h_step_51990 h_step_336 h_step_35869
  obtain ⟨⟨J, aux_sym_5952⟩, -⟩ := h_step_35869.1
  obtain ⟨g, K, hK, hex⟩ := aux_sym_1256.finset_exists_lem_3 (J \ I') (I ∪ I')
  obtain ⟨-, hKI, h_step_18270⟩ : Disjoint K (J \ I') ∧ Disjoint K I ∧ Disjoint K I' := by
    simpa [Finset.disjoint_union_right] using hK
  have hfix : auxDef_14037 g V = V := funext fun α =>
    aux_sym_1256.Renaming.eq_of_finset_lem_117 (aux_sym_1256.AuxNs4454.renaming hex).1
      (Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint, h_step_18270⟩) (h_step_51990 α)
  have h_step_24901 := h_step_36607 q V E₀ p h_step_35869 (fun α => ⟨I', h_step_51990 α⟩) g
  rw [hfix] at h_step_24901
  refine ⟨fun α => aux_decl_574 g (E₀ α), h_step_24901, ?_⟩
  have hJ' : DependsOn (fun ω α => E₀ α ω) ((J ∩ I' ∪ J \ I' : Finset aux_sym_247) : Set aux_sym_247) := by
    rwa [Finset.union_comm, Finset.sdiff_union_inter]
  have h_step_27322 : Disjoint (J ∩ I') (J \ I' ∪ K) :=
    Finset.disjoint_union_right.2
      ⟨(Finset.disjoint_sdiff_inter J I').symm, (h_step_18270.mono_right Finset.inter_subset_right).symm⟩
  refine aux_sym_1256.of_finset_lem_76 (aux_sym_1256.AuxNs4454.finset_lem hex h_step_27322 hJ')
    (aux_sym_1256.AuxNs811.of_finset_lem_354 I) ?_
  exact Finset.disjoint_union_left.2
    ⟨h_step_336.symm.mono_left Finset.inter_subset_right, hKI⟩

theorem aux_lem_4986 (hW : auxDef_9534) : finsetDef_143 := by
  obtain ⟨-, -, -, -, -, -, -, h_step_30786, hAnd, -⟩ := hW
  intro A d n S σ _ _ I F g y e p m m' hS hF
  refine h_step_30786 S (m + m') (m + m') _ _ (hAnd S m m' _ _ hS hF) le_rfl ?_
  rintro P - ⟨hSP, E, hE, hind⟩
  obtain ⟨w, hw, hd⟩ := hSP E hE
  refine ⟨σ → ZMod ((P : ℕ) ^ n), fun ω α => aux_decl_574 g⁻¹ (E α) ω, g⁻¹ • w, hind, fun h hh => ?_, ?_⟩
  · have hT : aux_decl_574 (g * h * g⁻¹) (fun ω α => E α ω) = fun ω α => E α ω := by
      calc aux_decl_574 (g * h * g⁻¹) (fun ω α => E α ω)
          = aux_decl_574 g (aux_decl_574 h (aux_decl_574 g⁻¹ (fun ω α => E α ω))) := rfl
        _ = aux_decl_574 (g * g⁻¹) (fun ω α => E α ω) := congrArg (aux_decl_574 g) hh
        _ = fun ω α => E α ω := by rw [mul_inv_cancel]; rfl
    calc h • g⁻¹ • w = g⁻¹ • ((g * h * g⁻¹) • w) := by rw [mul_smul, mul_smul, inv_smul_smul]
      _ = g⁻¹ • w := by rw [hw _ fun α => funext fun ω => congrFun (congrFun hT ω) α]
  · have hr : A.auxDef_6224 P (g⁻¹ • y) = g⁻¹ • A.auxDef_6224 P y := aux_sym_279.aux_lem_31005 P g⁻¹ y
    rw [hr, _root_.dist_smul]
    exact hd

theorem aux_sym_4109 (hW : auxDef_9534) : auxDef_7800 := by
  obtain ⟨-, -, -, -, -, -, -, h_step_30786, -⟩ := hW
  intro A d n S σ _ _ F y e p m e' p' m' hS he hp hm
  refine h_step_30786 S m m' _ _ hS hm fun P _ hq E hE => ?_
  obtain ⟨w, hw, hd⟩ := hq E ⟨hE.1, hE.2.trans hp⟩
  exact ⟨w, hw, hd.trans he⟩

end aux_sym_4781.AuxNs114
