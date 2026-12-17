import Proofs.NumberField.NumberFieldMvpolyMatrix128
import Proofs.Matrix.MatrixSubmoduleLinearMapSubset
import Proofs.Matrix.MatrixFinrankSubfieldEq

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.aux_sym_305
open aux_sym_6671 AuxNs1671 Set
open AuxNs383.aux_sym_5238 (aux_subset_lem_65 aux_eq_lem_2910 aux_eq_lem_3999 aux_subset_lem_38 aux_eq_lem_5853)

theorem aux_decl_279 (a : AuxStruct182) (aux_sym_3798 : auxDef_4049) (aux_sym_10261 : auxDef_369) (l1 : finrankDef_40) (emb : auxDef_6233) (h_step_21256 : AuxNs3028) (aux_sym_3015 : auxDef_6503) (aut : AuxNs1671.auxDef_11238) (aux_sym_6886 : auxDef_8653) (grp : auxDef_14198)
    (aux_sym_1796 : auxDef_8021) (aux_sym_1389 : auxDef_11117) (aux_sym_6591 : auxDef_14252) (mod : auxDef_4306) (alg : auxDef_11638) (aux_sym_10135 : finrankSubfieldComplexDef) : auxDef_6004 := fun n D μ₀ p Γ C a' h V v => by
  have c := AuxNs30.aux_sym_822 aux_sym_3015 aut p
  have n1 := a.G.f.fld_1254
  obtain ⟨Γ₀, a₀, n₁, n₀, k, du⟩ := aux_sym_3462 a aux_sym_3798 aux_sym_10261 l1 emb h_step_21256 aux_sym_6886 grp aux_sym_1796 aux_sym_1389 mod alg aux_sym_10135 p
  obtain ⟨Λ, l, b, nm⟩ := (aut _ D μ₀ p).2.2 Γ Γ₀ a' a₀
  have c₁ := AuxStruct23.AuxNs334 aut aux_sym_6886 p a₀ b (l.trans inf_le_right) nm
  have c₁' := AuxStruct23.AuxNs334 aut aux_sym_6886 p a' b (l.trans inf_le_left) nm
  have c₀ := AuxStruct23.AuxNs334 (D := D.aux_decl_417) aut aux_sym_6886 p a₀ b (l.trans inf_le_right) nm
  have h_step_49064 := AuxStruct23.AuxNs334 (D := D.aux_decl_417) aut aux_sym_6886 p a' b (l.trans inf_le_left) nm
  have o₁ := c₁.aux_sym_3806 n₁.wf n₁.bdd
  have h_step_41578 := c₀.aux_sym_3806 n₀.wf n₀.bdd
  have st := c.aux_lem_15976 a'
  have aux_sym_6265 : V ⊆ AuxNs1671.aux_sym_94 D μ₀ := aux_subset_lem_65 (𝓕 := AuxNs1671.aux_sym_4531 D μ₀ Γ) v
  obtain ⟨v0, v1⟩ := (st V).1 v
  obtain ⟨⟨δ, h1⟩, h2⟩ := h V v0
  have op : ∀ W, aux_sym_4123 D μ₀ Γ V W → aux_sym_4123 D.aux_decl_417 μ₀ Γ V W := fun W o => aux_lem_6894 (X := AuxNs1671.aux_sym_94 D μ₀) (𝓕 := AuxNs1671.aux_sym_4531 D.aux_decl_417 μ₀ Γ)
    (𝓖 := AuxNs1671.aux_sym_4531 D μ₀ Γ) (aux_sym_5458 := AuxNs1671.AuxNs5216 D.aux_decl_417 μ₀ Γ) (AuxNs4330 := AuxNs1671.AuxNs5216 D μ₀ Γ) (c := k) (fun W w => ((st W).1 w).1)
    (fun _ => aux_decl_809 c a') (fun W w => by
      obtain ⟨Y, y, rfl⟩ := aux_eq_lem_5853 c₁'.cl n1 o₁ c₁'.act c₁'.aux_sym_6762 w
      have aux_sym_3129 := aux_decl_809 c b y
      exact ⟨(aux_eq_lem_2910 h_step_49064.cl n1 h_step_41578 h_step_49064.act h_step_49064.aux_sym_6762 aux_sym_3129).trans ((aux_eq_lem_2910 c₀.cl n1 h_step_41578 c₀.act c₀.aux_sym_6762 aux_sym_3129).symm.trans
        ((du _ (c₁.aux_sym_60 y).1 (c₀.aux_sym_60 aux_sym_3129)).trans (congrArg (· + k) ((aux_eq_lem_2910 c₁.cl n1 o₁ c₁.act c₁.aux_sym_6762 y).trans
          (aux_eq_lem_2910 c₁'.cl n1 o₁ c₁'.act c₁'.aux_sym_6762 y).symm)))), h_step_41578.bdd.mono ((aux_eq_lem_3999 h_step_49064.cl n1 h_step_41578 h_step_49064.act h_step_49064.aux_sym_6762
            (AuxNs383.aux_sym_5238.aux_eq_lem_3367 h_step_49064.act (aux_subset_lem_65 y.1)).subset).subset.trans (aux_subset_lem_38 (aux_subset_lem_65 w.1)))⟩)
    ⟨⊤, fun _ _ _ _ => trivial, le_top, ⟨μ₀, aux_sym_5862.ge (mem_connectedComponentIn p)⟩, by
      rw [aux_sym_5862, ((st (AuxNs1671.aux_sym_94 D μ₀)).1 ⟨∅, empty_subset _, by simp⟩).2]⟩
    (fun S s => ⟨aux_lem_26030 aut p s, aux_sym_6591 _ D μ₀ p Γ S a' s⟩)
    (fun S W s w l => w.2.1.elim fun μ m => aux_lem_14341 aut p a' s (AuxStruct23.aux_lem_728 ((st W).1 w.1).2) m (aux_subset_lem_65 w.1 m) l) v o
  refine ⟨⟨δ, (aux_subset_lem_160 (D := D) (μ₀ := μ₀)).antisymm (aux_subset_lem_105 aux_sym_6265 (AuxStruct23.aux_lem_728 v1) subset_rfl) ▸ aux_lem_13877 c h1⟩, fun δ t => ?_⟩
  obtain ⟨f1, f2, aux_sym_2616⟩ := h2 δ (aux_lem_21834 t)
  refine ⟨f1.subset op, (Set.ncard_le_ncard op f1).trans f2, fun W o => ?_⟩
  obtain ⟨Z, aux_sym_7014, aux_sym_619⟩ := aux_sym_2616 W (op W o)
  exact ⟨_, aux_lem_13877 c aux_sym_7014, ⟨o.1, aux_subset_lem_105 (o.2.1.trans aux_sym_6265) (AuxStruct23.aux_lem_728 ((st W).1 o.1.1).2) aux_sym_619.1.2⟩,
    fun Y y l => aux_sym_619.2 ⟨aux_decl_809 c a' y.1, y.2.trans aux_subset_lem_160⟩ l⟩

end AuxNs5875.aux_sym_305
