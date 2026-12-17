import Proofs.Metric.ZmodPrimeDist9

noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256

theorem aux_lem_7147 : auxDef_7960 := by
  intro Γ Δ Θ T Z E h hE
  obtain ⟨I, hI⟩ := (h.1.aux_sym_352 h.2.1).aux_sym_352 hE
  have aux_sym_3391 : DependsOn T (I : Set aux_sym_247) := fun _ _ e => congrArg (fun x => x.1.1) (hI e)
  have aux_sym_5989 : DependsOn Z (I : Set aux_sym_247) := fun _ _ e => congrArg (fun x => x.1.2) (hI e)
  have h_step_4129 : DependsOn (aux_sym_352 E T) (I : Set aux_sym_247) := fun _ _ e =>
    Prod.ext (congrArg Prod.snd (hI e)) (congrArg (fun x => x.1.1) (hI e))
  obtain ⟨σ, I', aux_sym_2695, hσ⟩ := finset_exists_lem_3 I ∅
  have h_step_31400 : DependsOn (aux_decl_574 σ Z) (I' : Set aux_sym_247) := by
    simpa using hσ.finset_lem (Finset.disjoint_empty_left _) (Z := Z) (by simpa using aux_sym_5989)
  have aux_sym_9193 : Disjoint I I' := (aux_sym_2695.mono_right Finset.subset_union_left).symm
  have law : AuxNs2429 (aux_sym_352 T (aux_decl_574 σ Z)) (aux_sym_352 T Z) :=
    aux_sym_1069.aux_lem_3397 (of_finset_lem_76 aux_sym_3391 h_step_31400 aux_sym_9193) h (fun _ => rfl)
      (aux_sym_1069.aux_lem_28442 h.2.1 σ)
  obtain ⟨g, hg⟩ := conj' (h.1.aux_sym_352 (h.2.1.aux_decl_574 σ)) (h.1.aux_sym_352 h.2.1) law
  have hT : aux_decl_574 g T = T := congrArg (fun W ω => (W ω).1) hg
  have aux_sym_5944 : aux_decl_574 g (aux_decl_574 σ Z) = Z := congrArg (fun W ω => (W ω).2) hg
  refine ⟨g, hT, ?_⟩
  have key := (of_finset_lem_76 h_step_4129 h_step_31400 aux_sym_9193).aux_decl_574 g
  rwa [show aux_decl_574 g (aux_sym_352 E T) = aux_sym_352 (aux_decl_574 g E) (aux_decl_574 g T) from rfl, hT, aux_sym_5944] at key

end aux_sym_5167.E.AuxNs6906
