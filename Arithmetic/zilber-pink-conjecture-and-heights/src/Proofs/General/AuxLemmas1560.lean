import Proofs.Scheme.SchemeSubgroupComplex
import Proofs.Complex.SubgroupComplexFinsetLe

set_option autoImplicit false
namespace aux_sym_6671.AuxNs165
open Set aux_sym_9078.F AuxNs383.aux_sym_5238 AuxNs3591

theorem aux_lem_18968 : auxDef_11573 := fun n1 A G _ a Λ X 𝓕 𝓕' aux_sym_1043 h_step_11405 c n s1 s2 aux_sym_7098 => by
  have aux_sym_3724 := fun {W} (w : aux_sym_9078.F.auxDef_14139 X 𝓕 W) => aux_eq_lem_9587 c.cl n1 n c.act c.aux_sym_6762 (fun S u γ _ => s1 S u γ) s2 aux_sym_7098 w
  have := c.fin
  have m : ∀ 𝒦 : Set (Set A), (∀ V ∈ 𝒦, (∀ γ, a γ '' V ∈ 𝒦) ∧ ∀ V' ∈ 𝒦, V ∩ V' ∈ 𝒦) → ∀ V ∈ 𝒦, ∀ s : Set (G ⧸ Λ),
      aux_sym_8227 a V s ∈ 𝒦 := fun 𝒦 k V v s => by
    induction s, s.toFinite using Set.Finite.induction_on with
    | empty => rwa [aux_sym_8227, biInter_empty, inter_univ]
    | insert _ _ ih => rw [aux_sym_8227, biInter_insert, inter_left_comm]; exact (k _ ((k V v).1 _)).2 _ ih
  have aux_sym_9323 := fun {W} (w : aux_sym_9078.F.auxDef_14139 X 𝓕 W) => aux_sym_11011 c.act (aux_subset_lem_65 w.1)
  refine ⟨fun V W => aux_sym_9054 c n1 n aux_sym_3724, fun 𝒦 k V v W w => have i := m 𝒦 (fun V v => (k V v).2) V v _
    ⟨_, i, up c n1 n aux_sym_3724 (k V v).1 (k _ i).1 w⟩, fun Z W z w h => ⟨⟨w, (aux_sym_9323 w).trans h.1.2⟩, fun Y y l => c.strict n.wf w.1 y.1 l
      ((aux_sym_9323 y.1).trans (h.2 ⟨c.aux_sym_60 y.1, (aux_lem_3310 y.2).trans ((c.cl Z).1 z).2.subset⟩ (aux_lem_3310 l)))⟩, fun Z W z h =>
    ⟨{q | W ⊆ aux_sym_4070 a Z q}, ⟨c.aux_sym_60 h.1.1, aux_lem_3310 (subset_inter h.1.2 (subset_iInter₂ fun _ u => u))⟩, fun Y' y l => ?_⟩⟩
  obtain ⟨Y, aux_sym_2778, y2, rfl⟩ := aux_eq_lem_383 c.cl n1 n c.act c.aux_sym_6762 y.1
    (m {V | aux_sym_9078.F.aux_sym_223 X 𝓕 V} (fun V v => ⟨c.mv V v, fun V' => (n1 A X 𝓕 n).1 V V' v⟩) Z z _) y.2
  obtain ⟨γ, t, b⟩ := aux_mem_lem_133 n1 n c.aux_sym_6762 h.1.1 aux_sym_2778.1 ((aux_sym_9323 h.1.1).trans l)
  exact (aux_eq_lem_1146 c.act t (aux_subset_lem_65 aux_sym_2778.1)).superset.trans
    (aux_lem_3310 (h.2 ⟨aux_lem_12374 c.act c.aux_sym_6762 t aux_sym_2778, aux_decl_16 c z h.1.2 b y2⟩ b))

end aux_sym_6671.AuxNs165
