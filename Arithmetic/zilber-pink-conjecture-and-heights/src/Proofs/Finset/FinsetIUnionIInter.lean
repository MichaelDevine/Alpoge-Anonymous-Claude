module

public import Proofs.Finset.SubgroupFinsetIff

import Proofs.Topology.TendstoNhdsFilterMem4

@[expose] public section

noncomputable section

namespace aux_sym_4249.aux_sym_1256.AuxNs811

open AuxNs355

variable {X : Type} [MulAction auxDef_4947 X]

def finsetDef_312 (X : Type) [MulAction auxDef_4947 X] (Q : auxDef_4947 → Finset aux_sym_247 → Prop) (J : Finset aux_sym_247) : Set X :=
  {y | ∀ (g : auxDef_4947) (I' : Finset aux_sym_247), Q g I' → Renaming g.1 I' → Disjoint I' J → g • y = y}

theorem mono_of_finset_lem (Q : auxDef_4947 → Finset aux_sym_247 → Prop) : Monotone (finsetDef_312 X Q) :=
  fun _ _ hle _ hy g I' hq hg hoff => hy g I' hq hg (Finset.disjoint_of_subset_right hle hoff)

def finsetDef_211 (Q : auxDef_4947 → Finset aux_sym_247 → Prop) (A : Finset aux_sym_247) : Prop :=
  ∀ (σ g : auxDef_4947) (S I' I'' : Finset aux_sym_247), Renaming σ.1 S → Disjoint A S →
    (∀ B ⊆ A, Disjoint B I' → Disjoint B I'') → Q g I' → Q (σ⁻¹ * g * σ) I''

theorem aux_eq_lem_13541 {σ g : auxDef_4947} {y : X} (h : (σ⁻¹ * g * σ) • y = y) : g • σ • y = σ • y := by
  rw [smul_smul, show g * σ = σ * (σ⁻¹ * g * σ) by group, mul_smul, h]

theorem mem_of_finset_lem_100 {Q : auxDef_4947 → Finset aux_sym_247 → Prop} {A J J' : Finset aux_sym_247} (hQ : finsetDef_211 Q A)
    {σ : auxDef_4947} (hσ : AuxNs4454 σ J J') (hA : Disjoint A (J ∪ J')) {y : X} (hy : y ∈ finsetDef_312 X Q J) :
    σ • y ∈ finsetDef_312 X Q J' := by
  intro g I' hq hg hoff
  obtain ⟨I'', h_step_53395, aux_sym_5952, hAI⟩ := exists_of_finset_lem_9 hσ hg
  exact aux_eq_lem_13541 (hy _ I''
    (hQ σ g _ I' I'' hσ.renaming.1 hA (fun B hB => hAI B (hA.mono_left hB)) hq) h_step_53395 (aux_sym_5952 hoff))

variable [MetricSpace X] [AuxNs355 X] [IsIsometricSMul auxDef_4947 X]

theorem of_finset_lem_329 {o : X} (ho : ∀ g : auxDef_4947, g • o = o) (Q : auxDef_4947 → Finset aux_sym_247 → Prop)
    (J : Finset aux_sym_247) : AuxNs2133 (finsetDef_312 X Q J) := by
  have h_step_10179 : finsetDef_312 X Q J = ⋂ (g) (I') (_ : Q g I' ∧ Renaming g.1 I' ∧ Disjoint I' J),
      {y : X | g • y = y} := by
    ext; simp [finsetDef_312]
  rw [h_step_10179]
  exact ⟨isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (isometry_smul X g).continuous continuous_id,
    AuxNs2188.i_inter_lem fun g => AuxNs2188.i_inter_lem fun _ => AuxNs2188.i_inter_lem fun _ =>
      aux_eq_lem_14951 (isometry_smul X g) isometry_id, ⟨o, by simp [ho]⟩⟩

theorem eq_of_finset_lem_201 {o : X} (ho : ∀ g : auxDef_4947, g • o = o) {Q : auxDef_4947 → Finset aux_sym_247 → Prop}
    {A : Finset aux_sym_247} (hQ : finsetDef_211 Q A) {u : X}
    (hu : ∀ (g : auxDef_4947) (I' : Finset aux_sym_247), Renaming g.1 I' → Disjoint A I' → g • u = u)
    {J : Finset aux_sym_247} (aux_sym_5952 : Disjoint J A) : proj (finsetDef_312 X Q J) u = proj (finsetDef_312 X Q ∅) u := by
  have cc := of_finset_lem_329 ho Q
  set D : Set X := ⋃ K : Finset aux_sym_247, finsetDef_312 X Q (K \ A)
  have hD := (tendsto_nhds_lem_84 (fun K => cc (K \ A))
    (fun _ _ h => mono_of_finset_lem Q (Finset.sdiff_subset_sdiff h le_rfl)) u).1
  have hsub : ∀ K, Disjoint K A → finsetDef_312 X Q K ⊆ D := fun K hK y hy =>
    Set.mem_iUnion.2 ⟨K, by rwa [Finset.sdiff_eq_self_of_disjoint hK]⟩
  have aux_sym_7472 : proj (closure D) u ∈ finsetDef_312 X Q ∅ := by
    intro g I' hq hg _
    refine mem_of_dist_lem hD (isClosed_eq (isometry_smul X g).continuous continuous_id) u ?_
    rintro y ⟨_, ⟨K, rfl⟩, hy⟩
    obtain ⟨σ, K', hK', hσ⟩ := finset_exists_lem_3 (K \ A) (A ∪ I')
    simp only [Finset.disjoint_union_right] at hK'
    have hA : Disjoint A (K \ A ∪ K') :=
      Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff, hK'.2.1.symm⟩
    have hmem := mem_of_finset_lem_100 hQ hσ hA hy
    refine ⟨σ • y, hsub K' hK'.2.1 hmem, hmem g I' hq hg hK'.2.2.symm, ?_⟩
    conv_lhs => rw [← hu σ _ hσ.renaming.1 hA, dist_smul]
  have key : ∀ K, Disjoint K A → proj (finsetDef_312 X Q K) u = proj (closure D) u := fun K hK =>
    aux_eq_lem_4651 (cc K) hD ((hsub K hK).trans subset_closure)
      (mono_of_finset_lem Q (Finset.empty_subset K) aux_sym_7472)
  rw [key J aux_sym_5952, key ∅ (Finset.disjoint_empty_left A)]

end aux_sym_4249.aux_sym_1256.AuxNs811
