module

public import Proofs.Finset.FinsetIff2
import Proofs.Topology.TendstoNhdsFilterMem

@[expose] public section

noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs811
open AuxNs355

variable {X : Type} [MulAction auxDef_4947 X]

def finsetDef_312 (X : Type) [MulAction auxDef_4947 X] (Q : auxDef_4947 → Finset aux_sym_247 → Prop) (J : Finset aux_sym_247) : Set X :=
  {y | ∀ (g : auxDef_4947) (I' : Finset aux_sym_247), Q g I' → Renaming g.1 I' → Disjoint I' J → g • y = y}

theorem mono_of_finset_lem (Q : auxDef_4947 → Finset aux_sym_247 → Prop) : Monotone (finsetDef_312 X Q) :=
  fun _ _ aux_sym_5952 _ hy g I' hQ hg hd => hy g I' hQ hg (hd.mono_right aux_sym_5952)

def finsetDef_211 (Q : auxDef_4947 → Finset aux_sym_247 → Prop) (A : Finset aux_sym_247) : Prop :=
  ∀ (σ g : auxDef_4947) (S I' I'' : Finset aux_sym_247), Renaming σ.1 S → Disjoint A S →
    (∀ B ⊆ A, Disjoint B I' → Disjoint B I'') → Q g I' → Q (σ⁻¹ * g * σ) I''

theorem aux_eq_lem_13541 {σ g : auxDef_4947} {y : X} (h : (σ⁻¹ * g * σ) • y = y) : g • σ • y = σ • y := by
  rw [← mul_smul, ← mul_inv_cancel_left σ (g * σ), mul_smul, ← mul_assoc, h]

theorem mem_of_finset_lem_100 {Q : auxDef_4947 → Finset aux_sym_247 → Prop} {A J J' : Finset aux_sym_247} (hQ : finsetDef_211 Q A) {σ : auxDef_4947}
    (hσ : AuxNs4454 σ J J') (hA : Disjoint A (J ∪ J')) {y : X} (hy : y ∈ finsetDef_312 X Q J) : σ • y ∈ finsetDef_312 X Q J' := by
  intro g I' q hg hd
  obtain ⟨I'', hg', aux_sym_5952, hB⟩ := exists_of_finset_lem_9 hσ hg
  exact aux_eq_lem_13541 (hy _ I'' (hQ σ g _ I' I'' hσ.renaming.1 hA (fun B hBA => hB B (hA.mono_left hBA)) q)
    hg' (aux_sym_5952 hd))

variable [MetricSpace X] [AuxNs355 X] [IsIsometricSMul auxDef_4947 X]

theorem of_finset_lem_329 {o : X} (ho : ∀ g : auxDef_4947, g • o = o) (Q : auxDef_4947 → Finset aux_sym_247 → Prop) (J : Finset aux_sym_247) :
    AuxNs2133 (finsetDef_312 X Q J) := by
  refine ⟨?_, fun x hx y hy t ht g I' q hg hd => ?_, o, fun g _ _ _ _ => ho g⟩
  · simp only [finsetDef_312, Set.ofPred_forall]
    refine isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_eq (isometry_smul X g).continuous continuous_id
  · rw [aux_eq_lem_12994 g x y ht, hx g I' q hg hd, hy g I' q hg hd]

theorem eq_of_finset_lem_201 {o : X} (ho : ∀ g : auxDef_4947, g • o = o) {Q : auxDef_4947 → Finset aux_sym_247 → Prop} {A : Finset aux_sym_247}
    (hQ : finsetDef_211 Q A) {u : X}
    (hu : ∀ (g : auxDef_4947) (I' : Finset aux_sym_247), Renaming g.1 I' → Disjoint A I' → g • u = u)
    {J : Finset aux_sym_247} (aux_sym_5952 : Disjoint J A) : proj (finsetDef_312 X Q J) u = proj (finsetDef_312 X Q ∅) u := by
  have cc := of_finset_lem_329 ho Q
  let D : Set X := ⋃ J : Finset aux_sym_247, finsetDef_312 X Q (J \ A)
  have hD : AuxNs2133 (closure D) :=
    (tendsto_nhds_lem_84 (fun J => cc (J \ A))
      (fun _ _ h => mono_of_finset_lem Q (Finset.sdiff_subset_sdiff h le_rfl)) u).1
  have sub : ∀ J, Disjoint J A → finsetDef_312 X Q J ⊆ D := fun J aux_sym_5952 =>
    Set.subset_iUnion_of_subset J (by rw [Finset.sdiff_eq_self_of_disjoint aux_sym_5952])
  have fixed : proj (closure D) u ∈ finsetDef_312 X Q ∅ := fun g I' q hg _ => by
    refine mem_of_dist_lem (L := {y | g • y = y}) hD
      (isClosed_eq (isometry_smul X g).continuous continuous_id) u fun y hy => ?_
    obtain ⟨J, hy⟩ := Set.mem_iUnion.1 hy
    obtain ⟨σ, J', aux_sym_2695, hσ⟩ := finset_exists_lem_3 (J \ A) (A ∪ I')
    simp only [Finset.disjoint_union_right] at aux_sym_2695
    have hA : Disjoint A (J \ A ∪ J') := Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff, aux_sym_2695.2.1.symm⟩
    have mem := mem_of_finset_lem_100 hQ hσ hA hy
    refine ⟨σ • y, sub J' aux_sym_2695.2.1 mem, mem g I' q hg aux_sym_2695.2.2.symm, le_of_eq ?_⟩
    rw [← dist_smul σ u y, hu σ _ hσ.renaming.1 hA]
  have aux_sym_1626 : ∀ J, Disjoint J A → proj (finsetDef_312 X Q J) u = proj (closure D) u := fun J aux_sym_5952 =>
    aux_eq_lem_4651 (cc J) hD ((sub J aux_sym_5952).trans subset_closure) (mono_of_finset_lem Q (Finset.empty_subset J) fixed)
  rw [aux_sym_1626 J aux_sym_5952, aux_sym_1626 ∅ (Finset.disjoint_empty_left A)]

end aux_sym_4249.aux_sym_1256.AuxNs811
