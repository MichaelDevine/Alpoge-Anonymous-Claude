module

public import Proofs.Measure.MeasureSubgroupFilter3

@[expose] public section

noncomputable section
namespace aux_sym_4249
namespace SubgroupFinsetNs2

theorem eq_of_finset_lem_20 {g : Equiv.Perm (auxDef_77 aux_sym_247)} {S : Finset aux_sym_247} (hg : Renaming g S) (ω : auxDef_77 aux_sym_247)
    {n : aux_sym_247} (hn : n ∉ S) : g ω n = ω n := congrFun (hg.1 ω) ⟨n, hn⟩

theorem of_finset_lem_128 {g : Equiv.Perm (auxDef_77 aux_sym_247)} {S I : Finset aux_sym_247} (hg : Renaming g S)
    (hd : Disjoint S I) (ω : auxDef_77 aux_sym_247) : aux_sym_3124 I (g ω) ω :=
  funext fun n => eq_of_finset_lem_20 hg ω (Finset.disjoint_right.1 hd n.2)

private theorem eq_of_finset_lem_107 {g h : Equiv.Perm (auxDef_77 aux_sym_247)} {S T : Finset aux_sym_247} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) (ω : auxDef_77 aux_sym_247) {n : aux_sym_247} (hn : n ∉ T) :
    g (h ω) n = h (g ω) n := by
  rw [eq_of_finset_lem_20 hh _ hn]
  by_cases hS : n ∈ S
  · exact congrFun (hg.2 _ _ (of_finset_lem_128 hh hd.symm ω)) ⟨n, hS⟩
  · rw [eq_of_finset_lem_20 hg _ hS, eq_of_finset_lem_20 hg _ hS, eq_of_finset_lem_20 hh _ hn]

theorem eq_of_finset_lem_342 {g h : Equiv.Perm (auxDef_77 aux_sym_247)} {S T : Finset aux_sym_247} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) : g * h = h * g := by
  ext1 ω
  funext n
  by_cases hn : n ∈ T
  · exact (eq_of_finset_lem_107 hh hg hd.symm ω (Finset.disjoint_right.1 hd hn)).symm
  · exact eq_of_finset_lem_107 hg hh hd ω hn

theorem aux_lem_32196 {s g : Equiv.Perm (auxDef_77 aux_sym_247)} {T T' : Finset aux_sym_247} (hg : Renaming g T)
    (h_step_20624 : (aux_sym_3124 T).move s = aux_sym_3124 T') (hoff : (aux_sym_90 T).move s = aux_sym_90 T') : Renaming (s * g * s⁻¹) T' := by
  rw [Renaming, ← h_step_20624, ← hoff]
  refine ⟨fun ω => ?_, fun ω ω' hω => ?_⟩
  · change aux_sym_90 T (s.symm (s (g (s.symm ω)))) (s.symm ω)
    rw [s.symm_apply_apply]
    exact hg.1 _
  · change aux_sym_3124 T (s.symm (s (g (s.symm ω)))) (s.symm (s (g (s.symm ω'))))
    rw [s.symm_apply_apply, s.symm_apply_apply]
    exact hg.2 _ _ hω

theorem aux_le_lem_6321 {I J : Finset aux_sym_247} (h : I ⊆ J) : aux_sym_3124 J ≤ aux_sym_3124 I :=
  fun _ _ e => funext fun n => congrFun e ⟨n, h n.2⟩

theorem aux_le_lem_5082 {Z Z' : aux_sym_384 aux_sym_247} (h : Z ≤ Z') : aux_sym_472 Z ≤ aux_sym_472 Z' := fun _ hg ω => h (hg ω)

variable (I I' : Finset aux_sym_247)

def aux_decl_445 (S : Finset aux_sym_247) : Subgroup (aux_sym_4202 aux_sym_247) :=
  aux_sym_472 (aux_sym_3124 (I ∩ I')) ⊓ (subgroupFinsetDef_3 (S \ (I \ I'))).subgroupOf (aux_sym_4202 aux_sym_247)

variable {I I'}

theorem iff_of_finset_lem_13 {S : Finset aux_sym_247} {g : aux_sym_4202 aux_sym_247} :
    g ∈ aux_decl_445 I I' S ↔ g ∈ aux_sym_472 (aux_sym_3124 (I ∩ I')) ∧ Renaming g.1 (S \ (I \ I')) := Iff.rfl

theorem aux_mono_lem_114 : Monotone (aux_decl_445 I I') := fun _ _ h _ hg =>
  iff_of_finset_lem_13.2 ⟨hg.1, (iff_of_finset_lem_13.1 hg).2.mono (Finset.sdiff_subset_sdiff_left _ h)⟩

theorem le_of_finset_lem_126 (S : Finset aux_sym_247) : aux_decl_445 I I' S ≤ aux_sym_472 (aux_sym_3124 I) := fun g hg ω => funext fun n => by
  obtain ⟨hstab, h_step_55918⟩ := iff_of_finset_lem_13.1 hg
  by_cases hn : n.1 ∈ I'
  · exact congrFun (hstab ω) ⟨n, Finset.mem_inter.2 ⟨n.2, hn⟩⟩
  · exact eq_of_finset_lem_20 h_step_55918 ω fun hS => (Finset.mem_sdiff.1 hS).2 (Finset.mem_sdiff.2 ⟨n.2, hn⟩)

theorem eq_of_finset_lem_154 (S : Finset aux_sym_247) {g : aux_sym_4202 aux_sym_247} (hg : g ∈ aux_sym_472 (aux_sym_3124 (I ∩ I'))) :
    ∃ s : aux_sym_4202 aux_sym_247, s ∈ aux_sym_472 (aux_sym_3124 I') ∧ (∀ h ∈ aux_decl_445 I I' S, s * h = h * s) ∧
      ∃ S', s * g * s⁻¹ ∈ aux_decl_445 I I' S' := by
  obtain ⟨T, hT⟩ := g.2
  obtain ⟨σ, size, aux_sym_2919, aux_sym_2695, supp⟩ := aux_eq_lem_272 (I \ I') (I' ∪ S ∪ T)
  obtain ⟨s, hs, -, aux_sym_4717⟩ := finset_eq_lem_144 σ (fun n => congrArg (· + 2) (size n)) _ supp
  have h_step_3999 : ∀ {B}, B ⊆ I' ∪ S ∪ T → Disjoint ((I \ I').image σ) B := fun hB =>
    aux_sym_2695.mono_right (hB.trans Finset.subset_union_left)
  have aux_sym_10934 : (⟨s, _, hs⟩ : aux_sym_4202 aux_sym_247) ∈ aux_sym_472 (aux_sym_3124 I') := of_finset_lem_128 hs <|
    Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint,
      h_step_3999 (Finset.subset_union_left.trans Finset.subset_union_left)⟩
  refine ⟨⟨s, _, hs⟩, aux_sym_10934, fun h hh => Subtype.ext ?_, T.image σ, iff_of_finset_lem_13.2 ⟨?_, ?_⟩⟩
  · refine eq_of_finset_lem_342 hs (iff_of_finset_lem_13.1 hh).2 (Finset.disjoint_union_left.2 ⟨Finset.disjoint_sdiff, h_step_3999 ?_⟩)
    exact Finset.sdiff_subset.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  · have aux_sym_9740 := aux_le_lem_5082 (aux_le_lem_6321 (Finset.inter_subset_right (s₁ := I))) aux_sym_10934
    exact mul_mem (mul_mem aux_sym_9740 hg) (inv_mem aux_sym_9740)
  · have h_step_4320 : Disjoint (T.image σ) (I \ I') := Finset.disjoint_left.2 fun n hn aux_sym_5952 => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hn
      have back : σ (σ t) = t := congrArg (fun τ : Equiv.Perm aux_sym_247 => τ t) aux_sym_2919
      exact Finset.disjoint_left.1 (h_step_3999 Finset.subset_union_right) (Finset.mem_image.2 ⟨_, aux_sym_5952, back⟩) ht
    rw [Finset.sdiff_eq_self_of_disjoint h_step_4320]
    exact aux_lem_32196 hT (aux_sym_4717 T).1 (aux_sym_4717 T).2

end SubgroupFinsetNs2
end aux_sym_4249
