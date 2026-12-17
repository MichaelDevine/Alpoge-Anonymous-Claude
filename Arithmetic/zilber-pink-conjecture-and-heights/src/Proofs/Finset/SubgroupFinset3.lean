module

public import Proofs.Measure.MeasureSubgroupFilter6

@[expose] public section

noncomputable section
namespace aux_sym_4249
namespace SubgroupFinsetNs2

private theorem of_finset_lem_9 {I : Finset aux_sym_247} {ω ω' : auxDef_77 aux_sym_247} (h : ∀ n ∈ I, ω n = ω' n) :
    aux_sym_3124 I ω ω' := funext fun n => h n n.2

theorem eq_of_finset_lem_20 {g : Equiv.Perm (auxDef_77 aux_sym_247)} {S : Finset aux_sym_247} (hg : Renaming g S)
    (ω : auxDef_77 aux_sym_247) {n : aux_sym_247} (hn : n ∉ S) : g ω n = ω n :=
  congrFun (hg.1 ω) ⟨n, hn⟩

theorem of_finset_lem_128 {g : Equiv.Perm (auxDef_77 aux_sym_247)} {S I : Finset aux_sym_247} (hg : Renaming g S)
    (hd : Disjoint S I) (ω : auxDef_77 aux_sym_247) : aux_sym_3124 I (g ω) ω :=
  of_finset_lem_9 fun _ hn => eq_of_finset_lem_20 hg ω (Finset.disjoint_right.1 hd hn)

private theorem eq_of_finset_lem_107 {g h : Equiv.Perm (auxDef_77 aux_sym_247)} {S T : Finset aux_sym_247} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) (ω : auxDef_77 aux_sym_247) {n : aux_sym_247} (hn : n ∉ T) :
    g (h ω) n = h (g ω) n := by
  by_cases hS : n ∈ S
  · exact (congrFun (hg.2 _ _ (of_finset_lem_128 hh hd.symm ω)) ⟨n, hS⟩).trans
      (eq_of_finset_lem_20 hh _ hn).symm
  · simp [eq_of_finset_lem_20 hg _ hS, eq_of_finset_lem_20 hh _ hn]

theorem eq_of_finset_lem_342 {g h : Equiv.Perm (auxDef_77 aux_sym_247)} {S T : Finset aux_sym_247} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) : g * h = h * g := by
  refine Equiv.ext fun ω => funext fun n => ?_
  by_cases hn : n ∈ T
  · exact (eq_of_finset_lem_107 hh hg hd.symm ω (Finset.disjoint_right.1 hd hn)).symm
  · exact eq_of_finset_lem_107 hg hh hd ω hn

theorem aux_lem_32196 {s g : Equiv.Perm (auxDef_77 aux_sym_247)} {T T' : Finset aux_sym_247} (hg : Renaming g T)
    (h_step_20624 : (aux_sym_3124 T).move s = aux_sym_3124 T') (hoff : (aux_sym_90 T).move s = aux_sym_90 T') :
    Renaming (s * g * s⁻¹) T' := by
  rw [Renaming, ← h_step_20624, ← hoff]
  refine ⟨fun ω => ?_, fun ω ω' e => ?_⟩
  · have := hg.1 (s⁻¹ ω)
    rwa [← s.symm_apply_apply (g _)] at this
  · have := hg.2 _ _ e
    rwa [← s.symm_apply_apply (g (s.symm ω)), ← s.symm_apply_apply (g (s.symm ω'))] at this

theorem aux_le_lem_6321 {I J : Finset aux_sym_247} (h : I ⊆ J) : aux_sym_3124 J ≤ aux_sym_3124 I :=
  fun _ _ hab => of_finset_lem_9 fun n hn => congrFun hab ⟨n, h hn⟩

theorem aux_le_lem_5082 {Z Z' : aux_sym_384 aux_sym_247} (h : Z ≤ Z') : aux_sym_472 Z ≤ aux_sym_472 Z' :=
  fun _ hg ω => h (hg ω)

variable (I I' : Finset aux_sym_247)

def aux_decl_445 (S : Finset aux_sym_247) : Subgroup (aux_sym_4202 aux_sym_247) :=
  aux_sym_472 (aux_sym_3124 (I ∩ I')) ⊓ (subgroupFinsetDef_3 (S \ (I \ I'))).subgroupOf (aux_sym_4202 aux_sym_247)

variable {I I'}

theorem iff_of_finset_lem_13 {S : Finset aux_sym_247} {g : aux_sym_4202 aux_sym_247} :
    g ∈ aux_decl_445 I I' S ↔ g ∈ aux_sym_472 (aux_sym_3124 (I ∩ I')) ∧ Renaming g.1 (S \ (I \ I')) :=
  Iff.rfl

theorem aux_mono_lem_114 : Monotone (aux_decl_445 I I') := fun _ _ hST _ hg =>
  iff_of_finset_lem_13.2 ⟨(iff_of_finset_lem_13.1 hg).1,
    (iff_of_finset_lem_13.1 hg).2.mono (Finset.sdiff_subset_sdiff hST subset_rfl)⟩

theorem le_of_finset_lem_126 (S : Finset aux_sym_247) : aux_decl_445 I I' S ≤ aux_sym_472 (aux_sym_3124 I) := by
  intro g hg ω
  obtain ⟨h₁, h₂⟩ := iff_of_finset_lem_13.1 hg
  refine of_finset_lem_9 fun n hn => ?_
  by_cases hn' : n ∈ I'
  · exact congrFun (h₁ ω) ⟨n, Finset.mem_inter.2 ⟨hn, hn'⟩⟩
  · exact eq_of_finset_lem_20 h₂ ω (by simp [hn, hn'])

theorem eq_of_finset_lem_154 (S : Finset aux_sym_247) {g : aux_sym_4202 aux_sym_247} (hg : g ∈ aux_sym_472 (aux_sym_3124 (I ∩ I'))) :
    ∃ s : aux_sym_4202 aux_sym_247, s ∈ aux_sym_472 (aux_sym_3124 I') ∧ (∀ h ∈ aux_decl_445 I I' S, s * h = h * s) ∧
      ∃ S', s * g * s⁻¹ ∈ aux_decl_445 I I' S' := by
  obtain ⟨B, hB⟩ := g.2
  obtain ⟨σ, hsize, hinv, hdisj, hfix⟩ := aux_eq_lem_272 (I \ I') (I ∪ I' ∪ S ∪ B)
  obtain ⟨t, ht, -, aux_sym_4717⟩ :=
    finset_eq_lem_144 σ (fun n => congrArg (· + 2) (hsize n)) _ hfix
  have hI' : Disjoint (I \ I' ∪ (I \ I').image σ) I' :=
    Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint, hdisj.mono_right fun x hx => by simp [hx]⟩
  let s : aux_sym_4202 aux_sym_247 := ⟨t, ⟨_, ht⟩⟩
  have hs : s ∈ aux_sym_472 (aux_sym_3124 (I ∩ I')) :=
    fun ω => of_finset_lem_128 ht (hI'.mono_right Finset.inter_subset_right) ω
  refine ⟨s, fun ω => of_finset_lem_128 ht hI' ω, fun h hh => Subtype.ext ?_, B.image σ, ?_⟩
  · refine eq_of_finset_lem_342 ht (iff_of_finset_lem_13.1 hh).2
      (Finset.disjoint_union_left.2 ⟨Finset.disjoint_sdiff, hdisj.mono_right fun x hx => ?_⟩)
    simp [(Finset.mem_sdiff.1 hx).1]
  · refine iff_of_finset_lem_13.2 ⟨mul_mem (mul_mem hs hg) (inv_mem hs), ?_⟩
    refine (aux_lem_32196 hB (aux_sym_4717 B).1 (aux_sym_4717 B).2).mono
      fun x hx => Finset.mem_sdiff.2 ⟨hx, fun aux_sym_5952 => ?_⟩
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
    have back : σ (σ n) = n := by rw [← Equiv.Perm.mul_apply, hinv, Equiv.Perm.one_apply]
    exact Finset.disjoint_left.1 hdisj (back ▸ Finset.mem_image_of_mem σ aux_sym_5952) (by simp [hn])

end SubgroupFinsetNs2
end aux_sym_4249
