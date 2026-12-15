module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMonoPart2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville
namespace CombinatoricsGraphNs900

private theorem combinatorics_graph_prop_lem_10 {I : Finset CombinatoricsGraphNs16} {ω ω' : ConvexMeasureStruct2 CombinatoricsGraphNs16} (h : ∀ n ∈ I, ω n = ω' n) :
    coreArithmeticDef_826 I ω ω' := funext fun n => h n n.2

theorem combinatorics_graph_eq_lem_256 {g : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)} {S : Finset CombinatoricsGraphNs16} (hg : Renaming g S)
    (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) {n : CombinatoricsGraphNs16} (hn : n ∉ S) : g ω n = ω n :=
  congrFun (hg.1 ω) ⟨n, hn⟩

theorem combinatorics_graph_prop_of_disjoint_lem_10 {g : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)} {S I : Finset CombinatoricsGraphNs16} (hg : Renaming g S)
    (hd : Disjoint S I) (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) : coreArithmeticDef_826 I (g ω) ω :=
  combinatorics_graph_prop_lem_10 fun _ hn => combinatorics_graph_eq_lem_256 hg ω (Finset.disjoint_right.1 hd hn)

private theorem combinatorics_graph_eq_of_disjoint_lem_18 {g h : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)} {S T : Finset CombinatoricsGraphNs16} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) {n : CombinatoricsGraphNs16} (hn : n ∉ T) :
    g (h ω) n = h (g ω) n := by
  by_cases hS : n ∈ S
  · exact (congrFun (hg.2 _ _ (combinatorics_graph_prop_of_disjoint_lem_10 hh hd.symm ω)) ⟨n, hS⟩).trans
      (combinatorics_graph_eq_lem_256 hh _ hn).symm
  · simp [combinatorics_graph_eq_lem_256 hg _ hS, combinatorics_graph_eq_lem_256 hh _ hn]

theorem combinatorics_graph_eq_of_disjoint_lem_40 {g h : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)} {S T : Finset CombinatoricsGraphNs16} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) : g * h = h * g := by
  refine Equiv.ext fun ω => funext fun n => ?_
  by_cases hn : n ∈ T
  · exact (combinatorics_graph_eq_of_disjoint_lem_18 hh hg hd.symm ω (Finset.disjoint_right.1 hd hn)).symm
  · exact combinatorics_graph_eq_of_disjoint_lem_18 hg hh hd ω hn

theorem combinatorics_graph_prop_lem_1588 {s g : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)} {T T' : Finset CombinatoricsGraphNs16} (hg : Renaming g T)
    (h_step_hyp_23306 : (coreArithmeticDef_826 T).move s = coreArithmeticDef_826 T') (hoff : (IsTensorLiouvilleLtPred T).move s = IsTensorLiouvilleLtPred T') :
    Renaming (s * g * s⁻¹) T' := by
  rw [Renaming, ← h_step_hyp_23306, ← hoff]
  refine ⟨fun ω => ?_, fun ω ω' e => ?_⟩
  · have := hg.1 (s⁻¹ ω)
    rwa [← s.symm_apply_apply (g _)] at this
  · have := hg.2 _ _ e
    rwa [← s.symm_apply_apply (g (s.symm ω)), ← s.symm_apply_apply (g (s.symm ω'))] at this

theorem combinatorics_graph_le_lem_1876 {I J : Finset CombinatoricsGraphNs16} (h : I ⊆ J) : coreArithmeticDef_826 J ≤ coreArithmeticDef_826 I :=
  fun _ _ hab => combinatorics_graph_prop_lem_10 fun n hn => congrFun hab ⟨n, h hn⟩

theorem combinatorics_graph_le_lem_1474 {Z Z' : ConvexMeasureNs106 CombinatoricsGraphNs16} (h : Z ≤ Z') : artin_galois_exists_of_submodule_lem Z ≤ artin_galois_exists_of_submodule_lem Z' :=
  fun _ hg ω => h (hg ω)

variable (I I' : Finset CombinatoricsGraphNs16)

def core_arithmetic_prop_of_tendsto_lem_2 (S : Finset CombinatoricsGraphNs16) : Subgroup (SchemesCurvesNs400 CombinatoricsGraphNs16) :=
  artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 (I ∩ I')) ⊓ (convexMeasureDef_252 (S \ (I \ I'))).subgroupOf (SchemesCurvesNs400 CombinatoricsGraphNs16)

variable {I I'}

theorem combinatorics_graph_iff_lem_104 {S : Finset CombinatoricsGraphNs16} {g : SchemesCurvesNs400 CombinatoricsGraphNs16} :
    g ∈ core_arithmetic_prop_of_tendsto_lem_2 I I' S ↔ g ∈ artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 (I ∩ I')) ∧ Renaming g.1 (S \ (I \ I')) :=
  Iff.rfl

theorem mono_le_lem_90 : Monotone (core_arithmetic_prop_of_tendsto_lem_2 I I') := fun _ _ hST _ hg =>
  combinatorics_graph_iff_lem_104.2 ⟨(combinatorics_graph_iff_lem_104.1 hg).1,
    (combinatorics_graph_iff_lem_104.1 hg).2.mono (Finset.sdiff_subset_sdiff hST subset_rfl)⟩

theorem combinatorics_graph_le_lem_2686 (S : Finset CombinatoricsGraphNs16) : core_arithmetic_prop_of_tendsto_lem_2 I I' S ≤ artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 I) := by
  intro g hg ω
  obtain ⟨h₁, h₂⟩ := combinatorics_graph_iff_lem_104.1 hg
  refine combinatorics_graph_prop_lem_10 fun n hn => ?_
  by_cases hn' : n ∈ I'
  · exact congrFun (h₁ ω) ⟨n, Finset.mem_inter.2 ⟨hn, hn'⟩⟩
  · exact combinatorics_graph_eq_lem_256 h₂ ω (by simp [hn, hn'])

theorem combinatorics_graph_exists_lem_150 (S : Finset CombinatoricsGraphNs16) {g : SchemesCurvesNs400 CombinatoricsGraphNs16} (hg : g ∈ artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 (I ∩ I'))) :
    ∃ s : SchemesCurvesNs400 CombinatoricsGraphNs16, s ∈ artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 I') ∧ (∀ h ∈ core_arithmetic_prop_of_tendsto_lem_2 I I' S, s * h = h * s) ∧
      ∃ S', s * g * s⁻¹ ∈ core_arithmetic_prop_of_tendsto_lem_2 I I' S' := by
  obtain ⟨B, hB⟩ := g.2
  obtain ⟨σ, hsize, hinv, hdisj, hfix⟩ := disjoint_eq_lem_2 (I \ I') (I ∪ I' ∪ S ∪ B)
  obtain ⟨t, ht, -, matrix_linear_mem_of_ideal_lem_42⟩ :=
    convex_measure_eq_lem_6346 σ (fun n => congrArg (· + 2) (hsize n)) _ hfix
  have hI' : Disjoint (I \ I' ∪ (I \ I').image σ) I' :=
    Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint, hdisj.mono_right fun x hx => by simp [hx]⟩
  let s : SchemesCurvesNs400 CombinatoricsGraphNs16 := ⟨t, ⟨_, ht⟩⟩
  have hs : s ∈ artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 (I ∩ I')) :=
    fun ω => combinatorics_graph_prop_of_disjoint_lem_10 ht (hI'.mono_right Finset.inter_subset_right) ω
  refine ⟨s, fun ω => combinatorics_graph_prop_of_disjoint_lem_10 ht hI' ω, fun h hh => Subtype.ext ?_, B.image σ, ?_⟩
  · refine combinatorics_graph_eq_of_disjoint_lem_40 ht (combinatorics_graph_iff_lem_104.1 hh).2
      (Finset.disjoint_union_left.2 ⟨Finset.disjoint_sdiff, hdisj.mono_right fun x hx => ?_⟩)
    simp [(Finset.mem_sdiff.1 hx).1]
  · refine combinatorics_graph_iff_lem_104.2 ⟨mul_mem (mul_mem hs hg) (inv_mem hs), ?_⟩
    refine (combinatorics_graph_prop_lem_1588 hB (matrix_linear_mem_of_ideal_lem_42 B).1 (matrix_linear_mem_of_ideal_lem_42 B).2).mono
      fun x hx => Finset.mem_sdiff.2 ⟨hx, fun matrix_eq_zero_lem_168 => ?_⟩
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
    have back : σ (σ n) = n := by rw [← Equiv.Perm.mul_apply, hinv, Equiv.Perm.one_apply]
    exact Finset.disjoint_left.1 hdisj (back ▸ Finset.mem_image_of_mem σ matrix_eq_zero_lem_168) (by simp [hn])

end CombinatoricsGraphNs900
end PlacedTensorLiouville
