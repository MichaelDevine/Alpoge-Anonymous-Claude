module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMono

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville
namespace CombinatoricsGraphNs900

theorem combinatorics_graph_eq_lem_256 {g : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)} {S : Finset CombinatoricsGraphNs16} (hg : Renaming g S) (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16)
    {n : CombinatoricsGraphNs16} (hn : n ∉ S) : g ω n = ω n := congrFun (hg.1 ω) ⟨n, hn⟩

theorem combinatorics_graph_prop_of_disjoint_lem_10 {g : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)} {S I : Finset CombinatoricsGraphNs16} (hg : Renaming g S)
    (hd : Disjoint S I) (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) : coreArithmeticDef_826 I (g ω) ω :=
  funext fun n => combinatorics_graph_eq_lem_256 hg ω (Finset.disjoint_right.1 hd n.2)

private theorem combinatorics_graph_eq_of_disjoint_lem_18 {g h : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)} {S T : Finset CombinatoricsGraphNs16} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) {n : CombinatoricsGraphNs16} (hn : n ∉ T) :
    g (h ω) n = h (g ω) n := by
  rw [combinatorics_graph_eq_lem_256 hh _ hn]
  by_cases hS : n ∈ S
  · exact congrFun (hg.2 _ _ (combinatorics_graph_prop_of_disjoint_lem_10 hh hd.symm ω)) ⟨n, hS⟩
  · rw [combinatorics_graph_eq_lem_256 hg _ hS, combinatorics_graph_eq_lem_256 hg _ hS, combinatorics_graph_eq_lem_256 hh _ hn]

theorem combinatorics_graph_eq_of_disjoint_lem_40 {g h : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)} {S T : Finset CombinatoricsGraphNs16} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) : g * h = h * g := by
  ext1 ω
  funext n
  by_cases hn : n ∈ T
  · exact (combinatorics_graph_eq_of_disjoint_lem_18 hh hg hd.symm ω (Finset.disjoint_right.1 hd hn)).symm
  · exact combinatorics_graph_eq_of_disjoint_lem_18 hg hh hd ω hn

theorem combinatorics_graph_prop_lem_1588 {s g : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)} {T T' : Finset CombinatoricsGraphNs16} (hg : Renaming g T)
    (h_step_hyp_23306 : (coreArithmeticDef_826 T).move s = coreArithmeticDef_826 T') (hoff : (IsTensorLiouvilleLtPred T).move s = IsTensorLiouvilleLtPred T') : Renaming (s * g * s⁻¹) T' := by
  rw [Renaming, ← h_step_hyp_23306, ← hoff]
  refine ⟨fun ω => ?_, fun ω ω' hω => ?_⟩
  · change IsTensorLiouvilleLtPred T (s.symm (s (g (s.symm ω)))) (s.symm ω)
    rw [s.symm_apply_apply]
    exact hg.1 _
  · change coreArithmeticDef_826 T (s.symm (s (g (s.symm ω)))) (s.symm (s (g (s.symm ω'))))
    rw [s.symm_apply_apply, s.symm_apply_apply]
    exact hg.2 _ _ hω

theorem combinatorics_graph_le_lem_1876 {I J : Finset CombinatoricsGraphNs16} (h : I ⊆ J) : coreArithmeticDef_826 J ≤ coreArithmeticDef_826 I :=
  fun _ _ e => funext fun n => congrFun e ⟨n, h n.2⟩

theorem combinatorics_graph_le_lem_1474 {Z Z' : ConvexMeasureNs106 CombinatoricsGraphNs16} (h : Z ≤ Z') : artin_galois_exists_of_submodule_lem Z ≤ artin_galois_exists_of_submodule_lem Z' := fun _ hg ω => h (hg ω)

variable (I I' : Finset CombinatoricsGraphNs16)

def core_arithmetic_prop_of_tendsto_lem_2 (S : Finset CombinatoricsGraphNs16) : Subgroup (SchemesCurvesNs400 CombinatoricsGraphNs16) :=
  artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 (I ∩ I')) ⊓ (convexMeasureDef_252 (S \ (I \ I'))).subgroupOf (SchemesCurvesNs400 CombinatoricsGraphNs16)

variable {I I'}

theorem combinatorics_graph_iff_lem_104 {S : Finset CombinatoricsGraphNs16} {g : SchemesCurvesNs400 CombinatoricsGraphNs16} :
    g ∈ core_arithmetic_prop_of_tendsto_lem_2 I I' S ↔ g ∈ artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 (I ∩ I')) ∧ Renaming g.1 (S \ (I \ I')) := Iff.rfl

theorem mono_le_lem_90 : Monotone (core_arithmetic_prop_of_tendsto_lem_2 I I') := fun _ _ h _ hg =>
  combinatorics_graph_iff_lem_104.2 ⟨hg.1, (combinatorics_graph_iff_lem_104.1 hg).2.mono (Finset.sdiff_subset_sdiff_left _ h)⟩

theorem combinatorics_graph_le_lem_2686 (S : Finset CombinatoricsGraphNs16) : core_arithmetic_prop_of_tendsto_lem_2 I I' S ≤ artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 I) := fun g hg ω => funext fun n => by
  obtain ⟨hstab, h_eq_hyp_9790⟩ := combinatorics_graph_iff_lem_104.1 hg
  by_cases hn : n.1 ∈ I'
  · exact congrFun (hstab ω) ⟨n, Finset.mem_inter.2 ⟨n.2, hn⟩⟩
  · exact combinatorics_graph_eq_lem_256 h_eq_hyp_9790 ω fun hS => (Finset.mem_sdiff.1 hS).2 (Finset.mem_sdiff.2 ⟨n.2, hn⟩)

theorem combinatorics_graph_exists_lem_150 (S : Finset CombinatoricsGraphNs16) {g : SchemesCurvesNs400 CombinatoricsGraphNs16} (hg : g ∈ artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 (I ∩ I'))) :
    ∃ s : SchemesCurvesNs400 CombinatoricsGraphNs16, s ∈ artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 I') ∧ (∀ h ∈ core_arithmetic_prop_of_tendsto_lem_2 I I' S, s * h = h * s) ∧
      ∃ S', s * g * s⁻¹ ∈ core_arithmetic_prop_of_tendsto_lem_2 I I' S' := by
  obtain ⟨T, hT⟩ := g.2
  obtain ⟨σ, size, core_arithmetic_eq_lem_6448, core_arithmetic_eq_lem_5888, supp⟩ := disjoint_eq_lem_2 (I \ I') (I' ∪ S ∪ T)
  obtain ⟨s, hs, -, matrix_linear_mem_of_ideal_lem_42⟩ := convex_measure_eq_lem_6346 σ (fun n => congrArg (· + 2) (size n)) _ supp
  have h_step_hyp_4552 : ∀ {B}, B ⊆ I' ∪ S ∪ T → Disjoint ((I \ I').image σ) B := fun hB =>
    core_arithmetic_eq_lem_5888.mono_right (hB.trans Finset.subset_union_left)
  have polynomial_rings_prop_lem_2038 : (⟨s, _, hs⟩ : SchemesCurvesNs400 CombinatoricsGraphNs16) ∈ artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 I') := combinatorics_graph_prop_of_disjoint_lem_10 hs <|
    Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint,
      h_step_hyp_4552 (Finset.subset_union_left.trans Finset.subset_union_left)⟩
  refine ⟨⟨s, _, hs⟩, polynomial_rings_prop_lem_2038, fun h hh => Subtype.ext ?_, T.image σ, combinatorics_graph_iff_lem_104.2 ⟨?_, ?_⟩⟩
  · refine combinatorics_graph_eq_of_disjoint_lem_40 hs (combinatorics_graph_iff_lem_104.1 hh).2 (Finset.disjoint_union_left.2 ⟨Finset.disjoint_sdiff, h_step_hyp_4552 ?_⟩)
    exact Finset.sdiff_subset.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  · have val_fld_5950 := combinatorics_graph_le_lem_1474 (combinatorics_graph_le_lem_1876 (Finset.inter_subset_right (s₁ := I))) polynomial_rings_prop_lem_2038
    exact mul_mem (mul_mem val_fld_5950 hg) (inv_mem val_fld_5950)
  · have h_disjoint_hyp_2 : Disjoint (T.image σ) (I \ I') := Finset.disjoint_left.2 fun n hn matrix_eq_zero_lem_168 => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hn
      have back : σ (σ t) = t := congrArg (fun τ : Equiv.Perm CombinatoricsGraphNs16 => τ t) core_arithmetic_eq_lem_6448
      exact Finset.disjoint_left.1 (h_step_hyp_4552 Finset.subset_union_right) (Finset.mem_image.2 ⟨_, matrix_eq_zero_lem_168, back⟩) ht
    rw [Finset.sdiff_eq_self_of_disjoint h_disjoint_hyp_2]
    exact combinatorics_graph_prop_lem_1588 hT (matrix_linear_mem_of_ideal_lem_42 T).1 (matrix_linear_mem_of_ideal_lem_42 T).2

end CombinatoricsGraphNs900
end PlacedTensorLiouville
