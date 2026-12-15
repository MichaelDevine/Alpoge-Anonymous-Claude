module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMono
public import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIff

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs306
open CombinatoricsGraphNs422
set_option linter.unusedSectionVars false
variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {I I' : Finset N} {Y Y' Z : ConvexMeasureNs106 N}

def coreArithmeticDef_1216 (I : Finset N) (a b : ConvexMeasureStruct2 N) : ConvexMeasureStruct2 N := fun n => if n ∈ I then b n else a n

theorem combinatorics_graph_eq_lem_3100 (a b : ConvexMeasureStruct2 N) : coreArithmeticDef_826 I (coreArithmeticDef_1216 I a b) b := combinatorics_graph_iff_lem_488.2 fun _ hn => ite_eq_left hn
theorem combinatorics_graph_eq_lem_3902 (a b : ConvexMeasureStruct2 N) : IsTensorLiouvilleLtPred I a (coreArithmeticDef_1216 I a b) := combinatorics_graph_iff_lem_384.2 fun _ hn => (ite_eq_right hn).symm

theorem combinatorics_graph_mem_lem_204 {a b : ConvexMeasureStruct2 N} (h : IsTensorLiouvilleLtPred I a b) : coreArithmeticDef_1216 I a b = b := by
  funext n
  by_cases hn : n ∈ I
  exacts [ite_eq_left hn, (ite_eq_right hn).trans (combinatorics_graph_iff_lem_384.1 h n hn)]

theorem combinatorics_graph_mem_lem_98 (c : ConvexMeasureStruct2 N) {a b : ConvexMeasureStruct2 N} (h : coreArithmeticDef_826 I a b) : coreArithmeticDef_1216 I c a = coreArithmeticDef_1216 I c b := by
  funext n
  by_cases hn : n ∈ I
  · simp only [coreArithmeticDef_1216, hn, ite_true, combinatorics_graph_iff_lem_488.1 h n hn]
  · simp only [coreArithmeticDef_1216, hn, ite_false]

theorem disjoint_le_lem_8 (c a : ConvexMeasureStruct2 N) : coreArithmeticDef_1216 I' c (coreArithmeticDef_1216 I c a) = coreArithmeticDef_1216 (I ∩ I') c a := by
  funext n
  by_cases hn : n ∈ I <;> by_cases hn' : n ∈ I' <;> simp [coreArithmeticDef_1216, hn, hn']

theorem combinatorics_graph_le_of_disjoint_lem_6 (hd : Disjoint I I') : IsTensorLiouvilleLtPred I ≤ coreArithmeticDef_826 I' :=
  fun _ _ e => combinatorics_graph_iff_lem_488.2 fun n hn => combinatorics_graph_iff_lem_384.1 e n (Finset.disjoint_right.1 hd hn)

theorem combinatorics_graph_le_lem_2908 : coreArithmeticDef_826 I ⊓ IsTensorLiouvilleLtPred I = ⊥ := by
  refine le_bot_iff.1 fun a b e => funext fun n => ?_
  by_cases hn : n ∈ I
  exacts [combinatorics_graph_iff_lem_488.1 e.1 n hn, combinatorics_graph_iff_lem_384.1 e.2 n hn]

theorem combinatorics_graph_subset_lem_18 (h : Y ≤ coreArithmeticDef_826 I) : Y ⊓ IsTensorLiouvilleLtPred I = ⊥ :=
  le_bot_iff.1 ((inf_le_inf_right _ h).trans combinatorics_graph_le_lem_2908.le)

theorem combinatorics_graph_eq_lem_1574 (h : Y.ArtinGaloisNs2186 I) (le : I ⊆ I') : Y.ArtinGaloisNs2186 I' := (combinatorics_graph_le_lem_1876 le).trans h

theorem combinatorics_graph_eq_lem_4990 (h : Y.ArtinGaloisNs2186 I) (h' : Y'.ArtinGaloisNs2186 I') : (Y ⊓ Y').ArtinGaloisNs2186 (I ∪ I') :=
  le_inf (combinatorics_graph_eq_lem_1574 h Finset.subset_union_left) (combinatorics_graph_eq_lem_1574 h' Finset.subset_union_right)

theorem combinatorics_graph_mem_lem_56 (h : Y.ArtinGaloisNs2186 I) (h' : Y.ArtinGaloisNs2186 I') : Y.ArtinGaloisNs2186 (I ∩ I') := fun a b e =>
  Y.trans (h' (combinatorics_graph_iff_lem_488.2 fun n hn => by
    by_cases hI : n ∈ I
    · rw [coreArithmeticDef_1216, ite_eq_left hI, combinatorics_graph_iff_lem_488.1 e n (Finset.mem_inter.2 ⟨hI, hn⟩)]
    · rw [coreArithmeticDef_1216, ite_eq_right hI])) (h (combinatorics_graph_eq_lem_3100 a b))

theorem combinatorics_graph_eq_lem_2346 (h : Y.ArtinGaloisNs2186 I) : Y ⊓ IsTensorLiouvilleLtPred I ⊔ coreArithmeticDef_826 I = Y := by
  refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
  have h₁ : (Y ⊓ IsTensorLiouvilleLtPred I) a (coreArithmeticDef_1216 I a b) := ⟨Y.trans e (Y.symm (h (combinatorics_graph_eq_lem_3100 a b))), combinatorics_graph_eq_lem_3902 a b⟩
  exact (Y ⊓ IsTensorLiouvilleLtPred I ⊔ coreArithmeticDef_826 I).trans (le_sup_left (a := Y ⊓ IsTensorLiouvilleLtPred I) h₁) (le_sup_right (b := coreArithmeticDef_826 I) (combinatorics_graph_eq_lem_3100 a b))

theorem combinatorics_graph_eq_of_disjoint_lem_26 (h : Y.ArtinGaloisNs2186 I) (h' : Y'.ArtinGaloisNs2186 I') (hd : Disjoint I I') :
    Y ⊓ IsTensorLiouvilleLtPred I ⊔ Y' ⊓ IsTensorLiouvilleLtPred I' = Y ⊓ Y' ⊓ IsTensorLiouvilleLtPred (I ∪ I') := by
  refine le_antisymm (sup_le (le_inf (le_inf inf_le_left ?_) ?_) (le_inf (le_inf ?_ inf_le_left) ?_))
    fun a b e => ?_
  · exact inf_le_right.trans ((combinatorics_graph_le_of_disjoint_lem_6 hd).trans h')
  · exact inf_le_right.trans (combinatorics_graph_le_lem_794 Finset.subset_union_left)
  · exact inf_le_right.trans ((combinatorics_graph_le_of_disjoint_lem_6 hd.symm).trans h)
  · exact inf_le_right.trans (combinatorics_graph_le_lem_794 Finset.subset_union_right)
  have h₁ : (Y ⊓ IsTensorLiouvilleLtPred I) a (coreArithmeticDef_1216 I a b) := ⟨Y.trans e.1.1 (Y.symm (h (combinatorics_graph_eq_lem_3100 a b))), combinatorics_graph_eq_lem_3902 a b⟩
  have h₂ : (Y' ⊓ IsTensorLiouvilleLtPred I') (coreArithmeticDef_1216 I a b) b := by
    refine ⟨Y'.trans (Y'.symm (h' (combinatorics_graph_le_of_disjoint_lem_6 hd (combinatorics_graph_eq_lem_3902 a b)))) e.1.2, combinatorics_graph_iff_lem_384.2 fun n hn => ?_⟩
    by_cases hI : n ∈ I
    · exact ite_eq_left hI
    · exact (ite_eq_right hI).trans (combinatorics_graph_iff_lem_384.1 e.2 n (by simp [hI, hn]))
  exact Setoid.trans' _ (le_sup_left (b := Y' ⊓ IsTensorLiouvilleLtPred I') h₁) (le_sup_right (a := Y ⊓ IsTensorLiouvilleLtPred I) h₂)

def CombinatoricsGraphNs858 (I : Finset N) (Z : ConvexMeasureNs106 N) : Prop := ∀ c a b, Z a b → Z (coreArithmeticDef_1216 I c a) (coreArithmeticDef_1216 I c b)

theorem combinatorics_graph_eq_lem_1140 (h : Y.ArtinGaloisNs2186 I) : CombinatoricsGraphNs858 I (Y ⊓ IsTensorLiouvilleLtPred I) := fun c a b e =>
  ⟨Y.trans (h (combinatorics_graph_eq_lem_3100 c a)) (Y.trans e.1 (Y.symm (h (combinatorics_graph_eq_lem_3100 c b)))),
    (IsTensorLiouvilleLtPred I).trans ((IsTensorLiouvilleLtPred I).symm (combinatorics_graph_eq_lem_3902 c a)) (combinatorics_graph_eq_lem_3902 c b)⟩

theorem CombinatoricsGraphNs858.convex_measure_eq_lem_2 (h : CombinatoricsGraphNs858 I Z) (h' : CombinatoricsGraphNs858 I' Z) : CombinatoricsGraphNs858 (I ∩ I') Z := fun c a b e => by
  simpa only [disjoint_le_lem_8] using h' c _ _ (h c a b e)

theorem CombinatoricsGraphNs858.combinatorics_graph_le_lem_1530 (h : CombinatoricsGraphNs858 I Z) (le : Z ≤ IsTensorLiouvilleLtPred I) : Z = (Z ⊔ coreArithmeticDef_826 I) ⊓ IsTensorLiouvilleLtPred I := by
  refine le_antisymm (le_inf le_sup_left le) fun a b e => ?_
  have hle : Z ⊔ coreArithmeticDef_826 I ≤ Setoid.comap (coreArithmeticDef_1216 I a) Z :=
    sup_le (h a) fun u v huv => by
      change Z (coreArithmeticDef_1216 I a u) (coreArithmeticDef_1216 I a v)
      rw [combinatorics_graph_mem_lem_98 a huv]
  have := hle e.1
  change Z (coreArithmeticDef_1216 I a a) (coreArithmeticDef_1216 I a b) at this
  rwa [combinatorics_graph_mem_lem_204 ((IsTensorLiouvilleLtPred I).refl' a), combinatorics_graph_mem_lem_204 e.2] at this

theorem combinatorics_graph_le_lem_710 (h : Z ≤ IsTensorLiouvilleLtPred I) (h' : Z ≤ IsTensorLiouvilleLtPred I') : Z ≤ IsTensorLiouvilleLtPred (I ∩ I') := fun a b e =>
  combinatorics_graph_iff_lem_384.2 fun n hn => by
    by_cases hI : n ∈ I
    exacts [combinatorics_graph_iff_lem_384.1 (h' e) n fun hI' => hn (Finset.mem_inter.2 ⟨hI, hI'⟩), combinatorics_graph_iff_lem_384.1 (h e) n hI]

theorem combinatorics_graph_eq_lem_2452 (g : Equiv.Perm (ConvexMeasureStruct2 N)) : (⊥ : ConvexMeasureNs106 N).move g = ⊥ := (combinatoricsGraphDef_462 g).map_bot
theorem disjoint_eq_lem_72 (g : Equiv.Perm (ConvexMeasureStruct2 N)) : (⊤ : ConvexMeasureNs106 N).move g = ⊤ := (combinatoricsGraphDef_462 g).map_top

theorem combinatorics_graph_eq_of_disjoint_lem_34 {g : Equiv.Perm (ConvexMeasureStruct2 N)} (hg : Renaming g I) (hd : Disjoint I I') :
    (IsTensorLiouvilleLtPred I').move g = IsTensorLiouvilleLtPred I' := by
  have split : IsTensorLiouvilleLtPred I' = coreArithmeticDef_826 I ⊓ IsTensorLiouvilleLtPred (I ∪ I') := by
    refine le_antisymm (le_inf (combinatorics_graph_le_of_disjoint_lem_6 hd.symm) (combinatorics_graph_le_lem_794 Finset.subset_union_right)) fun a b e => ?_
    refine combinatorics_graph_iff_lem_384.2 fun n hn => ?_
    by_cases hI : n ∈ I
    exacts [combinatorics_graph_iff_lem_488.1 e.1 n hI, combinatorics_graph_iff_lem_384.1 e.2 n (by simp [hI, hn])]
  rw [split, ConvexMeasureNs106.convex_measure_eq_lem_182, hg.convex_measure_eq_lem_6970.1, (hg.mono Finset.subset_union_left).convex_measure_eq_lem_6970.2]

theorem combinatorics_graph_prop_lem_1588 {g r : Equiv.Perm (ConvexMeasureStruct2 N)} (hg : Renaming g I) (h₁ : (coreArithmeticDef_826 I).move r = coreArithmeticDef_826 I')
    (h₂ : (IsTensorLiouvilleLtPred I).move r = IsTensorLiouvilleLtPred I') : Renaming (r * g * r⁻¹) I' := by
  rw [Renaming, ← h₁, ← h₂]
  refine ⟨fun ω => ?_, fun ω ω' e => ?_⟩
  · simpa [combinatorics_graph_iff_lem_436, Equiv.Perm.inv_def] using hg.1 (r.symm ω)
  · simpa [combinatorics_graph_iff_lem_436, Equiv.Perm.inv_def] using hg.2 _ _ (combinatorics_graph_iff_lem_436.1 e)

end PlacedTensorLiouville.CombinatoricsGraphNs306
