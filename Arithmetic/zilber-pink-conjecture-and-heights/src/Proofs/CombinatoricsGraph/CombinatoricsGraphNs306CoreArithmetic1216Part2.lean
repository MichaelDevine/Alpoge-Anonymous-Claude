module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMonoPart2
public import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIffPart2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs306
open CombinatoricsGraphNs422
set_option linter.unusedSectionVars false
variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {I I' : Finset N} {Y Y' Z : ConvexMeasureNs106 N}

def coreArithmeticDef_1216 (I : Finset N) (a b : ConvexMeasureStruct2 N) : ConvexMeasureStruct2 N := fun n => if n ∈ I then b n else a n

theorem combinatorics_graph_eq_lem_3100 (a b : ConvexMeasureStruct2 N) : coreArithmeticDef_826 I (coreArithmeticDef_1216 I a b) b := combinatorics_graph_iff_lem_488.2 fun _ hn => ite_eq_left hn
theorem combinatorics_graph_eq_lem_3902 (a b : ConvexMeasureStruct2 N) : IsTensorLiouvilleLtPred I a (coreArithmeticDef_1216 I a b) := combinatorics_graph_iff_lem_384.2 fun _ hn => (ite_eq_right
    hn).symm

theorem combinatorics_graph_mem_lem_204 {a b : ConvexMeasureStruct2 N} (h : IsTensorLiouvilleLtPred I a b) : coreArithmeticDef_1216 I a b = b :=
  funext fun n => by by_cases hn : n ∈ I <;> simp [coreArithmeticDef_1216, hn, combinatorics_graph_iff_lem_384.1 h n]

theorem combinatorics_graph_mem_lem_98 (c : ConvexMeasureStruct2 N) {a b : ConvexMeasureStruct2 N} (h : coreArithmeticDef_826 I a b) : coreArithmeticDef_1216 I c a = coreArithmeticDef_1216 I c b :=
  funext fun n => by by_cases hn : n ∈ I <;> simp [coreArithmeticDef_1216, hn, combinatorics_graph_iff_lem_488.1 h n]

theorem disjoint_le_lem_8 (c a : ConvexMeasureStruct2 N) : coreArithmeticDef_1216 I' c (coreArithmeticDef_1216 I c a) = coreArithmeticDef_1216 (I ∩ I') c a :=
  funext fun n => by by_cases h₁ : n ∈ I <;> by_cases h₂ : n ∈ I' <;> simp [coreArithmeticDef_1216, h₁, h₂]

theorem combinatorics_graph_le_of_disjoint_lem_6 (hd : Disjoint I I') : IsTensorLiouvilleLtPred I ≤ coreArithmeticDef_826 I' :=
  fun _ _ e => combinatorics_graph_iff_lem_488.2 fun n hn => combinatorics_graph_iff_lem_384.1 e n (Finset.disjoint_right.1 hd hn)

theorem combinatorics_graph_le_lem_2908 : coreArithmeticDef_826 I ⊓ IsTensorLiouvilleLtPred I = ⊥ := le_bot_iff.1 fun _ _ e => funext fun n =>
  if hn : n ∈ I then combinatorics_graph_iff_lem_488.1 e.1 n hn else combinatorics_graph_iff_lem_384.1 e.2 n hn

theorem combinatorics_graph_subset_lem_18 (h : Y ≤ coreArithmeticDef_826 I) : Y ⊓ IsTensorLiouvilleLtPred I = ⊥ :=
  le_bot_iff.1 ((inf_le_inf_right _ h).trans combinatorics_graph_le_lem_2908.le)

theorem combinatorics_graph_eq_lem_1574 (h : Y.ArtinGaloisNs2186 I) (le : I ⊆ I') : Y.ArtinGaloisNs2186 I' := (combinatorics_graph_le_lem_1876 le).trans h

theorem combinatorics_graph_eq_lem_4990 (h : Y.ArtinGaloisNs2186 I) (h' : Y'.ArtinGaloisNs2186 I') : (Y ⊓ Y').ArtinGaloisNs2186 (I ∪ I') :=
  le_inf (combinatorics_graph_eq_lem_1574 h Finset.subset_union_left) (combinatorics_graph_eq_lem_1574 h' Finset.subset_union_right)

theorem combinatorics_graph_mem_lem_56 (h : Y.ArtinGaloisNs2186 I) (h' : Y.ArtinGaloisNs2186 I') : Y.ArtinGaloisNs2186 (I ∩ I') := fun a b e =>
  Y.trans (h' (combinatorics_graph_iff_lem_488.2 fun n hn => by by_cases hI : n ∈ I <;> simp [coreArithmeticDef_1216, hI, hn, combinatorics_graph_iff_lem_488.1 e
      n]))
    (h (combinatorics_graph_eq_lem_3100 a b))

theorem combinatorics_graph_eq_lem_2346 (h : Y.ArtinGaloisNs2186 I) : Y ⊓ IsTensorLiouvilleLtPred I ⊔ coreArithmeticDef_826 I = Y := by
  refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
  exact (Y ⊓ IsTensorLiouvilleLtPred I ⊔ coreArithmeticDef_826 I).trans
    (le_sup_left (a := Y ⊓ IsTensorLiouvilleLtPred I) ⟨Y.trans e (Y.symm (h (combinatorics_graph_eq_lem_3100 a b))), combinatorics_graph_eq_lem_3902 a b⟩)
    (le_sup_right (b := coreArithmeticDef_826 I) (combinatorics_graph_eq_lem_3100 a b))

theorem combinatorics_graph_eq_of_disjoint_lem_26 (h : Y.ArtinGaloisNs2186 I) (h' : Y'.ArtinGaloisNs2186 I') (hd : Disjoint I I') :
    Y ⊓ IsTensorLiouvilleLtPred I ⊔ Y' ⊓ IsTensorLiouvilleLtPred I' = Y ⊓ Y' ⊓ IsTensorLiouvilleLtPred (I ∪ I') := by
  refine le_antisymm (sup_le (le_inf (le_inf inf_le_left (inf_le_right.trans ((combinatorics_graph_le_of_disjoint_lem_6
      hd).trans h')))
    (inf_le_right.trans (combinatorics_graph_le_lem_794 Finset.subset_union_left))) (le_inf (le_inf (inf_le_right.trans
    ((combinatorics_graph_le_of_disjoint_lem_6 hd.symm).trans
        h)) inf_le_left) (inf_le_right.trans (combinatorics_graph_le_lem_794 Finset.subset_union_right))))
    fun a b e => ?_
  obtain ⟨⟨zmodDef_270, eY'⟩, sumZmodDef_10⟩ := e
  have h_step_hyp_5948 : coreArithmeticDef_826 I' (coreArithmeticDef_1216 I a b) a := combinatorics_graph_iff_lem_488.2 fun n hn => ite_eq_right (Finset.disjoint_right.1
      hd hn)
  have hcb : IsTensorLiouvilleLtPred I' (coreArithmeticDef_1216 I a b) b :=
    combinatorics_graph_iff_lem_384.2 fun n hn => by by_cases hI : n ∈ I <;> simp [coreArithmeticDef_1216, hI, hn, combinatorics_graph_iff_lem_384.1 sumZmodDef_10 n]
  exact (Y ⊓ IsTensorLiouvilleLtPred I ⊔ Y' ⊓ IsTensorLiouvilleLtPred I').trans
    (le_sup_left (a := Y ⊓ IsTensorLiouvilleLtPred I) ⟨Y.trans zmodDef_270 (Y.symm (h (combinatorics_graph_eq_lem_3100 a b))), combinatorics_graph_eq_lem_3902 a b⟩)
    (le_sup_right (b := Y' ⊓ IsTensorLiouvilleLtPred I') ⟨Y'.trans (h' h_step_hyp_5948) eY', hcb⟩)

def CombinatoricsGraphNs858 (I : Finset N) (Z : ConvexMeasureNs106 N) : Prop := ∀ c a b, Z a b → Z (coreArithmeticDef_1216 I c a) (coreArithmeticDef_1216 I c b)

theorem combinatorics_graph_eq_lem_1140 (h : Y.ArtinGaloisNs2186 I) : CombinatoricsGraphNs858 I (Y ⊓ IsTensorLiouvilleLtPred I) := fun c a b e =>
  ⟨Y.trans (h (combinatorics_graph_eq_lem_3100 c a)) (Y.trans e.1 (Y.symm (h (combinatorics_graph_eq_lem_3100 c b)))),
    combinatorics_graph_iff_lem_384.2 fun _ hn => (ite_eq_right hn).trans (ite_eq_right hn).symm⟩

theorem CombinatoricsGraphNs858.convex_measure_eq_lem_2 (h : CombinatoricsGraphNs858 I Z) (h' : CombinatoricsGraphNs858 I' Z) : CombinatoricsGraphNs858 (I ∩ I') Z := fun c a b e => by
  rw [← disjoint_le_lem_8, ← disjoint_le_lem_8]
  exact h' c _ _ (h c a b e)

theorem CombinatoricsGraphNs858.combinatorics_graph_le_lem_1530 (h : CombinatoricsGraphNs858 I Z) (le : Z ≤ IsTensorLiouvilleLtPred I) : Z = (Z ⊔ coreArithmeticDef_826 I) ⊓ IsTensorLiouvilleLtPred I := by
  refine le_antisymm (le_inf le_sup_left le) fun a b e => ?_
  have := sup_le (a := Z) (b := coreArithmeticDef_826 I) (c := Setoid.comap (coreArithmeticDef_1216 I a) Z) (fun x y e' => h a x y e')
    (fun x y e' => by change Z (coreArithmeticDef_1216 I a x) (coreArithmeticDef_1216 I a y); rw [combinatorics_graph_mem_lem_98 a e']) e.1
  change Z (coreArithmeticDef_1216 I a a) (coreArithmeticDef_1216 I a b) at this
  rwa [combinatorics_graph_mem_lem_204 ((IsTensorLiouvilleLtPred I).refl' a), combinatorics_graph_mem_lem_204 e.2] at this

theorem combinatorics_graph_le_lem_710 (h : Z ≤ IsTensorLiouvilleLtPred I) (h' : Z ≤ IsTensorLiouvilleLtPred I') : Z ≤ IsTensorLiouvilleLtPred (I ∩ I') := fun _ _ e =>
  combinatorics_graph_iff_lem_384.2 fun n hn => by
    rcases not_and_or.1 (Finset.mem_inter.not.1 hn) with hn | hn
    exacts [combinatorics_graph_iff_lem_384.1 (h e) n hn, combinatorics_graph_iff_lem_384.1 (h' e) n hn]

theorem combinatorics_graph_eq_lem_2452 (g : Equiv.Perm (ConvexMeasureStruct2 N)) : (⊥ : ConvexMeasureNs106 N).move g = ⊥ := (combinatoricsGraphDef_462 g).map_bot
theorem disjoint_eq_lem_72 (g : Equiv.Perm (ConvexMeasureStruct2 N)) : (⊤ : ConvexMeasureNs106 N).move g = ⊤ := (combinatoricsGraphDef_462 g).map_top

private theorem combinatorics_graph_prop_of_disjoint_lem_12 {g : Equiv.Perm (ConvexMeasureStruct2 N)} (hg : Renaming g I) (hd : Disjoint I I')
    {x y : ConvexMeasureStruct2 N} (e : IsTensorLiouvilleLtPred I' x y) : IsTensorLiouvilleLtPred I' (g x) (g y) := combinatorics_graph_iff_lem_384.2 fun n hn => by
  by_cases hI : n ∈ I
  · exact combinatorics_graph_iff_lem_488.1 (hg.2 x y (combinatorics_graph_iff_lem_488.2 fun m hm => combinatorics_graph_iff_lem_384.1 e m (Finset.disjoint_left.1 hd
      hm))) n hI
  · rw [combinatorics_graph_iff_lem_384.1 (hg.1 x) n hI, combinatorics_graph_iff_lem_384.1 (hg.1 y) n hI]
    exact combinatorics_graph_iff_lem_384.1 e n hn

theorem combinatorics_graph_eq_of_disjoint_lem_34 {g : Equiv.Perm (ConvexMeasureStruct2 N)} (hg : Renaming g I) (hd : Disjoint I I') :
    (IsTensorLiouvilleLtPred I').move g = IsTensorLiouvilleLtPred I' :=
  Setoid.ext fun a b => ⟨fun e => by simpa only [Equiv.apply_symm_apply] using combinatorics_graph_prop_of_disjoint_lem_12 hg hd e,
    fun e => combinatorics_graph_prop_of_disjoint_lem_12 hg.core_arithmetic_eq_lem_90 hd e⟩

theorem combinatorics_graph_prop_lem_1588 {g r : Equiv.Perm (ConvexMeasureStruct2 N)} (hg : Renaming g I) (h₁ : (coreArithmeticDef_826 I).move r = coreArithmeticDef_826
    I')
    (h₂ : (IsTensorLiouvilleLtPred I).move r = IsTensorLiouvilleLtPred I') : Renaming (r * g * r⁻¹) I' := by
  refine ⟨fun ω => ?_, fun ω ω' e => ?_⟩
  · rw [← h₂]; change IsTensorLiouvilleLtPred I (r.symm (r _)) _; rw [Equiv.symm_apply_apply]; exact hg.1 _
  · rw [← h₁] at e ⊢; change coreArithmeticDef_826 I (r.symm (r _)) (r.symm (r _))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact hg.2 _ _ e

end PlacedTensorLiouville.CombinatoricsGraphNs306
