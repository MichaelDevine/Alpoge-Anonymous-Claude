module
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs306CoreArithmetic1216Part2

@[expose] public section

open Filter Topology
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs306
open CombinatoricsGraphNs422 ConvexMeasureNs406

structure ConvexMeasureNs504 {α : Type*} (f : ℝ → α) : Prop where
  finite : (Set.range f).Finite
  left : ∀ t, ∀ᶠ s in 𝓝[≤] t, f s = f t

namespace ConvexMeasureNs504
variable {α β γ : Type*} {f : ℝ → α} {g : ℝ → β}

theorem const (a : α) : ConvexMeasureNs504 fun _ : ℝ => a :=
  ⟨(Set.finite_singleton a).subset Set.range_const_subset, fun _ => .of_forall fun _ => rfl⟩

theorem map₂ (hf : ConvexMeasureNs504 f) (hg : ConvexMeasureNs504 g) (φ : α → β → γ) : ConvexMeasureNs504 fun t => φ (f t) (g t) :=
  ⟨(hf.finite.image2 φ hg.finite).subset
      (Set.range_subset_iff.2 fun t => Set.mem_image2_of_mem ⟨t, rfl⟩ ⟨t, rfl⟩),
    fun t => ((hf.left t).and (hg.left t)).mono fun s h => by rw [h.1, h.2]⟩

theorem map (hf : ConvexMeasureNs504 f) (φ : α → γ) : ConvexMeasureNs504 fun t => φ (f t) :=
  hf.map₂ (const ()) fun a _ => φ a

theorem core_arithmetic_prop_lem_2 (c : ℝ) : ConvexMeasureNs504 fun t : ℝ => t ≤ c := by
  refine ⟨Set.toFinite _, fun t => ?_⟩
  rcases le_or_gt t c with h | h
  · exact eventually_nhdsWithin_of_forall fun s hs => propext (iff_of_true (le_trans hs h) h)
  · exact eventually_nhdsWithin_of_eventually_nhds ((lt_mem_nhds h).mono fun s hs =>
      propext (iff_of_false (not_le.2 hs) (not_le.2 h)))

theorem computable_eq_lem_50 {f' : ℝ → α} (hf : ConvexMeasureNs504 f) (hf' : ConvexMeasureNs504 f') (c : ℝ) : ConvexMeasureNs504 fun t => if t ≤ c then f t else f' t := by
  classical
  convert (core_arithmetic_prop_lem_2 c).map₂ (hf.map₂ hf' Prod.mk) fun b p => if b then p.1 else p.2

theorem comp (hf : ConvexMeasureNs504 f) {φ : ℝ → ℝ} (hc : Continuous φ) (hm : Monotone φ) : ConvexMeasureNs504 fun t => f (φ t) :=
  ⟨hf.finite.subset (Set.range_comp_subset_range φ f), fun t =>
    ((hc.continuousWithinAt.tendsto_nhdsWithin fun _ hs => hm hs :
      Tendsto φ (𝓝[≤] t) (𝓝[≤] (φ t))).eventually (hf.left (φ t)))⟩

theorem combinatorics_graph_exists_lem_134 (hf : ConvexMeasureNs504 f) (t : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, f s = f t := by
  obtain ⟨l, hl, h⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 (hf.left t)
  exact ⟨t - l, sub_pos.2 hl, fun s hs => h (by rwa [sub_sub_cancel] at hs)⟩

end ConvexMeasureNs504

set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {I I' : Finset N} {x x' : ConvexMeasureNs406 N} {Y Y' : ℝ → ConvexMeasureNs106 N}

theorem combinatorics_graph_prop_lem_364 (h : x.ConvexMeasureNs1992 I) : ConvexMeasureNs504 x :=
  ⟨h.finite, fun t => by
    obtain ⟨ε, hε, hs⟩ := h.left t
    exact mem_nhdsLE_iff_exists_Ioc_subset.2 ⟨t - ε, sub_lt_self t hε, hs⟩⟩

structure CombinatoricsGraphNs384 (I : Finset N) (Y : ℝ → ConvexMeasureNs106 N) : Prop where
  convex_measure_eq_lem_2594 : ConvexMeasureNs504 Y
  mono : Monotone Y
  on : ∀ t, (Y t).ArtinGaloisNs2186 I
  low : ∃ t, Y t ≤ coreArithmeticDef_826 I
  high : ∃ t, Y t = ⊤

def IsCombinatoricsGraphLePred8 (I : Finset N) (Y : ℝ → ConvexMeasureNs106 N) : ConvexMeasureNs406 N := fun t => if t ≤ 0 then Y t ⊓ IsTensorLiouvilleLtPred I else Y t

private theorem combinatorics_graph_eq_lem_3130 (h : ConvexMeasureNs504 Y) : ConvexMeasureNs504 (IsCombinatoricsGraphLePred8 I Y) :=
  ConvexMeasureNs504.computable_eq_lem_50 (h.map (· ⊓ IsTensorLiouvilleLtPred I)) h 0

theorem combinatorics_graph_eq_lem_1532 (x : ConvexMeasureNs406 N) (I : Finset N) (t : ℝ) : (x.core_arithmetic_eq_lem_110 I t).ArtinGaloisNs2186 I := le_sup_right

theorem combinatorics_graph_eq_lem_4194 (h : ∀ t, (Y t).ArtinGaloisNs2186 I) : (IsCombinatoricsGraphLePred8 I Y).core_arithmetic_eq_lem_110 I = Y := by
  funext t
  simp only [ConvexMeasureNs406.core_arithmetic_eq_lem_110, IsCombinatoricsGraphLePred8]
  split_ifs
  exacts [combinatorics_graph_eq_lem_2346 (h t), sup_eq_left.2 (h t)]

theorem combinatorics_graph_eq_lem_180 (h : x.ConvexMeasureNs1992 I) : IsCombinatoricsGraphLePred8 I (x.core_arithmetic_eq_lem_110 I) = x := by
  funext t
  simp only [IsCombinatoricsGraphLePred8]
  split_ifs with ht
  exacts [(h.neg t ht).symm, sup_eq_left.2 (h.pos t (not_le.1 ht))]

theorem combinatorics_graph_prop_lem_30 (h : x.ConvexMeasureNs1992 I) : CombinatoricsGraphNs384 I (x.core_arithmetic_eq_lem_110 I) where
  convex_measure_eq_lem_2594 := (combinatorics_graph_prop_lem_364 h).map (· ⊔ coreArithmeticDef_826 I)
  mono _ _ hst := sup_le_sup_right (h.mono hst) _
  on := combinatorics_graph_eq_lem_1532 x I
  low := h.low.imp fun t ht => show x t ⊔ coreArithmeticDef_826 I ≤ coreArithmeticDef_826 I by rw [ht, bot_sup_eq]
  high := h.high.imp fun t ht => show x t ⊔ coreArithmeticDef_826 I = ⊤ by rw [ht, top_sup_eq]

theorem CombinatoricsGraphNs384.combinatorics_graph_eq_lem_2312 (h : CombinatoricsGraphNs384 I Y) : (IsCombinatoricsGraphLePred8 I Y).ConvexMeasureNs1992 I where
  mono s t hst := by
    simp only [IsCombinatoricsGraphLePred8]
    split_ifs with hs ht ht
    exacts [inf_le_inf_right _ (h.mono hst), inf_le_left.trans (h.mono hst),
      absurd (hst.trans ht) hs, h.mono hst]
  finite := (combinatorics_graph_eq_lem_3130 h.convex_measure_eq_lem_2594).finite
  left := (combinatorics_graph_eq_lem_3130 h.convex_measure_eq_lem_2594).combinatorics_graph_exists_lem_134
  low := h.low.elim fun t ht => ⟨min t 0, by
    simpa only [IsCombinatoricsGraphLePred8, ite_eq_left (min_le_right t 0)] using
      combinatorics_graph_subset_lem_18 ((h.mono (min_le_left t 0)).trans ht)⟩
  high := h.high.elim fun t ht => ⟨max t 1, by
    simpa only [IsCombinatoricsGraphLePred8, ite_eq_right (not_le.2 (one_pos.trans_le (le_max_right t 1)))] using
      top_unique (ht.ge.trans (h.mono (le_max_left t 1)))⟩
  pos t ht := by simpa only [IsCombinatoricsGraphLePred8, ite_eq_right (not_le.2 ht)] using h.on t
  neg t ht := by simp only [combinatorics_graph_eq_lem_4194 h.on, IsCombinatoricsGraphLePred8, ite_eq_left ht]

theorem CombinatoricsGraphNs384.comp (h : CombinatoricsGraphNs384 I Y) {φ : ℝ → ℝ} (hc : Continuous φ) (hm : Monotone φ) (hs : φ.Surjective) :
    CombinatoricsGraphNs384 I fun t => Y (φ t) where
  convex_measure_eq_lem_2594 := h.convex_measure_eq_lem_2594.comp hc hm
  mono := h.mono.comp hm
  on t := h.on (φ t)
  low := hs.exists.1 h.low
  high := hs.exists.1 h.high

theorem CombinatoricsGraphNs384.convex_measure_prop_lem_8 (h : CombinatoricsGraphNs384 I Y) (h' : CombinatoricsGraphNs384 I' Y') : CombinatoricsGraphNs384 (I ∪ I') fun t => Y t ⊓ Y' t where
  convex_measure_eq_lem_2594 := h.convex_measure_eq_lem_2594.map₂ h'.convex_measure_eq_lem_2594 (· ⊓ ·)
  mono _ _ hst := inf_le_inf (h.mono hst) (h'.mono hst)
  on t := combinatorics_graph_eq_lem_4990 (h.on t) (h'.on t)
  low := h.low.elim fun t ht => h'.low.elim fun t' ht' =>
    ⟨min t t', (inf_le_inf ((h.mono (min_le_left t t')).trans ht)
      ((h'.mono (min_le_right t t')).trans ht')).trans fun _ _ e =>
      combinatorics_graph_iff_lem_488.2 fun n hn => (Finset.mem_union.1 hn).elim (combinatorics_graph_iff_lem_488.1 e.1 n) (combinatorics_graph_iff_lem_488.1 e.2 n)⟩
  high := h.high.elim fun t ht => h'.high.elim fun t' ht' => ⟨max t t', by
    rw [top_unique (ht.ge.trans (h.mono (le_max_left t t'))),
      top_unique (ht'.ge.trans (h'.mono (le_max_right t t'))), inf_top_eq]⟩

theorem combinatorics_graph_le_lem_1930 {Z : ConvexMeasureNs106 N} (h : Z.ArtinGaloisNs2186 I) (a b : ℝ) (hab : a ≤ b) :
    CombinatoricsGraphNs384 I fun t => if t ≤ a then coreArithmeticDef_826 I else if t ≤ b then Z else ⊤ where
  convex_measure_eq_lem_2594 := (ConvexMeasureNs504.const _).computable_eq_lem_50 ((ConvexMeasureNs504.const _).computable_eq_lem_50 (ConvexMeasureNs504.const _) b) a
  mono s t hst := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact h | exact le_top | linarith
  on t := show coreArithmeticDef_826 I ≤ _ by split_ifs; exacts [le_rfl, h, le_top]
  low := ⟨a, by rw [ite_eq_left le_rfl]⟩
  high := ⟨b + 1, by rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]⟩

theorem convex_measure_eq_lem_5782 (Z : ConvexMeasureNs106 N) (I : Finset N) :
    F Z = IsCombinatoricsGraphLePred8 I fun t => if t ≤ 0 then coreArithmeticDef_826 I else if t ≤ 1 then Z else ⊤ := by
  funext t
  simp only [ConvexMeasureNs406.F, IsCombinatoricsGraphLePred8]
  split_ifs <;> first | rfl | exact combinatorics_graph_le_lem_2908.symm

theorem combinatorics_graph_le_lem_2818 (Z : ConvexMeasureNs106 N) (I : Finset N) :
    ArtinGaloisNs2422 Z I = IsCombinatoricsGraphLePred8 I fun t => if t ≤ -1 then coreArithmeticDef_826 I else if t ≤ 0 then Z else ⊤ := by
  funext t
  simp only [ConvexMeasureNs406.ArtinGaloisNs2422, IsCombinatoricsGraphLePred8]
  split_ifs <;> first | rfl | exact combinatorics_graph_le_lem_2908.symm | linarith

theorem combinatorics_graph_iff_lem_4 (ϱ : ℝ) (I : Finset N) (x : ConvexMeasureNs406 N) : x.lift ϱ I = IsCombinatoricsGraphLePred8 I fun t => x.core_arithmetic_eq_lem_110 I (t - ϱ) :=
  rfl

theorem combinatorics_graph_iff_lem_194 {ξ t : ℝ} (hξ : 0 < ξ) : t / ξ ≤ 0 ↔ t ≤ 0 := by
  rw [div_le_iff₀ hξ, zero_mul]

theorem disjoint_eq_lem_40 {ξ : ℝ} (hξ : 0 < ξ) : (IsCombinatoricsGraphLePred8 I Y).tensorLiouvilleDef_6 ξ = IsCombinatoricsGraphLePred8 I fun t => Y (t / ξ) := by
  funext t
  simp only [ConvexMeasureNs406.tensorLiouvilleDef_6, IsCombinatoricsGraphLePred8, combinatorics_graph_iff_lem_194 hξ]

theorem combinatorics_graph_eq_of_disjoint_lem_46 (h : ∀ t, (Y t).ArtinGaloisNs2186 I) (h' : ∀ t, (Y' t).ArtinGaloisNs2186 I') (hd : Disjoint I I') :
    (IsCombinatoricsGraphLePred8 I Y).add (IsCombinatoricsGraphLePred8 I' Y') = IsCombinatoricsGraphLePred8 (I ∪ I') fun t => Y t ⊓ Y' t := by
  funext t
  simp only [ConvexMeasureNs406.add, IsCombinatoricsGraphLePred8]
  split_ifs
  exacts [combinatorics_graph_eq_of_disjoint_lem_26 (h t) (h' t) hd, rfl]

theorem combinatorics_graph_eq_lem_988 {g : Equiv.Perm (ConvexMeasureStruct2 N)} (h : (IsTensorLiouvilleLtPred I).move g = IsTensorLiouvilleLtPred I') :
    (IsCombinatoricsGraphLePred8 I Y).move g = IsCombinatoricsGraphLePred8 I' fun t => (Y t).move g := by
  funext t
  simp only [ConvexMeasureNs406.move, IsCombinatoricsGraphLePred8]
  split_ifs
  exacts [by rw [← h]; exact (combinatoricsGraphDef_462 g).map_inf _ _, rfl]

theorem CombinatoricsGraphNs384.move (h : CombinatoricsGraphNs384 I Y) {g : Equiv.Perm (ConvexMeasureStruct2 N)} (hg : (coreArithmeticDef_826 I).move g = coreArithmeticDef_826 I') :
    CombinatoricsGraphNs384 I' fun t => (Y t).move g where
  convex_measure_eq_lem_2594 := h.convex_measure_eq_lem_2594.map (ConvexMeasureNs106.move g)
  mono := (mono_eq_lem_36 g).comp h.mono
  on t := show coreArithmeticDef_826 I' ≤ _ by rw [← hg]; exact mono_eq_lem_36 g (h.on t)
  low := h.low.imp fun t ht => by rw [← hg]; exact mono_eq_lem_36 g ht
  high := h.high.imp fun t ht => by rw [ht, disjoint_eq_lem_72]

theorem combinatorics_graph_eq_of_disjoint_lem_2 (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I') (hd : Disjoint I I') :
    x.add x' = IsCombinatoricsGraphLePred8 (I ∪ I') fun t => x.core_arithmetic_eq_lem_110 I t ⊓ x'.core_arithmetic_eq_lem_110 I' t :=
  by rw [← combinatorics_graph_eq_of_disjoint_lem_46 (combinatorics_graph_eq_lem_1532 x I) (combinatorics_graph_eq_lem_1532 x' I') hd, combinatorics_graph_eq_lem_180 h, combinatorics_graph_eq_lem_180 h']

theorem combinatorics_graph_eq_lem_5598 (h : x.ConvexMeasureNs1992 I) (h' : x.ConvexMeasureNs1992 I') : x.ConvexMeasureNs1992 (I ∩ I') :=
  { h with
    pos := fun t ht => combinatorics_graph_mem_lem_56 (h.pos t ht) (h'.pos t ht)
    neg := fun t ht => by
      have b {J} (matrix_eq_zero_lem_168 : x.ConvexMeasureNs1992 J) : CombinatoricsGraphNs858 J (x t) ∧ x t ≤ IsTensorLiouvilleLtPred J := by
        rw [matrix_eq_zero_lem_168.neg t ht]; exact ⟨combinatorics_graph_eq_lem_1140 (combinatorics_graph_eq_lem_1532 x J t), inf_le_right⟩
      exact ((b h).1.convex_measure_eq_lem_2 (b h').1).combinatorics_graph_le_lem_1530 (combinatorics_graph_le_lem_710 (b h).2 (b h').2) }

end PlacedTensorLiouville.CombinatoricsGraphNs306
