module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs306CoreArithmetic1216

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
  ⟨(Set.finite_singleton a).subset (by rintro _ ⟨_, rfl⟩; rfl), fun _ => .of_forall fun _ => rfl⟩

theorem map₂ (hf : ConvexMeasureNs504 f) (hg : ConvexMeasureNs504 g) (φ : α → β → γ) : ConvexMeasureNs504 fun t => φ (f t) (g t) where
  finite := (hf.finite.image2 φ hg.finite).subset (by
    rintro _ ⟨t, rfl⟩
    exact ⟨_, ⟨t, rfl⟩, _, ⟨t, rfl⟩, rfl⟩)
  left t := by
    filter_upwards [hf.left t, hg.left t] with s h₁ h₂
    rw [h₁, h₂]

theorem map (hf : ConvexMeasureNs504 f) (φ : α → γ) : ConvexMeasureNs504 fun t => φ (f t) := hf.map₂ hf fun a _ => φ a

theorem core_arithmetic_prop_lem_2 (c : ℝ) : ConvexMeasureNs504 fun t : ℝ => t ≤ c where
  finite := Set.toFinite _
  left t := by
    rcases le_or_gt t c with h | h
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≤ t)
      exact propext (iff_of_true (hs.trans h) h)
    · filter_upwards [Ioc_mem_nhdsLE h] with s hs
      exact propext (iff_of_false hs.1.not_ge h.not_ge)

theorem computable_eq_lem_50 {f' : ℝ → α} (hf : ConvexMeasureNs504 f) (hf' : ConvexMeasureNs504 f') (c : ℝ) : ConvexMeasureNs504 fun t => if t ≤ c then f t else f' t := by
  classical
  convert (core_arithmetic_prop_lem_2 c).map₂ (hf.map₂ hf' Prod.mk) fun p z => if p then z.1 else z.2

theorem comp (hf : ConvexMeasureNs504 f) {φ : ℝ → ℝ} (hc : Continuous φ) (hm : Monotone φ) : ConvexMeasureNs504 fun t => f (φ t) where
  finite := hf.finite.subset (Set.range_comp_subset_range φ f)
  left t :=
    have maps : Set.MapsTo φ (Set.Iic t) (Set.Iic (φ t)) := fun _ hs => hm hs
    (hc.continuousWithinAt.tendsto_nhdsWithin maps).eventually (hf.left (φ t))

theorem combinatorics_graph_exists_lem_134 (hf : ConvexMeasureNs504 f) (t : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, f s = f t := by
  obtain ⟨l, hl, h⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 (hf.left t)
  exact ⟨t - l, sub_pos.2 hl, fun s hs => h (by simpa using hs)⟩

end ConvexMeasureNs504

set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {I I' : Finset N} {x x' : ConvexMeasureNs406 N} {Y Y' : ℝ → ConvexMeasureNs106 N}

theorem combinatorics_graph_prop_lem_364 (h : x.ConvexMeasureNs1992 I) : ConvexMeasureNs504 x where
  finite := h.finite
  left t := by
    obtain ⟨ε, hε, h⟩ := h.left t
    filter_upwards [Ioc_mem_nhdsLE (sub_lt_self t hε)] with s hs using h s hs

structure CombinatoricsGraphNs384 (I : Finset N) (Y : ℝ → ConvexMeasureNs106 N) : Prop where
  convex_measure_eq_lem_2594 : ConvexMeasureNs504 Y
  mono : Monotone Y
  on : ∀ t, (Y t).ArtinGaloisNs2186 I
  low : ∃ t, Y t ≤ coreArithmeticDef_826 I
  high : ∃ t, Y t = ⊤

def IsCombinatoricsGraphLePred8 (I : Finset N) (Y : ℝ → ConvexMeasureNs106 N) : ConvexMeasureNs406 N := fun t => if t ≤ 0 then Y t ⊓ IsTensorLiouvilleLtPred I else Y t

theorem combinatorics_graph_eq_lem_1532 (x : ConvexMeasureNs406 N) (I : Finset N) (t : ℝ) : (x.core_arithmetic_eq_lem_110 I t).ArtinGaloisNs2186 I := le_sup_right

theorem combinatorics_graph_eq_lem_4194 (h : ∀ t, (Y t).ArtinGaloisNs2186 I) : (IsCombinatoricsGraphLePred8 I Y).core_arithmetic_eq_lem_110 I = Y := by
  funext t
  rw [ConvexMeasureNs406.core_arithmetic_eq_lem_110, IsCombinatoricsGraphLePred8]
  split_ifs
  exacts [combinatorics_graph_eq_lem_2346 (h t), sup_eq_left.2 (h t)]

theorem combinatorics_graph_eq_lem_180 (h : x.ConvexMeasureNs1992 I) : IsCombinatoricsGraphLePred8 I (x.core_arithmetic_eq_lem_110 I) = x := by
  funext t
  rw [IsCombinatoricsGraphLePred8]
  split_ifs with ht
  exacts [(h.neg t ht).symm, sup_eq_left.2 (h.pos t (not_le.1 ht))]

theorem combinatorics_graph_prop_lem_30 (h : x.ConvexMeasureNs1992 I) : CombinatoricsGraphNs384 I (x.core_arithmetic_eq_lem_110 I) where
  convex_measure_eq_lem_2594 := (combinatorics_graph_prop_lem_364 h).map (· ⊔ coreArithmeticDef_826 I)
  mono _ _ st := sup_le_sup_right (h.mono st) _
  on := combinatorics_graph_eq_lem_1532 x I
  low := h.low.imp fun t ht => by rw [ConvexMeasureNs406.core_arithmetic_eq_lem_110, ht, bot_sup_eq]
  high := h.high.imp fun t ht => by rw [ConvexMeasureNs406.core_arithmetic_eq_lem_110, ht, top_sup_eq]

theorem CombinatoricsGraphNs384.combinatorics_graph_eq_lem_2312 (h : CombinatoricsGraphNs384 I Y) : (IsCombinatoricsGraphLePred8 I Y).ConvexMeasureNs1992 I := by
  have convex_measure_eq_lem_2594 : ConvexMeasureNs504 (IsCombinatoricsGraphLePred8 I Y) := (h.convex_measure_eq_lem_2594.map (· ⊓ IsTensorLiouvilleLtPred I)).computable_eq_lem_50 h.convex_measure_eq_lem_2594 0
  refine ⟨fun s t st => ?_, convex_measure_eq_lem_2594.finite, convex_measure_eq_lem_2594.combinatorics_graph_exists_lem_134, ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [IsCombinatoricsGraphLePred8, IsCombinatoricsGraphLePred8]
    split_ifs with hs ht ht
    exacts [inf_le_inf_right _ (h.mono st), inf_le_left.trans (h.mono st), absurd (st.trans ht) hs, h.mono st]
  · obtain ⟨t, ht⟩ := h.low
    exact ⟨min t 0, (ite_eq_left (min_le_right _ _)).trans (combinatorics_graph_subset_lem_18 ((h.mono (min_le_left _ _)).trans ht))⟩
  · obtain ⟨t, ht⟩ := h.high
    exact ⟨max t 1, (ite_eq_right (zero_lt_one.trans_le (le_max_right _ _)).not_ge).trans
      (top_le_iff.1 (ht.ge.trans (h.mono (le_max_left _ _))))⟩
  · rw [IsCombinatoricsGraphLePred8, ite_eq_right ht.not_ge]
    exact h.on t
  · rw [combinatorics_graph_eq_lem_4194 h.on, IsCombinatoricsGraphLePred8, ite_eq_left ht]

theorem CombinatoricsGraphNs384.comp (h : CombinatoricsGraphNs384 I Y) {φ : ℝ → ℝ} (hc : Continuous φ) (hm : Monotone φ) (hs : φ.Surjective) :
    CombinatoricsGraphNs384 I fun t => Y (φ t) :=
  ⟨h.convex_measure_eq_lem_2594.comp hc hm, h.mono.comp hm, fun _ => h.on _, hs.exists.1 h.low, hs.exists.1 h.high⟩

theorem CombinatoricsGraphNs384.convex_measure_prop_lem_8 (h : CombinatoricsGraphNs384 I Y) (h' : CombinatoricsGraphNs384 I' Y') : CombinatoricsGraphNs384 (I ∪ I') fun t => Y t ⊓ Y' t where
  convex_measure_eq_lem_2594 := h.convex_measure_eq_lem_2594.map₂ h'.convex_measure_eq_lem_2594 (· ⊓ ·)
  mono := h.mono.inf h'.mono
  on t := combinatorics_graph_eq_lem_4990 (h.on t) (h'.on t)
  low := by
    obtain ⟨t, ht⟩ := h.low
    obtain ⟨t', ht'⟩ := h'.low
    refine ⟨min t t', fun a b e => combinatorics_graph_iff_lem_488.2 fun n hn => ?_⟩
    rcases Finset.mem_union.1 hn with hn | hn
    exacts [combinatorics_graph_iff_lem_488.1 (ht (h.mono (min_le_left _ _) e.1)) n hn,
      combinatorics_graph_iff_lem_488.1 (ht' (h'.mono (min_le_right _ _) e.2)) n hn]
  high := by
    obtain ⟨t, ht⟩ := h.high
    obtain ⟨t', ht'⟩ := h'.high
    exact ⟨max t t', top_le_iff.1 (le_inf (ht.ge.trans (h.mono (le_max_left _ _)))
      (ht'.ge.trans (h'.mono (le_max_right _ _))))⟩

theorem combinatorics_graph_le_lem_1930 {Z : ConvexMeasureNs106 N} (h : Z.ArtinGaloisNs2186 I) (a b : ℝ) (hab : a ≤ b) :
    CombinatoricsGraphNs384 I fun t => if t ≤ a then coreArithmeticDef_826 I else if t ≤ b then Z else ⊤ where
  convex_measure_eq_lem_2594 := (ConvexMeasureNs504.const _).computable_eq_lem_50 ((ConvexMeasureNs504.const _).computable_eq_lem_50 (ConvexMeasureNs504.const _) b) a
  mono s t st := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact le_top | exact h | (exfalso; linarith)
  on t := by
    split_ifs
    exacts [le_rfl, h, le_top]
  low := ⟨a, (ite_eq_left le_rfl).le⟩
  high := ⟨b + 1, by rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]⟩

theorem convex_measure_eq_lem_5782 (Z : ConvexMeasureNs106 N) (I : Finset N) :
    F Z = IsCombinatoricsGraphLePred8 I fun t => if t ≤ 0 then coreArithmeticDef_826 I else if t ≤ 1 then Z else ⊤ := by
  funext t
  rw [F, IsCombinatoricsGraphLePred8]
  split_ifs
  exacts [combinatorics_graph_le_lem_2908.symm, rfl, rfl]

theorem combinatorics_graph_le_lem_2818 (Z : ConvexMeasureNs106 N) (I : Finset N) :
    ArtinGaloisNs2422 Z I = IsCombinatoricsGraphLePred8 I fun t => if t ≤ -1 then coreArithmeticDef_826 I else if t ≤ 0 then Z else ⊤ := by
  funext t
  rw [ArtinGaloisNs2422, IsCombinatoricsGraphLePred8]
  split_ifs
  exacts [combinatorics_graph_le_lem_2908.symm, by exfalso; linarith, rfl, rfl]

theorem combinatorics_graph_iff_lem_4 (ϱ : ℝ) (I : Finset N) (x : ConvexMeasureNs406 N) : x.lift ϱ I = IsCombinatoricsGraphLePred8 I fun t => x.core_arithmetic_eq_lem_110 I (t - ϱ) := rfl

theorem combinatorics_graph_iff_lem_194 {ξ t : ℝ} (hξ : 0 < ξ) : t / ξ ≤ 0 ↔ t ≤ 0 := by rw [div_le_iff₀ hξ, zero_mul]

theorem disjoint_eq_lem_40 {ξ : ℝ} (hξ : 0 < ξ) : (IsCombinatoricsGraphLePred8 I Y).tensorLiouvilleDef_6 ξ = IsCombinatoricsGraphLePred8 I fun t => Y (t / ξ) := by
  funext t
  simp only [tensorLiouvilleDef_6, IsCombinatoricsGraphLePred8, combinatorics_graph_iff_lem_194 hξ]

theorem combinatorics_graph_eq_of_disjoint_lem_46 (h : ∀ t, (Y t).ArtinGaloisNs2186 I) (h' : ∀ t, (Y' t).ArtinGaloisNs2186 I') (hd : Disjoint I I') :
    (IsCombinatoricsGraphLePred8 I Y).add (IsCombinatoricsGraphLePred8 I' Y') = IsCombinatoricsGraphLePred8 (I ∪ I') fun t => Y t ⊓ Y' t := by
  funext t
  simp only [add, IsCombinatoricsGraphLePred8]
  split_ifs
  exacts [combinatorics_graph_eq_of_disjoint_lem_26 (h t) (h' t) hd, rfl]

theorem combinatorics_graph_eq_lem_988 {g : Equiv.Perm (ConvexMeasureStruct2 N)} (h : (IsTensorLiouvilleLtPred I).move g = IsTensorLiouvilleLtPred I') :
    (IsCombinatoricsGraphLePred8 I Y).move g = IsCombinatoricsGraphLePred8 I' fun t => (Y t).move g := by
  funext t
  simp only [ConvexMeasureNs406.move, IsCombinatoricsGraphLePred8]
  split_ifs
  exacts [by rw [ConvexMeasureNs106.convex_measure_eq_lem_182, h], rfl]

theorem CombinatoricsGraphNs384.move (h : CombinatoricsGraphNs384 I Y) {g : Equiv.Perm (ConvexMeasureStruct2 N)} (hg : (coreArithmeticDef_826 I).move g = coreArithmeticDef_826 I') :
    CombinatoricsGraphNs384 I' fun t => (Y t).move g where
  convex_measure_eq_lem_2594 := h.convex_measure_eq_lem_2594.map _
  mono := (mono_eq_lem_36 g).comp h.mono
  on t := hg.ge.trans (mono_eq_lem_36 g (h.on t))
  low := h.low.imp fun _ ht => (mono_eq_lem_36 g ht).trans hg.le
  high := h.high.imp fun _ ht => by rw [ht, disjoint_eq_lem_72]

theorem combinatorics_graph_eq_of_disjoint_lem_2 (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I') (hd : Disjoint I I') :
    x.add x' = IsCombinatoricsGraphLePred8 (I ∪ I') fun t => x.core_arithmetic_eq_lem_110 I t ⊓ x'.core_arithmetic_eq_lem_110 I' t := by
  rw [← combinatorics_graph_eq_of_disjoint_lem_46 (combinatorics_graph_eq_lem_1532 x I) (combinatorics_graph_eq_lem_1532 x' I') hd, combinatorics_graph_eq_lem_180 h, combinatorics_graph_eq_lem_180 h']

theorem combinatorics_graph_eq_lem_5598 (h : x.ConvexMeasureNs1992 I) (h' : x.ConvexMeasureNs1992 I') : x.ConvexMeasureNs1992 (I ∩ I') := by
  refine ⟨h.mono, h.finite, h.left, h.low, h.high, fun t ht => combinatorics_graph_mem_lem_56 (h.pos t ht) (h'.pos t ht), fun t ht => ?_⟩
  have h_step_hyp_10930 : ∀ {J}, x.ConvexMeasureNs1992 J → CombinatoricsGraphNs858 J (x t) := fun matrix_eq_zero_lem_168 => matrix_eq_zero_lem_168.neg t ht ▸ combinatorics_graph_eq_lem_1140 (combinatorics_graph_eq_lem_1532 x _ t)
  exact ((h_step_hyp_10930 h).convex_measure_eq_lem_2 (h_step_hyp_10930 h')).combinatorics_graph_le_lem_1530
    (combinatorics_graph_le_lem_710 ((h.neg t ht).le.trans inf_le_right) ((h'.neg t ht).le.trans inf_le_right))

end PlacedTensorLiouville.CombinatoricsGraphNs306
