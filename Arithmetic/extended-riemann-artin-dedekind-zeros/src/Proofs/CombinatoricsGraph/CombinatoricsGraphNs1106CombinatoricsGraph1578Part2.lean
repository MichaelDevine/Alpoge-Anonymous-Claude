module

public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphLePart2
public import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIffPart2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs1106
variable {I I' : Finset matrixDef_658} {x x' : ConvexMeasureNs406 matrixDef_658}

theorem combinatorics_graph_prop_lem_1578 {g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)} (hg : Renaming g I) : Renaming g.symm I := by
  classical
  have hoff (ω : ConvexMeasureStruct2 matrixDef_658) n (hn : n ∉ I) : g.symm ω n = ω n := by
    simpa using (CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.1 (hg.1 (g.symm ω)) n hn).symm
  refine ⟨fun ω => CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.2 fun n hn => hoff ω n hn,
    fun ω ω' h => CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.2 fun n hn => ?_⟩
  let η : ConvexMeasureStruct2 matrixDef_658 := fun m => if m ∈ I then g.symm ω' m else g.symm ω m
  have hη : g η = ω := funext fun m => by
    by_cases hm : m ∈ I
    · have h1 := CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.1 (hg.2 η (g.symm ω')
        (CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.2 fun k hk => by simp [η, hk])) m hm
      rw [h1, Equiv.apply_symm_apply, CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.1 h m hm]
    · rw [CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.1 (hg.1 η) m hm]
      simp [η, hm, hoff ω m hm]
  rw [← show η = g.symm ω by simp [← hη]]
  simp [η, hn]

theorem combinatorics_graph_prop_of_mono_lem (mono : Monotone x) (finite : (Set.range x).Finite)
    (left : ∀ t, 0 < t → ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, x s = x t) (high : ∃ t, x t = ⊤)
    (pos : ∀ t, 0 < t → ConvexMeasureNs106.ArtinGaloisNs2186 (x t) I) (neg : ∀ t ≤ 0, x t = ⊥) : CombinatoricsGraphNs406 I x := by
  have hon : x.ConvexMeasureNs1992 I := by
    refine ⟨mono, finite, fun t => ?_, ⟨0, neg 0 le_rfl⟩, high, pos, fun t ht => ?_⟩
    · rcases lt_or_ge 0 t with ht | ht
      · exact left t ht
      · exact ⟨1, one_pos, fun s hs => by rw [neg t ht, neg s (hs.2.trans ht)]⟩
    · classical
      refine (neg t ht).trans (le_antisymm bot_le fun a b hab => ?_)
      rw [ConvexMeasureNs406.core_arithmetic_eq_lem_110, neg t ht, bot_sup_eq, Setoid.inf_iff_and, CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488, CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384] at hab
      rw [Setoid.bot_def]
      exact funext fun n => if hn : n ∈ I then hab.1 n hn else hab.2 n hn
  exact ⟨⟨⟨I, hon⟩, neg⟩, hon⟩

theorem combinatorics_graph_eq_lem_1630 (h : CombinatoricsGraphNs406 I x) (hI : I ⊆ I') : CombinatoricsGraphNs406 I' x := ⟨h.1, CombinatoricsGraphNs422.combinatorics_graph_prop_lem_668 h.2 hI⟩

theorem combinatorics_graph_lt_lem_304 (I : Finset matrixDef_658) : CombinatoricsGraphNs406 I ConvexMeasureNs406.mvpoly_poly_eq_lem_20 :=
  ⟨⟨⟨∅, CombinatoricsGraphNs422.combinatorics_graph_prop_lem_654⟩, fun t ht => by simp [CombinatoricsGraphNs422.combinatorics_graph_le_lem, ht]⟩,
    CombinatoricsGraphNs422.combinatorics_graph_prop_lem_668 CombinatoricsGraphNs422.combinatorics_graph_prop_lem_654 (Finset.empty_subset I)⟩

theorem combinatorics_graph_eq_lem_4150 (h : CombinatoricsGraphNs406 I x) {y : ℝ} (hy : 0 < y) : CombinatoricsGraphNs406 I (x.tensorLiouvilleDef_6 y) := by
  refine combinatorics_graph_prop_of_mono_lem (fun s t hst => h.2.mono (div_le_div_of_nonneg_right hst hy.le))
    (h.2.finite.subset (Set.range_comp_subset_range (· / y) x)) (fun t _ => ?_) ?_
    (fun t ht => h.2.pos _ (div_pos ht hy))
    (fun t ht => h.1.2 _ (div_nonpos_of_nonpos_of_nonneg ht hy.le))
  · obtain ⟨ε, hε, hc⟩ := h.2.left (t / y)
    refine ⟨ε * y, mul_pos hε hy, fun s hs => hc _ ⟨?_, div_le_div_of_nonneg_right hs.2 hy.le⟩⟩
    rw [sub_lt_comm, ← sub_div, div_lt_iff₀ hy]
    linarith [hs.1]
  · obtain ⟨t, ht⟩ := h.2.high
    exact ⟨t * y, by simp [ConvexMeasureNs406.tensorLiouvilleDef_6, hy.ne', ht]⟩

theorem convex_measure_eq_lem_6984 (x : ConvexMeasureNs406 matrixDef_658) : IsCombinatoricsGraphLePred62 x 0 = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 := by simp [IsCombinatoricsGraphLePred62]

theorem combinatorics_graph_eq_lem_598 (h : CombinatoricsGraphNs406 I x) (y : ℝ) : CombinatoricsGraphNs406 I (IsCombinatoricsGraphLePred62 x y) := by
  unfold IsCombinatoricsGraphLePred62; split_ifs with hy
  exacts [combinatorics_graph_lt_lem_304 I, combinatorics_graph_eq_lem_4150 h (not_le.1 hy)]

theorem combinatorics_graph_eq_lem_568 (h : x.Chain2) (y : ℝ) : (IsCombinatoricsGraphLePred62 x y).Chain2 :=
  let ⟨_, hI⟩ := h.1; (combinatorics_graph_eq_lem_598 ⟨h, hI⟩ y).1

private theorem combinatorics_graph_le_lem_2584 (h : CombinatoricsGraphNs406 I x) (h' : CombinatoricsGraphNs406 I x') : CombinatoricsGraphNs406 I (x.add x') := by
  have e : x.add x' = fun t => x t ⊓ x' t := funext fun t => by
    unfold ConvexMeasureNs406.add; split_ifs with ht
    exacts [by simp [h.1.2 t ht, h'.1.2 t ht], rfl]
  rw [e]
  refine combinatorics_graph_prop_of_mono_lem (fun s t hst => inf_le_inf (h.2.mono hst) (h'.2.mono hst))
    ((h.2.finite.image2 (· ⊓ ·) h'.2.finite).subset ?_) (fun t _ => ?_) ?_
    (fun t ht => le_inf (h.2.pos t ht) (h'.2.pos t ht))
    (fun t ht => by simp [h.1.2 t ht, h'.1.2 t ht])
  · rintro _ ⟨t, rfl⟩; exact Set.mem_image2_of_mem ⟨t, rfl⟩ ⟨t, rfl⟩
  · obtain ⟨a, ha, hc⟩ := h.2.left t
    obtain ⟨b, hb, hc'⟩ := h'.2.left t
    refine ⟨min a b, lt_min ha hb, fun s hs => ?_⟩
    simp only [hc s ⟨by linarith [hs.1, min_le_left a b], hs.2⟩,
      hc' s ⟨by linarith [hs.1, min_le_right a b], hs.2⟩]
  · obtain ⟨a, ha⟩ := h.2.high
    obtain ⟨b, hb⟩ := h'.2.high
    exact ⟨max a b, eq_top_iff.2 (le_inf (ha.symm.trans_le (h.2.mono (le_max_left a b)))
      (hb.symm.trans_le (h'.2.mono (le_max_right a b))))⟩

theorem combinatorics_graph_eq_lem_1902 (h : CombinatoricsGraphNs406 I x) (h' : CombinatoricsGraphNs406 I' x') : CombinatoricsGraphNs406 (I ∪ I') (x.add x') :=
  combinatorics_graph_le_lem_2584 (combinatorics_graph_eq_lem_1630 h Finset.subset_union_left) (combinatorics_graph_eq_lem_1630 h' Finset.subset_union_right)

theorem combinatorics_graph_eq_lem_642 (h : CombinatoricsGraphNs406 I x) {g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)} (hg : Renaming g I) :
    CombinatoricsGraphNs406 I (x.move g) := by
  have hon := CombinatoricsGraphNs422.combinatorics_graph_prop_lem_1470 h.2 hg (combinatorics_graph_prop_lem_1578 hg)
  refine ⟨⟨⟨I, hon⟩, fun t ht => ?_⟩, hon⟩
  show CombinatoricsGraphNs422.combinatoricsGraphDef_462 g (x t) = ⊥
  rw [h.1.2 t ht, map_bot]

theorem combinatorics_graph_lt_lem_4 (x : ConvexMeasureNs406 matrixDef_658) : x.add ConvexMeasureNs406.mvpoly_poly_eq_lem_20 = x ∧ ConvexMeasureNs406.mvpoly_poly_eq_lem_20.add x = x := by
  constructor <;> funext t <;> unfold ConvexMeasureNs406.add <;> split_ifs <;> simp [CombinatoricsGraphNs422.combinatorics_graph_le_lem, *]

theorem combinatorics_graph_eq_lem_5764 (g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)) : (ConvexMeasureNs406.mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 matrixDef_658).move g = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 := by
  funext t
  show CombinatoricsGraphNs422.combinatoricsGraphDef_462 g _ = _
  rw [CombinatoricsGraphNs422.combinatorics_graph_le_lem]
  split_ifs <;> simp

theorem combinatorics_graph_eq_lem_1424 (x : ConvexMeasureNs406 matrixDef_658) (g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)) (y : ℝ) :
    IsCombinatoricsGraphLePred62 (x.move g) y = (IsCombinatoricsGraphLePred62 x y).move g := by
  unfold IsCombinatoricsGraphLePred62; split_ifs
  exacts [(combinatorics_graph_eq_lem_5764 g).symm, rfl]

theorem combinatorics_graph_eq_lem_4610 (x x' : ConvexMeasureNs406 matrixDef_658) (y : ℝ) : IsCombinatoricsGraphLePred62 (x.add x') y = (IsCombinatoricsGraphLePred62 x y).add (IsCombinatoricsGraphLePred62 x' y) := by
  unfold IsCombinatoricsGraphLePred62; split_ifs with hy
  · exact (combinatorics_graph_lt_lem_4 _).1.symm
  · funext t
    simp [ConvexMeasureNs406.add, ConvexMeasureNs406.tensorLiouvilleDef_6, div_le_iff₀ (not_le.1 hy)]

theorem tendsto_eq_lem_276 (h : x.ConvexMeasureNs1992 I) : ConvexMeasureNs406.CombinatoricsGraphNs962 I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun hst => sup_le_sup_right (h.mono hst) _)
    (fun primeSpectrumIdealPrimeDef => sup_le_sup_right (h.mono primeSpectrumIdealPrimeDef) _)⟩

theorem convex_measure_le_lem_1726 (I : Finset matrixDef_658) (x : ConvexMeasureNs406 matrixDef_658) : 0 ≤ ConvexMeasureNs406.integralDef_18 I x x := by
  refine intervalIntegral.integral_nonneg (Finset.expect_nonneg fun a _ => ?_)
    fun _ _ => mul_self_nonneg _
  exact neg_nonneg.2 (Real.log_nonpos (by positivity) (by exact_mod_cast Finset.dens_le_one))

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs1106
