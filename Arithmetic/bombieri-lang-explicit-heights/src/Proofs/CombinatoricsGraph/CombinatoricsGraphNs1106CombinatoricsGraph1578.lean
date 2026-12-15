module

public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphLe
public import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIff

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs1106
variable {I I' : Finset matrixDef_658} {x x' : ConvexMeasureNs406 matrixDef_658}

theorem combinatorics_graph_prop_lem_1578 {g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)} (hg : Renaming g I) : Renaming g.symm I := by
  have h1 : ∀ ω, IsTensorLiouvilleLtPred I (g.symm ω) ω := fun ω => (IsTensorLiouvilleLtPred I).symm (by simpa using hg.1 (g.symm ω))
  refine ⟨h1, fun ω ω' e => ?_⟩
  let η : ConvexMeasureStruct2 matrixDef_658 := fun n => if n ∈ I then g.symm ω' n else g.symm ω n
  have hη : coreArithmeticDef_826 I η (g.symm ω') := CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.2 fun n hn => ite_eq_left hn
  have hg' : g η = ω := funext fun n => by
    by_cases hn : n ∈ I
    · rw [CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.1 (hg.2 _ _ hη) n hn, g.apply_symm_apply]
      exact (CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.1 e n hn).symm
    · rw [CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.1 (hg.1 η) n hn, ← CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.1 (h1 ω) n hn]
      exact ite_eq_right hn
  rwa [← hg', g.symm_apply_apply]

theorem combinatorics_graph_le_lem_2908 (I : Finset matrixDef_658) : coreArithmeticDef_826 I ⊓ IsTensorLiouvilleLtPred I = ⊥ := by
  refine le_bot_iff.1 fun ω ω' e => funext fun n => ?_
  by_cases hn : n ∈ I
  exacts [CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.1 e.1 n hn, CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.1 e.2 n hn]

theorem combinatorics_graph_prop_of_mono_lem (mono : Monotone x) (finite : (Set.range x).Finite)
    (left : ∀ t, 0 < t → ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, x s = x t) (high : ∃ t, x t = ⊤)
    (pos : ∀ t, 0 < t → ConvexMeasureNs106.ArtinGaloisNs2186 (x t) I) (neg : ∀ t ≤ 0, x t = ⊥) : CombinatoricsGraphNs406 I x := by
  have on : x.ConvexMeasureNs1992 I :=
    { mono, finite, high, pos
      left := fun t => by
        rcases le_or_gt t 0 with ht | ht
        · exact ⟨1, one_pos, fun s hs => by rw [neg s (hs.2.trans ht), neg t ht]⟩
        · exact left t ht
      low := ⟨0, neg 0 le_rfl⟩
      neg := fun t ht => by rw [ConvexMeasureNs406.core_arithmetic_eq_lem_110, neg t ht, bot_sup_eq, combinatorics_graph_le_lem_2908] }
  exact ⟨⟨⟨I, on⟩, neg⟩, on⟩

theorem combinatorics_graph_eq_lem_1630 (h : CombinatoricsGraphNs406 I x) (hI : I ⊆ I') : CombinatoricsGraphNs406 I' x := ⟨h.1, CombinatoricsGraphNs422.combinatorics_graph_prop_lem_668 h.2 hI⟩

theorem combinatorics_graph_lt_lem_304 (I : Finset matrixDef_658) : CombinatoricsGraphNs406 I ConvexMeasureNs406.mvpoly_poly_eq_lem_20 :=
  combinatorics_graph_eq_lem_1630 ⟨⟨⟨∅, CombinatoricsGraphNs422.combinatorics_graph_prop_lem_654⟩, fun t ht => by rw [CombinatoricsGraphNs422.combinatorics_graph_le_lem, ite_eq_left ht]⟩, CombinatoricsGraphNs422.combinatorics_graph_prop_lem_654⟩
    (Finset.empty_subset I)

theorem combinatorics_graph_eq_lem_4150 (h : CombinatoricsGraphNs406 I x) {y : ℝ} (hy : 0 < y) : CombinatoricsGraphNs406 I (x.tensorLiouvilleDef_6 y) := by
  refine combinatorics_graph_prop_of_mono_lem (fun s t hst => h.2.mono (div_le_div_of_nonneg_right hst hy.le))
    (h.2.finite.subset (by rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩)) (fun t _ => ?_) ?_
    (fun t ht => h.2.pos _ (div_pos ht hy)) fun t ht => h.1.2 _ (div_nonpos_of_nonpos_of_nonneg ht hy.le)
  · obtain ⟨ε, hε, eq⟩ := h.2.left (t / y)
    refine ⟨ε * y, mul_pos hε hy, fun s hs => eq _ ⟨?_, div_le_div_of_nonneg_right hs.2 hy.le⟩⟩
    rw [lt_div_iff₀ hy, sub_mul, div_mul_cancel₀ t hy.ne']
    exact hs.1
  · obtain ⟨t, ht⟩ := h.2.high
    exact ⟨t * y, by rw [ConvexMeasureNs406.tensorLiouvilleDef_6, mul_div_cancel_right₀ t hy.ne', ht]⟩

theorem convex_measure_eq_lem_6984 (x : ConvexMeasureNs406 matrixDef_658) : IsCombinatoricsGraphLePred62 x 0 = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 := ite_eq_left le_rfl

theorem combinatorics_graph_eq_lem_598 (h : CombinatoricsGraphNs406 I x) (y : ℝ) : CombinatoricsGraphNs406 I (IsCombinatoricsGraphLePred62 x y) := by
  unfold IsCombinatoricsGraphLePred62
  split_ifs with hy
  exacts [combinatorics_graph_lt_lem_304 I, combinatorics_graph_eq_lem_4150 h (not_le.1 hy)]

theorem combinatorics_graph_eq_lem_568 (h : x.Chain2) (y : ℝ) : (IsCombinatoricsGraphLePred62 x y).Chain2 :=
  let ⟨_, on⟩ := h.1
  (combinatorics_graph_eq_lem_598 ⟨h, on⟩ y).1

private theorem combinatorics_graph_le_lem_2584 (h : CombinatoricsGraphNs406 I x) (h' : CombinatoricsGraphNs406 I x') : CombinatoricsGraphNs406 I (x.add x') := by
  have neg : ∀ t ≤ 0, x.add x' t = ⊥ := fun t ht => by simp [ConvexMeasureNs406.add, ht, h.1.2 t ht, h'.1.2 t ht]
  have pos : ∀ t, 0 < t → x.add x' t = x t ⊓ x' t := fun t ht => ite_eq_right ht.not_ge
  refine combinatorics_graph_prop_of_mono_lem (fun s t hst => ?_) (((h.2.finite.image2 (· ⊓ ·) h'.2.finite).insert ⊥).subset ?_) (fun t ht => ?_)
    ?_ (fun t ht => (le_inf (h.2.pos t ht) (h'.2.pos t ht)).trans (pos t ht).ge) neg
  · rcases le_or_gt s 0 with hs | hs
    · rw [neg s hs]
      exact bot_le
    · rw [pos s hs, pos t (hs.trans_le hst)]
      exact inf_le_inf (h.2.mono hst) (h'.2.mono hst)
  · rintro _ ⟨t, rfl⟩
    rcases le_or_gt t 0 with ht | ht
    · exact .inl (neg t ht)
    · exact .inr ⟨_, ⟨t, rfl⟩, _, ⟨t, rfl⟩, (pos t ht).symm⟩
  · obtain ⟨a, ha, eq⟩ := h.2.left t
    obtain ⟨b, hb, eq'⟩ := h'.2.left t
    refine ⟨min t (min a b), by positivity, fun s hs => ?_⟩
    have sum_ne_zero_of_abs_lem := hs.1
    simp only [sub_lt_comm, lt_min_iff] at sum_ne_zero_of_abs_lem
    rw [pos s (by linarith [sum_ne_zero_of_abs_lem.1]), pos t ht, eq s ⟨by linarith [sum_ne_zero_of_abs_lem.2.1], hs.2⟩,
      eq' s ⟨by linarith [sum_ne_zero_of_abs_lem.2.2], hs.2⟩]
  · obtain ⟨a, ha⟩ := h.2.high
    obtain ⟨b, hb⟩ := h'.2.high
    refine ⟨max 1 (max a b), ?_⟩
    rw [pos _ (one_pos.trans_le (le_max_left ..)), inf_eq_top_iff]
    exact ⟨top_le_iff.1 (ha ▸ h.2.mono ((le_max_left a b).trans (le_max_right ..))),
      top_le_iff.1 (hb ▸ h'.2.mono ((le_max_right a b).trans (le_max_right ..)))⟩

theorem combinatorics_graph_eq_lem_1902 (h : CombinatoricsGraphNs406 I x) (h' : CombinatoricsGraphNs406 I' x') : CombinatoricsGraphNs406 (I ∪ I') (x.add x') :=
  combinatorics_graph_le_lem_2584 (combinatorics_graph_eq_lem_1630 h Finset.subset_union_left) (combinatorics_graph_eq_lem_1630 h' Finset.subset_union_right)

theorem combinatorics_graph_eq_lem_642 (h : CombinatoricsGraphNs406 I x) {g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)} (hg : Renaming g I) : CombinatoricsGraphNs406 I (x.move g) := by
  have on := CombinatoricsGraphNs422.combinatorics_graph_prop_lem_1470 h.2 hg (combinatorics_graph_prop_lem_1578 hg)
  refine ⟨⟨⟨I, on⟩, fun t ht => ?_⟩, on⟩
  rw [ConvexMeasureNs406.move, h.1.2 t ht]
  exact (CombinatoricsGraphNs422.combinatoricsGraphDef_462 g).map_bot

theorem combinatorics_graph_lt_lem_4 (x : ConvexMeasureNs406 matrixDef_658) : x.add ConvexMeasureNs406.mvpoly_poly_eq_lem_20 = x ∧ ConvexMeasureNs406.mvpoly_poly_eq_lem_20.add x = x := by
  constructor <;> funext t <;> rw [ConvexMeasureNs406.add, CombinatoricsGraphNs422.combinatorics_graph_le_lem] <;> split_ifs <;> simp

theorem combinatorics_graph_eq_lem_5764 (g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)) : (ConvexMeasureNs406.mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 matrixDef_658).move g = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 := by
  funext t
  rw [ConvexMeasureNs406.move, CombinatoricsGraphNs422.combinatorics_graph_le_lem]
  split_ifs
  exacts [(CombinatoricsGraphNs422.combinatoricsGraphDef_462 g).map_bot, (CombinatoricsGraphNs422.combinatoricsGraphDef_462 g).map_top]

theorem combinatorics_graph_eq_lem_1424 (x : ConvexMeasureNs406 matrixDef_658) (g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)) (y : ℝ) : IsCombinatoricsGraphLePred62 (x.move g) y = (IsCombinatoricsGraphLePred62 x y).move g := by
  unfold IsCombinatoricsGraphLePred62
  split_ifs
  exacts [(combinatorics_graph_eq_lem_5764 g).symm, rfl]

theorem combinatorics_graph_eq_lem_4610 (x x' : ConvexMeasureNs406 matrixDef_658) (y : ℝ) : IsCombinatoricsGraphLePred62 (x.add x') y = (IsCombinatoricsGraphLePred62 x y).add (IsCombinatoricsGraphLePred62 x' y) := by
  unfold IsCombinatoricsGraphLePred62
  split_ifs with hy
  · exact (combinatorics_graph_lt_lem_4 _).1.symm
  · funext t
    simp only [ConvexMeasureNs406.add, ConvexMeasureNs406.tensorLiouvilleDef_6, div_le_iff₀ (not_le.1 hy), zero_mul]

theorem tendsto_eq_lem_276 (h : x.ConvexMeasureNs1992 I) : ConvexMeasureNs406.CombinatoricsGraphNs962 I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun l => sup_le_sup_right (h.mono l) _) fun l => sup_le_sup_right (h.mono l) _⟩

theorem log_le_lem_810 (I : Finset matrixDef_658) (Y : ConvexMeasureNs106 matrixDef_658) : 0 ≤ artinGaloisDef_934 I Y :=
  Finset.expect_nonneg fun _ _ => neg_nonneg.2 (Real.log_nonpos (by positivity) (mod_cast Finset.dens_le_one))

theorem convex_measure_le_lem_1726 (I : Finset matrixDef_658) (x : ConvexMeasureNs406 matrixDef_658) : 0 ≤ ConvexMeasureNs406.integralDef_18 I x x :=
  intervalIntegral.integral_nonneg (log_le_lem_810 I _) fun _ _ => mul_self_nonneg _

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs1106
