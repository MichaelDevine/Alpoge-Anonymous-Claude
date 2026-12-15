module

public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphStruct42
public import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIff

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction

theorem combinatorics_graph_prop_lem_1578 {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {g : Equiv.Perm (ConvexMeasureStruct2 N)} {I : Finset N}
    (hg : Renaming g I) : Renaming g.symm I := by
  have h1 : ∀ ω, IsTensorLiouvilleLtPred I (g.symm ω) ω := fun ω => (IsTensorLiouvilleLtPred I).symm (by simpa using hg.1 (g.symm ω))
  refine ⟨h1, fun ω ω' e => ?_⟩
  let η : ConvexMeasureStruct2 N := fun n => if n ∈ I then g.symm ω' n else g.symm ω n
  have hη : coreArithmeticDef_826 I η (g.symm ω') := CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.2 fun n hn => ite_eq_left hn
  have hg' : g η = ω := funext fun n => by
    by_cases hn : n ∈ I
    · have := CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.1 (hg.2 _ _ hη) n hn
      rw [this, g.apply_symm_apply]
      exact (CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.1 e n hn).symm
    · rw [CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.1 (hg.1 η) n hn, ← CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.1 (h1 ω) n hn]
      exact ite_eq_right hn
  rwa [← hg', g.symm_apply_apply]

variable {I : Finset matrixDef_658} {E : Finset ℝ}

theorem combinatorics_graph_prop_lem_734 {x : ConvexMeasureNs406 matrixDef_658} (hx : Local2 I E x) {g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)} (hg : Renaming g I) :
    Local2 I E (x.move g) := by
  have h := CombinatoricsGraphNs422.combinatorics_graph_prop_lem_1470 hx.2.1 hg (combinatorics_graph_prop_lem_1578 hg)
  refine ⟨⟨⟨I, h⟩, fun t ht => ?_⟩, h, hx.2.2.1, fun s t hs hst he => ?_⟩
  · rw [ConvexMeasureNs406.move, hx.1.2 t ht]
    exact (CombinatoricsGraphNs422.combinatoricsGraphDef_462 g).map_bot
  · rw [ConvexMeasureNs406.move, ConvexMeasureNs406.move, hx.2.2.2 s t hs hst he]

theorem combinatorics_graph_le_lem_1734 {x x' : ConvexMeasureNs406 matrixDef_658} (hx : Local2 I E x) (hx' : Local2 I E x') : Local2 I E (x.add x') := by
  have neg : ∀ t ≤ 0, x.add x' t = ⊥ := fun t ht => by simp [ConvexMeasureNs406.add, ht, hx.1.2 t ht, hx'.1.2 t ht]
  have pos : ∀ t, 0 < t → x.add x' t = x t ⊓ x' t := fun t ht => ite_eq_right ht.not_ge
  have h : (x.add x').ConvexMeasureNs1992 I :=
    { mono := fun s t hst => by
        rcases le_or_gt s 0 with hs | hs
        · rw [neg s hs]; exact bot_le
        · rw [pos s hs, pos t (hs.trans_le hst)]
          exact inf_le_inf (hx.2.1.mono hst) (hx'.2.1.mono hst)
      finite := ((hx.2.1.finite.image2 (· ⊓ ·) hx'.2.1.finite).insert ⊥).subset (by
        rintro _ ⟨t, rfl⟩
        rcases le_or_gt t 0 with ht | ht
        · exact Or.inl (neg t ht)
        · exact Or.inr ⟨_, ⟨t, rfl⟩, _, ⟨t, rfl⟩, (pos t ht).symm⟩)
      left := fun t => by
        rcases le_or_gt t 0 with ht | ht
        · exact ⟨1, one_pos, fun s hs => by rw [neg s (hs.2.trans ht), neg t ht]⟩
        obtain ⟨a, ha, h⟩ := hx.2.1.left t
        obtain ⟨b, hb, h'⟩ := hx'.2.1.left t
        refine ⟨min t (min a b), by positivity, fun s hs => ?_⟩
        have m1 := min_le_left t (min a b)
        have log_sum_prod_exists_lem := (min_le_right t (min a b)).trans (min_le_left a b)
        have abelian_heights_eq_lem_2914 := (min_le_right t (min a b)).trans (min_le_right a b)
        rw [pos s (by linarith [hs.1]), pos t ht, h s ⟨by linarith [hs.1], hs.2⟩, h' s ⟨by linarith [hs.1], hs.2⟩]
      low := ⟨0, neg 0 le_rfl⟩
      high := by
        obtain ⟨a, ha⟩ := hx.2.1.high
        obtain ⟨b, hb⟩ := hx'.2.1.high
        refine ⟨max 1 (max a b), ?_⟩
        rw [pos _ (one_pos.trans_le (le_max_left ..)), inf_eq_top_iff]
        exact ⟨top_le_iff.1 (ha ▸ hx.2.1.mono ((le_max_left a b).trans (le_max_right ..))),
          top_le_iff.1 (hb ▸ hx'.2.1.mono ((le_max_right a b).trans (le_max_right ..)))⟩
      pos := fun t ht => by
        rw [pos t ht]
        exact le_inf (hx.2.1.pos t ht) (hx'.2.1.pos t ht)
      neg := fun t ht => by
        have := hx.2.1.neg t ht
        rw [ConvexMeasureNs406.core_arithmetic_eq_lem_110, hx.1.2 t ht] at this
        rwa [ConvexMeasureNs406.core_arithmetic_eq_lem_110, neg t ht] }
  refine ⟨⟨⟨I, h⟩, neg⟩, h, hx.2.2.1, fun s t hs hst he => ?_⟩
  rw [pos s hs, pos t (hs.trans_le hst), hx.2.2.2 s t hs hst he, hx'.2.2.2 s t hs hst he]

end PlacedTensorLiouville.LiouvilleMeasureExtraction
