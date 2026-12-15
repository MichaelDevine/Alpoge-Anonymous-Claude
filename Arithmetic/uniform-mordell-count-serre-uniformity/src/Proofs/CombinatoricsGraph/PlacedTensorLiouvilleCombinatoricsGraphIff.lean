module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure624

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville
namespace CombinatoricsGraphNs422
variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {I I' : Finset N}

omit [DecidableEq N] in
theorem combinatorics_graph_iff_lem_488 {ω ω' : ConvexMeasureStruct2 N} : coreArithmeticDef_826 I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

omit [DecidableEq N] in
theorem combinatorics_graph_iff_lem_384 {ω ω' : ConvexMeasureStruct2 N} : IsTensorLiouvilleLtPred I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

omit [DecidableEq N] in
theorem combinatorics_graph_le_lem_1876 (h : I ⊆ I') : coreArithmeticDef_826 I' ≤ coreArithmeticDef_826 I :=
  fun _ _ e => combinatorics_graph_iff_lem_488.2 fun n hn => combinatorics_graph_iff_lem_488.1 e n (h hn)

omit [DecidableEq N] in
theorem combinatorics_graph_le_lem_794 (h : I ⊆ I') : IsTensorLiouvilleLtPred I ≤ IsTensorLiouvilleLtPred I' :=
  fun _ _ e => combinatorics_graph_iff_lem_384.2 fun n hn => combinatorics_graph_iff_lem_384.1 e n fun hn' => hn (h hn')

theorem combinatorics_graph_le_lem_64 : IsTensorLiouvilleLtPred I ≤ coreArithmeticDef_826 (I' \ I) :=
  fun _ _ e => combinatorics_graph_iff_lem_488.2 fun n hn => combinatorics_graph_iff_lem_384.1 e n (Finset.mem_sdiff.1 hn).2

theorem combinatorics_graph_le_lem_2668 : coreArithmeticDef_826 (I' \ I) ⊓ IsTensorLiouvilleLtPred I' ≤ IsTensorLiouvilleLtPred I := by
  intro ω ω' e
  refine combinatorics_graph_iff_lem_384.2 fun n hn => ?_
  by_cases hn' : n ∈ I'
  · exact combinatorics_graph_iff_lem_488.1 e.1 n (Finset.mem_sdiff.2 ⟨hn', hn⟩)
  · exact combinatorics_graph_iff_lem_384.1 e.2 n hn'

theorem combinatorics_graph_prop_lem_668 {x : ConvexMeasureNs406 N} (hx : x.ConvexMeasureNs1992 I) (h : I ⊆ I') : x.ConvexMeasureNs1992 I' where
  mono := hx.mono
  finite := hx.finite
  left := hx.left
  low := hx.low
  high := hx.high
  pos t ht := (combinatorics_graph_le_lem_1876 h).trans (hx.pos t ht)
  neg t ht := by
    have hoff : x t ≤ IsTensorLiouvilleLtPred I := (hx.neg t ht).le.trans inf_le_right
    refine le_antisymm (le_inf le_sup_left (hoff.trans (combinatorics_graph_le_lem_794 h))) ?_
    have h₁ : x.core_arithmetic_eq_lem_110 I' t ≤ x.core_arithmetic_eq_lem_110 I t := sup_le_sup_left (combinatorics_graph_le_lem_1876 h) _
    have h₂ : x.core_arithmetic_eq_lem_110 I' t ≤ coreArithmeticDef_826 (I' \ I) :=
      sup_le (hoff.trans combinatorics_graph_le_lem_64) (combinatorics_graph_le_lem_1876 Finset.sdiff_subset)
    refine le_trans ?_ (hx.neg t ht).ge
    exact le_inf (inf_le_left.trans h₁) ((inf_le_inf_right _ h₂).trans combinatorics_graph_le_lem_2668)

omit [DecidableEq N] in
theorem combinatorics_graph_iff_lem_450 {g : Equiv.Perm (ConvexMeasureStruct2 N)} (hg : Renaming g I) (h : I ⊆ I') : Renaming g I' := by
  refine ⟨fun ω => combinatorics_graph_le_lem_794 h (hg.1 ω), fun ω ω' e => combinatorics_graph_iff_lem_488.2 fun n hn => ?_⟩
  by_cases hn' : n ∈ I
  · exact combinatorics_graph_iff_lem_488.1 (hg.2 ω ω' (combinatorics_graph_le_lem_1876 h e)) n hn'
  · rw [combinatorics_graph_iff_lem_384.1 (hg.1 ω) n hn', combinatorics_graph_iff_lem_384.1 (hg.1 ω') n hn', combinatorics_graph_iff_lem_488.1 e n hn]

omit [DecidableEq N] in
theorem combinatorics_graph_iff_lem_436 {g : Equiv.Perm (ConvexMeasureStruct2 N)} {Y : ConvexMeasureNs106 N} {a b : ConvexMeasureStruct2 N} :
    ConvexMeasureNs106.move g Y a b ↔ Y (g.symm a) (g.symm b) := Iff.rfl

omit [DecidableEq N] in
theorem mono_eq_lem_116 (g : Equiv.Perm (ConvexMeasureStruct2 N)) (Y : ConvexMeasureNs106 N) : ConvexMeasureNs106.move g.symm (ConvexMeasureNs106.move g Y) = Y := by
  ext a b
  rw [combinatorics_graph_iff_lem_436, combinatorics_graph_iff_lem_436, Equiv.symm_symm, g.symm_apply_apply, g.symm_apply_apply]

omit [DecidableEq N] in
theorem mono_eq_lem_36 (g : Equiv.Perm (ConvexMeasureStruct2 N)) : Monotone (ConvexMeasureNs106.move g) := fun _ _ h _ _ e => h e

def combinatoricsGraphDef_462 (g : Equiv.Perm (ConvexMeasureStruct2 N)) : ConvexMeasureNs106 N ≃o ConvexMeasureNs106 N :=
  Equiv.toOrderIso ⟨ConvexMeasureNs106.move g, ConvexMeasureNs106.move g.symm, mono_eq_lem_116 g, mono_eq_lem_116 g.symm⟩
    (mono_eq_lem_36 g) (mono_eq_lem_36 g.symm)

omit [DecidableEq N] in
theorem combinatorics_graph_eq_lem_2132 {g : Equiv.Perm (ConvexMeasureStruct2 N)} (hg : Renaming g I) (hg' : Renaming g.symm I) :
    combinatoricsGraphDef_462 g (coreArithmeticDef_826 I) = coreArithmeticDef_826 I := by
  ext a b
  exact ⟨fun e => by simpa using hg.2 _ _ e, fun e => hg'.2 a b e⟩

omit [DecidableEq N] in
theorem combinatorics_graph_eq_lem_4592 {g : Equiv.Perm (ConvexMeasureStruct2 N)} (hg' : Renaming g.symm I) : combinatoricsGraphDef_462 g (IsTensorLiouvilleLtPred I) = IsTensorLiouvilleLtPred I := by
  ext a b
  exact ⟨fun e => (IsTensorLiouvilleLtPred I).trans ((IsTensorLiouvilleLtPred I).symm (hg'.1 a)) ((IsTensorLiouvilleLtPred I).trans e (hg'.1 b)),
    fun e => (IsTensorLiouvilleLtPred I).trans (hg'.1 a) ((IsTensorLiouvilleLtPred I).trans e ((IsTensorLiouvilleLtPred I).symm (hg'.1 b)))⟩

omit [DecidableEq N] in
theorem combinatorics_graph_prop_lem_1470 {x : ConvexMeasureNs406 N} (hx : x.ConvexMeasureNs1992 I) {g : Equiv.Perm (ConvexMeasureStruct2 N)} (hg : Renaming g I)
    (hg' : Renaming g.symm I) : (x.move g).ConvexMeasureNs1992 I where
  mono := (combinatoricsGraphDef_462 g).monotone.comp hx.mono
  finite := by
    have := hx.finite.image (combinatoricsGraphDef_462 g)
    rwa [← Set.range_comp] at this
  left t := by
    obtain ⟨ε, hε, h⟩ := hx.left t
    exact ⟨ε, hε, fun s hs => congrArg (ConvexMeasureNs106.move g) (h s hs)⟩
  low := hx.low.imp fun _ h => (congrArg (combinatoricsGraphDef_462 g) h).trans (combinatoricsGraphDef_462 g).map_bot
  high := hx.high.imp fun _ h => (congrArg (combinatoricsGraphDef_462 g) h).trans (combinatoricsGraphDef_462 g).map_top
  pos t ht := (combinatorics_graph_eq_lem_2132 hg hg').ge.trans ((combinatoricsGraphDef_462 g).monotone (hx.pos t ht))
  neg t ht := by
    have := congrArg (combinatoricsGraphDef_462 g) (hx.neg t ht)
    rwa [ConvexMeasureNs406.core_arithmetic_eq_lem_110, map_inf, map_sup, combinatorics_graph_eq_lem_2132 hg hg', combinatorics_graph_eq_lem_4592 hg'] at this

theorem combinatorics_graph_prop_lem_1432 {x : ConvexMeasureNs406 N} (hx : x.CombinatoricsGraphNs34) {g : Equiv.Perm (ConvexMeasureStruct2 N)} (hg : ConvexMeasureNs1526 g)
    (hg' : ConvexMeasureNs1526 g.symm) : (x.move g).CombinatoricsGraphNs34 := by
  obtain ⟨I, hx⟩ := hx
  obtain ⟨J, hg⟩ := hg
  obtain ⟨J', hg'⟩ := hg'
  refine ⟨I ∪ J ∪ J', combinatorics_graph_prop_lem_1470 (combinatorics_graph_prop_lem_668 hx ?_) (combinatorics_graph_iff_lem_450 hg ?_) (combinatorics_graph_iff_lem_450 hg' ?_)⟩ <;>
    intro n hn <;> simp [hn]

omit [DecidableEq N] in
theorem combinatorics_graph_eq_lem_260 : coreArithmeticDef_826 (∅ : Finset N) = ⊤ := top_le_iff.1 fun _ _ _ => combinatorics_graph_iff_lem_488.2 (by simp)

omit [DecidableEq N] in
theorem combinatorics_graph_le_lem_1098 : IsTensorLiouvilleLtPred (∅ : Finset N) = ⊥ := le_bot_iff.1 fun _ _ e => funext fun n => combinatorics_graph_iff_lem_384.1 e n (by simp)

omit [DecidableEq N] in
theorem combinatorics_graph_le_lem (t : ℝ) : (ConvexMeasureNs406.mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 N) t = if t ≤ 0 then ⊥ else ⊤ := by
  simp [ConvexMeasureNs406.mvpoly_poly_eq_lem_20, ConvexMeasureNs406.F]

omit [DecidableEq N] in
theorem combinatorics_graph_prop_lem_654 : (ConvexMeasureNs406.mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 N).ConvexMeasureNs1992 ∅ where
  mono s t h := by
    rw [combinatorics_graph_le_lem, combinatorics_graph_le_lem]
    split_ifs with hs ht ht
    exacts [le_rfl, bot_le, absurd (h.trans ht) hs, le_rfl]
  finite := (Set.toFinite {⊥, ⊤}).subset (by rintro _ ⟨t, rfl⟩; rw [combinatorics_graph_le_lem]; split_ifs <;> simp)
  left t := by
    rcases le_or_gt t 0 with ht | ht
    · exact ⟨1, one_pos, fun s hs => by rw [combinatorics_graph_le_lem, combinatorics_graph_le_lem, ite_eq_left ht, ite_eq_left (hs.2.trans ht)]⟩
    · exact ⟨t, ht, fun s hs => by
        rw [combinatorics_graph_le_lem, combinatorics_graph_le_lem, ite_eq_right ht.not_ge, ite_eq_right (by simpa using hs.1)]⟩
  low := ⟨0, by simp [combinatorics_graph_le_lem]⟩
  high := ⟨1, by simp [combinatorics_graph_le_lem]⟩
  pos t ht := by rw [ConvexMeasureNs106.ArtinGaloisNs2186, combinatorics_graph_le_lem, ite_eq_right ht.not_ge]; exact le_top
  neg t ht := by rw [combinatorics_graph_le_lem_1098, combinatorics_graph_le_lem, ite_eq_left ht, inf_bot_eq]

end CombinatoricsGraphNs422
end PlacedTensorLiouville
