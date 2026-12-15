module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure624

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville
namespace CombinatoricsGraphNs422
variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {I I' : Finset N}

omit [DecidableEq N] in
theorem combinatorics_graph_iff_lem_488 {ω ω' : ConvexMeasureStruct2 N} : coreArithmeticDef_826 I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

omit [DecidableEq N] in
theorem combinatorics_graph_iff_lem_384 {ω ω' : ConvexMeasureStruct2 N} : IsTensorLiouvilleLtPred I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

omit [DecidableEq N] in
theorem combinatorics_graph_le_lem_1876 (h : I ⊆ I') : coreArithmeticDef_826 I' ≤ coreArithmeticDef_826 I :=
  fun _ _ hw => combinatorics_graph_iff_lem_488.2 fun n hn => combinatorics_graph_iff_lem_488.1 hw n (h hn)

omit [DecidableEq N] in
theorem combinatorics_graph_le_lem_794 (h : I ⊆ I') : IsTensorLiouvilleLtPred I ≤ IsTensorLiouvilleLtPred I' :=
  fun _ _ hw => combinatorics_graph_iff_lem_384.2 fun n hn => combinatorics_graph_iff_lem_384.1 hw n fun hI => hn (h hI)

theorem combinatorics_graph_le_lem_64 : IsTensorLiouvilleLtPred I ≤ coreArithmeticDef_826 (I' \ I) :=
  fun _ _ hw => combinatorics_graph_iff_lem_488.2 fun n hn => combinatorics_graph_iff_lem_384.1 hw n (Finset.mem_sdiff.1 hn).2

theorem combinatorics_graph_le_lem_2668 : coreArithmeticDef_826 (I' \ I) ⊓ IsTensorLiouvilleLtPred I' ≤ IsTensorLiouvilleLtPred I := fun _ _ hw =>
  combinatorics_graph_iff_lem_384.2 fun n hn => if hn' : n ∈ I' then combinatorics_graph_iff_lem_488.1 hw.1 n (Finset.mem_sdiff.2 ⟨hn', hn⟩)
    else combinatorics_graph_iff_lem_384.1 hw.2 n hn'

theorem combinatorics_graph_prop_lem_668 {x : ConvexMeasureNs406 N} (hx : x.ConvexMeasureNs1992 I) (h : I ⊆ I') : x.ConvexMeasureNs1992 I' :=
  { hx with
    pos t ht := (combinatorics_graph_le_lem_1876 h).trans (hx.pos t ht)
    neg t ht := by
      have e := hx.neg t ht
      have hoff : x t ≤ IsTensorLiouvilleLtPred I := e.trans_le inf_le_right
      refine le_antisymm (le_inf le_sup_left (hoff.trans (combinatorics_graph_le_lem_794 h)))
        ((le_inf ?_ ?_).trans_eq e.symm)
      · exact inf_le_left.trans (sup_le_sup_left (combinatorics_graph_le_lem_1876 h) _)
      · exact (inf_le_inf_right _ (sup_le (hoff.trans combinatorics_graph_le_lem_64)
          (combinatorics_graph_le_lem_1876 Finset.sdiff_subset))).trans combinatorics_graph_le_lem_2668 }

omit [DecidableEq N] in
theorem combinatorics_graph_iff_lem_450 {g : Equiv.Perm (ConvexMeasureStruct2 N)} (hg : Renaming g I) (h : I ⊆ I') :
    Renaming g I' :=
  ⟨fun ω => combinatorics_graph_le_lem_794 h (hg.1 ω), fun ω ω' hw => combinatorics_graph_iff_lem_488.2 fun n hn =>
    (em (n ∈ I)).elim (fun hI => combinatorics_graph_iff_lem_488.1 (hg.2 ω ω' (combinatorics_graph_le_lem_1876 h hw)) n hI) fun hI =>
    (combinatorics_graph_iff_lem_384.1 (hg.1 ω) n hI).trans ((combinatorics_graph_iff_lem_488.1 hw n hn).trans (combinatorics_graph_iff_lem_384.1 (hg.1 ω') n hI).symm)⟩

omit [DecidableEq N] in
theorem combinatorics_graph_iff_lem_436 {g : Equiv.Perm (ConvexMeasureStruct2 N)} {Y : ConvexMeasureNs106 N} {a b : ConvexMeasureStruct2 N} :
    ConvexMeasureNs106.move g Y a b ↔ Y (g.symm a) (g.symm b) := Iff.rfl

omit [DecidableEq N] in
theorem mono_eq_lem_116 (g : Equiv.Perm (ConvexMeasureStruct2 N)) (Y : ConvexMeasureNs106 N) :
    ConvexMeasureNs106.move g.symm (ConvexMeasureNs106.move g Y) = Y :=
  Setoid.ext fun _ _ => by simp [combinatorics_graph_iff_lem_436]

omit [DecidableEq N] in
theorem mono_eq_lem_36 (g : Equiv.Perm (ConvexMeasureStruct2 N)) : Monotone (ConvexMeasureNs106.move g) :=
  fun _ _ h _ _ hab => h hab

def combinatoricsGraphDef_462 (g : Equiv.Perm (ConvexMeasureStruct2 N)) : ConvexMeasureNs106 N ≃o ConvexMeasureNs106 N :=
  Equiv.toOrderIso ⟨ConvexMeasureNs106.move g, ConvexMeasureNs106.move g.symm, mono_eq_lem_116 g, mono_eq_lem_116 g.symm⟩
    (mono_eq_lem_36 g) (mono_eq_lem_36 g.symm)

omit [DecidableEq N] in
theorem combinatorics_graph_eq_lem_2132 {g : Equiv.Perm (ConvexMeasureStruct2 N)} (hg : Renaming g I) (hg' : Renaming g.symm I) :
    combinatoricsGraphDef_462 g (coreArithmeticDef_826 I) = coreArithmeticDef_826 I :=
  Setoid.ext fun a b => ⟨fun h => by simpa using hg.2 (g.symm a) (g.symm b) h, hg'.2 a b⟩

omit [DecidableEq N] in
theorem combinatorics_graph_eq_lem_4592 {g : Equiv.Perm (ConvexMeasureStruct2 N)} (hg' : Renaming g.symm I) :
    combinatoricsGraphDef_462 g (IsTensorLiouvilleLtPred I) = IsTensorLiouvilleLtPred I :=
  Setoid.ext fun a b => ⟨fun h => Eq.trans (hg'.1 a).symm (Eq.trans h (hg'.1 b)),
    fun h => Eq.trans (hg'.1 a) (Eq.trans h (hg'.1 b).symm)⟩

omit [DecidableEq N] in
theorem combinatorics_graph_prop_lem_1470 {x : ConvexMeasureNs406 N} (hx : x.ConvexMeasureNs1992 I) {g : Equiv.Perm (ConvexMeasureStruct2 N)} (hg : Renaming g I)
    (hg' : Renaming g.symm I) : (x.move g).ConvexMeasureNs1992 I where
  mono := (mono_eq_lem_36 g).comp hx.mono
  finite := (hx.finite.image _).subset (Set.range_comp (ConvexMeasureNs106.move g) x).le
  left t := (hx.left t).imp fun _ ⟨hε, h⟩ => ⟨hε, fun s hs => congrArg (ConvexMeasureNs106.move g) (h s hs)⟩
  low := hx.low.imp fun _ ht => (congrArg (combinatoricsGraphDef_462 g) ht).trans (combinatoricsGraphDef_462 g).map_bot
  high := hx.high.imp fun _ ht => (congrArg (combinatoricsGraphDef_462 g) ht).trans (combinatoricsGraphDef_462 g).map_top
  pos t ht := (combinatorics_graph_eq_lem_2132 hg hg').symm.le.trans ((combinatoricsGraphDef_462 g).monotone (hx.pos t ht))
  neg t ht := by
    have e := congrArg (combinatoricsGraphDef_462 g) (hx.neg t ht)
    simp only [ConvexMeasureNs406.core_arithmetic_eq_lem_110, OrderIso.map_inf, OrderIso.map_sup, combinatorics_graph_eq_lem_2132 hg hg',
      combinatorics_graph_eq_lem_4592 hg'] at e
    exact e

theorem combinatorics_graph_prop_lem_1432 {x : ConvexMeasureNs406 N} (hx : x.CombinatoricsGraphNs34) {g : Equiv.Perm (ConvexMeasureStruct2 N)} (hg : ConvexMeasureNs1526 g)
    (hg' : ConvexMeasureNs1526 g.symm) : (x.move g).CombinatoricsGraphNs34 := by
  obtain ⟨I, hI⟩ := hx
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := hg
  obtain ⟨K, hK⟩ := hg'
  refine ⟨I ∪ J ∪ K, combinatorics_graph_prop_lem_1470 (combinatorics_graph_prop_lem_668 hI ?_) (combinatorics_graph_iff_lem_450 matrix_eq_zero_lem_168 ?_) (combinatorics_graph_iff_lem_450 hK ?_)⟩ <;>
    intro n hn <;> simp [hn]

omit [DecidableEq N] in
theorem combinatorics_graph_eq_lem_260 : coreArithmeticDef_826 (∅ : Finset N) = ⊤ :=
  eq_top_iff.2 fun _ _ _ => combinatorics_graph_iff_lem_488.2 fun n hn => by simp at hn

omit [DecidableEq N] in
theorem combinatorics_graph_le_lem_1098 : IsTensorLiouvilleLtPred (∅ : Finset N) = ⊥ :=
  eq_bot_iff.2 fun _ _ h => funext fun n => combinatorics_graph_iff_lem_384.1 h n (by simp)

omit [DecidableEq N] in
theorem combinatorics_graph_le_lem (t : ℝ) : (ConvexMeasureNs406.mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 N) t = if t ≤ 0 then ⊥ else ⊤ := by
  simp [ConvexMeasureNs406.mvpoly_poly_eq_lem_20, ConvexMeasureNs406.F]

omit [DecidableEq N] in
theorem combinatorics_graph_prop_lem_654 : (ConvexMeasureNs406.mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 N).ConvexMeasureNs1992 ∅ where
  mono s t hst := by
    rw [combinatorics_graph_le_lem, combinatorics_graph_le_lem]
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | (exfalso; linarith)
  finite := (Set.toFinite ({⊥, ⊤} : Set (ConvexMeasureNs106 N))).subset
    (Set.range_subset_iff.2 fun t => by rw [combinatorics_graph_le_lem]; split_ifs <;> simp)
  left t := by
    by_cases ht : t ≤ 0
    · exact ⟨1, one_pos, fun s hs => by simp [combinatorics_graph_le_lem, hs.2.trans ht, ht]⟩
    · exact ⟨t, not_le.1 ht, fun s hs => by simp [combinatorics_graph_le_lem, ht, show ¬s ≤ 0 by linarith [hs.1]]⟩
  low := ⟨0, by simp [combinatorics_graph_le_lem]⟩
  high := ⟨1, by simp [combinatorics_graph_le_lem]⟩
  pos t ht := by simp [ConvexMeasureNs106.ArtinGaloisNs2186, combinatorics_graph_le_lem, not_le.2 ht]
  neg t ht := by simp [ConvexMeasureNs406.core_arithmetic_eq_lem_110, combinatorics_graph_le_lem, ht, combinatorics_graph_le_lem_1098]

end CombinatoricsGraphNs422
end PlacedTensorLiouville
