module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCombinatoricsGraphEqPart2
public import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIffPart2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs1990
open CombinatoricsGraphNs422 ConvexMeasureNs406
variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {I I' D : Finset N} {x x' : ConvexMeasureNs406 N} {Y Y' Z : ConvexMeasureNs106 N}

private def coreArithmeticDef_1216 (I : Finset N) (a b : ConvexMeasureStruct2 N) : ConvexMeasureStruct2 N := fun n => if n ∈ I then b n else a n
private theorem combinatorics_graph_eq_lem_3100 (a b : ConvexMeasureStruct2 N) : coreArithmeticDef_826 I (coreArithmeticDef_1216 I a b) b := combinatorics_graph_iff_lem_488.2 fun n hn => by simp [coreArithmeticDef_1216, hn]
private theorem combinatorics_graph_eq_lem_3902 (a b : ConvexMeasureStruct2 N) : IsTensorLiouvilleLtPred I a (coreArithmeticDef_1216 I a b) := combinatorics_graph_iff_lem_384.2 fun n hn => by simp [coreArithmeticDef_1216, hn]
private theorem combinatorics_graph_eq_lem_3446 (h : Y.ArtinGaloisNs2186 I) {a b : ConvexMeasureStruct2 N} (e : coreArithmeticDef_826 I a b) : Y a b := h e
private theorem matrix_linear_eq_lem_4462 {r s : ConvexMeasureNs106 N} {a c b : ConvexMeasureStruct2 N} (h₁ : r a c) (h₂ : s c b) : (r ⊔ s) a b :=
  Setoid.trans' _ (le_sup_left (b := s) h₁) (le_sup_right (a := r) h₂)

theorem combinatorics_graph_le_of_disjoint_lem_6 (hd : Disjoint I D) : IsTensorLiouvilleLtPred I ≤ coreArithmeticDef_826 D :=
  fun _ _ e => combinatorics_graph_iff_lem_488.2 fun n hn => combinatorics_graph_iff_lem_384.1 e n (Finset.disjoint_right.1 hd hn)

theorem combinatorics_graph_le_lem_2908 : coreArithmeticDef_826 I ⊓ IsTensorLiouvilleLtPred I = ⊥ :=
  le_bot_iff.1 fun _ _ e => funext fun n => by
    by_cases hn : n ∈ I
    exacts [combinatorics_graph_iff_lem_488.1 e.1 n hn, combinatorics_graph_iff_lem_384.1 e.2 n hn]

theorem combinatorics_graph_eq_lem_2346 (h : Y.ArtinGaloisNs2186 I) : Y ⊓ IsTensorLiouvilleLtPred I ⊔ coreArithmeticDef_826 I = Y :=
  le_antisymm (sup_le inf_le_left h) fun a b e =>
    matrix_linear_eq_lem_4462 ⟨Setoid.trans' Y e (Setoid.symm' Y (combinatorics_graph_eq_lem_3446 h (combinatorics_graph_eq_lem_3100 a b))),
        combinatorics_graph_eq_lem_3902 a b⟩ (combinatorics_graph_eq_lem_3100 a b)

theorem combinatorics_graph_le_of_disjoint_lem_4 (hY : Y.ArtinGaloisNs2186 I) (IsConvexMeasureExistsPred82 : Z.ArtinGaloisNs2186 I) (hd : Disjoint I D) (h : Y ⊓ coreArithmeticDef_826 D ≤ Z) : Y ≤ Z := fun a b e => by
  have hc : (Y ⊓ coreArithmeticDef_826 D) a (coreArithmeticDef_1216 I a b) :=
    ⟨Setoid.trans' Y e (Setoid.symm' Y (combinatorics_graph_eq_lem_3446 hY (combinatorics_graph_eq_lem_3100 a b))), combinatorics_graph_le_of_disjoint_lem_6 hd (combinatorics_graph_eq_lem_3902 a b)⟩
  exact Setoid.trans' Z (h hc) (combinatorics_graph_eq_lem_3446 IsConvexMeasureExistsPred82 (combinatorics_graph_eq_lem_3100 a b))

theorem combinatorics_graph_eq_lem_1532 (x : ConvexMeasureNs406 N) (I : Finset N) (t : ℝ) : (x.core_arithmetic_eq_lem_110 I t).ArtinGaloisNs2186 I := le_sup_right

theorem mono_lt_lem_2 (h : x.ConvexMeasureNs1992 I) : Monotone (x.core_arithmetic_eq_lem_110 I) := fun _ _ hst => sup_le_sup_right (h.mono hst) _

theorem combinatorics_graph_eq_lem_5412 (h : x.ConvexMeasureNs1992 I) {t : ℝ} (ht : 0 < t) : x.core_arithmetic_eq_lem_110 I t = x t := sup_eq_left.2 (h.pos t ht)

theorem combinatorics_graph_le_lem_1844 (ϱ t : ℝ) : (x.lift ϱ I).core_arithmetic_eq_lem_110 I t = x.core_arithmetic_eq_lem_110 I (t - ϱ) := by
  simp only [ConvexMeasureNs406.core_arithmetic_eq_lem_110, ConvexMeasureNs406.lift]
  split_ifs
  · exact combinatorics_graph_eq_lem_2346 (combinatorics_graph_eq_lem_1532 x I _)
  · exact sup_eq_left.2 (combinatorics_graph_eq_lem_1532 x I _)

theorem combinatorics_graph_le_lem_1252 (h : Y.ArtinGaloisNs2186 I) (t : ℝ) : (F Y).core_arithmetic_eq_lem_110 I t = if t ≤ 0 then coreArithmeticDef_826 I else if t ≤ 1 then Y else ⊤ := by
  simp only [ConvexMeasureNs406.core_arithmetic_eq_lem_110, ConvexMeasureNs406.F]
  split_ifs
  · simp
  · exact sup_eq_left.2 h
  · simp

theorem combinatorics_graph_le_lem_558 (t : ℝ) : (mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 N).core_arithmetic_eq_lem_110 I t = if t ≤ 0 then coreArithmeticDef_826 I else ⊤ := by
  simp only [ConvexMeasureNs406.core_arithmetic_eq_lem_110, ConvexMeasureNs406.mvpoly_poly_eq_lem_20, ConvexMeasureNs406.F]
  split_ifs <;> first | linarith | simp

theorem combinatorics_graph_le_lem_2618 (t : ℝ) : (F (coreArithmeticDef_826 I)).core_arithmetic_eq_lem_110 I t = if t ≤ 1 then coreArithmeticDef_826 I else ⊤ := by
  simp only [ConvexMeasureNs406.core_arithmetic_eq_lem_110, ConvexMeasureNs406.F]
  split_ifs <;> first | linarith | simp

theorem combinatorics_graph_le_lem_58 (t : ℝ) : (ArtinGaloisNs2422 ⊤ I).core_arithmetic_eq_lem_110 I t = if t ≤ -1 then coreArithmeticDef_826 I else ⊤ := by
  simp only [ConvexMeasureNs406.core_arithmetic_eq_lem_110, ConvexMeasureNs406.ArtinGaloisNs2422]
  split_ifs
  · simp
  · exact combinatorics_graph_eq_lem_2346 le_top
  · simp

theorem combinatorics_graph_eq_lem_4178 {g : Equiv.Perm (ConvexMeasureStruct2 N)} (hg : Renaming g I) (t : ℝ) :
    (x.move g).core_arithmetic_eq_lem_110 I t = (x.core_arithmetic_eq_lem_110 I t).move g := by
  simp only [ConvexMeasureNs406.core_arithmetic_eq_lem_110, ConvexMeasureNs406.move]
  rw [ConvexMeasureNs106.convex_measure_iff_lem_254, hg.convex_measure_eq_lem_6970.1]

theorem combinatorics_graph_eq_of_disjoint_lem_16 (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I') (hd : Disjoint I I') (t : ℝ) :
    (x.add x').core_arithmetic_eq_lem_110 (I ∪ I') t = x.core_arithmetic_eq_lem_110 I t ⊓ x'.core_arithmetic_eq_lem_110 I' t := by
  simp only [ConvexMeasureNs406.core_arithmetic_eq_lem_110, ConvexMeasureNs406.add]
  split_ifs with ht
  · apply le_antisymm
    · have hx : x t ≤ IsTensorLiouvilleLtPred I := (h.neg t ht).le.trans inf_le_right
      have hx' : x' t ≤ IsTensorLiouvilleLtPred I' := (h'.neg t ht).le.trans inf_le_right
      refine sup_le (sup_le (le_inf le_sup_left ?_) (le_inf ?_ le_sup_left)) (le_inf ?_ ?_)
      · exact hx.trans ((combinatorics_graph_le_of_disjoint_lem_6 hd).trans le_sup_right)
      · exact hx'.trans ((combinatorics_graph_le_of_disjoint_lem_6 hd.symm).trans le_sup_right)
      · exact (combinatorics_graph_le_lem_1876 Finset.subset_union_left).trans le_sup_right
      · exact (combinatorics_graph_le_lem_1876 Finset.subset_union_right).trans le_sup_right
    · intro a b e
      have hac : x t a (coreArithmeticDef_1216 I a b) := by
        rw [h.neg t ht]
        exact ⟨Setoid.trans' _ e.1 (Setoid.symm' _ (combinatorics_graph_eq_lem_3446 (combinatorics_graph_eq_lem_1532 x I t) (combinatorics_graph_eq_lem_3100 a b))),
            combinatorics_graph_eq_lem_3902 a b⟩
      have hcd : x' t (coreArithmeticDef_1216 I a b) (coreArithmeticDef_1216 I' (coreArithmeticDef_1216 I a b) b) := by
        rw [h'.neg t ht]
        refine ⟨?_, combinatorics_graph_eq_lem_3902 _ b⟩
        have hca := Setoid.symm' _ (combinatorics_graph_eq_lem_3446 (combinatorics_graph_eq_lem_1532 x' I' t) (combinatorics_graph_le_of_disjoint_lem_6 hd (combinatorics_graph_eq_lem_3902 a b)))
        exact Setoid.trans' _ hca (Setoid.trans' _ e.2
          (Setoid.symm' _ (combinatorics_graph_eq_lem_3446 (combinatorics_graph_eq_lem_1532 x' I' t) (combinatorics_graph_eq_lem_3100 _ b))))
      refine matrix_linear_eq_lem_4462 (matrix_linear_eq_lem_4462 hac hcd) (combinatorics_graph_iff_lem_488.2 fun n hn => ?_)
      by_cases h1 : n ∈ I'
      · simp [coreArithmeticDef_1216, h1]
      · simp [coreArithmeticDef_1216, h1, (Finset.mem_union.1 hn).resolve_right h1]
  · have ht' : 0 < t := not_le.1 ht
    rw [sup_eq_left.2 (h.pos t ht'), sup_eq_left.2 (h'.pos t ht')]
    exact sup_eq_left.2 (le_inf ((combinatorics_graph_le_lem_1876 Finset.subset_union_left).trans (h.pos t ht'))
      ((combinatorics_graph_le_lem_1876 Finset.subset_union_right).trans (h'.pos t ht')))

theorem combinatorics_graph_eq_of_disjoint_lem_48 (h : x.ConvexMeasureNs1992 I) (hd : Disjoint I D) (t : ℝ) :
    x.core_arithmetic_eq_lem_110 (I ∪ D) t = x.core_arithmetic_eq_lem_110 I t ⊓ (mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 N).core_arithmetic_eq_lem_110 D t := by
  have := combinatorics_graph_eq_of_disjoint_lem_16 h (PlacedTensorLiouville.ConvexMeasureNs406.combinatorics_graph_prop_lem_654 (I := D)) hd t
  rwa [PlacedTensorLiouville.ConvexMeasureNs406.convex_measure_eq_lem_310] at this

theorem combinatorics_graph_le_lem_1768 (hY : Y.ArtinGaloisNs2186 I) (p : Prop) [Decidable p] :
    Y ≤ (if p then coreArithmeticDef_826 I else ⊤) ∨ (if p then coreArithmeticDef_826 I else ⊤) ≤ Y := by
  split_ifs
  exacts [Or.inr hY, Or.inl le_top]

end PlacedTensorLiouville.ConvexMeasureNs1990
