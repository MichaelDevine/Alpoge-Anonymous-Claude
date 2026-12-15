module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCombinatoricsGraphEq
public import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIff

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs1990
open CombinatoricsGraphNs422 ConvexMeasureNs406
set_option linter.unusedSectionVars false
variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {I I' D : Finset N} {x x' : ConvexMeasureNs406 N} {Y Y' Z : ConvexMeasureNs106 N}

private def coreArithmeticDef_1216 (I : Finset N) (a b : ConvexMeasureStruct2 N) : ConvexMeasureStruct2 N := fun n => if n ∈ I then b n else a n

private theorem combinatorics_graph_eq_lem_3100 (a b : ConvexMeasureStruct2 N) : coreArithmeticDef_826 I (coreArithmeticDef_1216 I a b) b := combinatorics_graph_iff_lem_488.2 fun _ hn => ite_eq_left hn
private theorem combinatorics_graph_eq_lem_3902 (a b : ConvexMeasureStruct2 N) : IsTensorLiouvilleLtPred I a (coreArithmeticDef_1216 I a b) := combinatorics_graph_iff_lem_384.2 fun _ hn => (ite_eq_right hn).symm

theorem combinatorics_graph_le_of_disjoint_lem_6 (hd : Disjoint I D) : IsTensorLiouvilleLtPred I ≤ coreArithmeticDef_826 D :=
  fun _ _ e => combinatorics_graph_iff_lem_488.2 fun n hn => combinatorics_graph_iff_lem_384.1 e n (Finset.disjoint_right.1 hd hn)

theorem combinatorics_graph_le_lem_2908 : coreArithmeticDef_826 I ⊓ IsTensorLiouvilleLtPred I = ⊥ := by
  refine le_bot_iff.1 fun a b e => funext fun n => ?_
  by_cases hn : n ∈ I
  exacts [combinatorics_graph_iff_lem_488.1 e.1 n hn, combinatorics_graph_iff_lem_384.1 e.2 n hn]

theorem combinatorics_graph_eq_lem_2346 (h : Y.ArtinGaloisNs2186 I) : Y ⊓ IsTensorLiouvilleLtPred I ⊔ coreArithmeticDef_826 I = Y := by
  refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
  have h₁ : (Y ⊓ IsTensorLiouvilleLtPred I) a (coreArithmeticDef_1216 I a b) := ⟨Y.trans e (Y.symm (h (combinatorics_graph_eq_lem_3100 a b))), combinatorics_graph_eq_lem_3902 a b⟩
  exact (Y ⊓ IsTensorLiouvilleLtPred I ⊔ coreArithmeticDef_826 I).trans (le_sup_left (a := Y ⊓ IsTensorLiouvilleLtPred I) h₁) (le_sup_right (b := coreArithmeticDef_826 I) (combinatorics_graph_eq_lem_3100 a b))

theorem combinatorics_graph_le_of_disjoint_lem_4 (hY : Y.ArtinGaloisNs2186 I) (IsConvexMeasureExistsPred82 : Z.ArtinGaloisNs2186 I) (hd : Disjoint I D) (h : Y ⊓ coreArithmeticDef_826 D ≤ Z) : Y ≤ Z :=
  fun a b e => Z.trans (h ⟨Y.trans e (Y.symm (hY (combinatorics_graph_eq_lem_3100 a b))), combinatorics_graph_le_of_disjoint_lem_6 hd (combinatorics_graph_eq_lem_3902 a b)⟩) (IsConvexMeasureExistsPred82 (combinatorics_graph_eq_lem_3100 a b))

theorem combinatorics_graph_eq_lem_1532 (x : ConvexMeasureNs406 N) (I : Finset N) (t : ℝ) : (x.core_arithmetic_eq_lem_110 I t).ArtinGaloisNs2186 I := le_sup_right

theorem mono_lt_lem_2 (h : x.ConvexMeasureNs1992 I) : Monotone (x.core_arithmetic_eq_lem_110 I) := fun _ _ st => sup_le_sup_right (h.mono st) _

theorem combinatorics_graph_eq_lem_5412 (h : x.ConvexMeasureNs1992 I) {t : ℝ} (ht : 0 < t) : x.core_arithmetic_eq_lem_110 I t = x t := sup_eq_left.2 (h.pos t ht)

theorem combinatorics_graph_le_lem_1844 (ϱ t : ℝ) : (x.lift ϱ I).core_arithmetic_eq_lem_110 I t = x.core_arithmetic_eq_lem_110 I (t - ϱ) := by
  rw [ConvexMeasureNs406.core_arithmetic_eq_lem_110, ConvexMeasureNs406.lift]
  split_ifs
  exacts [combinatorics_graph_eq_lem_2346 (combinatorics_graph_eq_lem_1532 x I _), sup_eq_left.2 (combinatorics_graph_eq_lem_1532 x I _)]

theorem combinatorics_graph_le_lem_1252 (h : Y.ArtinGaloisNs2186 I) (t : ℝ) : (F Y).core_arithmetic_eq_lem_110 I t = if t ≤ 0 then coreArithmeticDef_826 I else if t ≤ 1 then Y else ⊤ := by
  rw [ConvexMeasureNs406.core_arithmetic_eq_lem_110, F]
  split_ifs
  exacts [bot_sup_eq _, sup_eq_left.2 h, top_sup_eq _]

theorem combinatorics_graph_le_lem_558 (t : ℝ) : (mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 N).core_arithmetic_eq_lem_110 I t = if t ≤ 0 then coreArithmeticDef_826 I else ⊤ := by
  rw [mvpoly_poly_eq_lem_20, combinatorics_graph_le_lem_1252 le_top, ite_self]

theorem combinatorics_graph_le_lem_2618 (t : ℝ) : (F (coreArithmeticDef_826 I)).core_arithmetic_eq_lem_110 I t = if t ≤ 1 then coreArithmeticDef_826 I else ⊤ := by
  rw [combinatorics_graph_le_lem_1252 le_rfl]
  split_ifs with h₀ h₁
  exacts [rfl, absurd (h₀.trans zero_le_one) h₁, rfl, rfl]

theorem combinatorics_graph_le_lem_58 (t : ℝ) : (ArtinGaloisNs2422 ⊤ I).core_arithmetic_eq_lem_110 I t = if t ≤ -1 then coreArithmeticDef_826 I else ⊤ := by
  rw [ConvexMeasureNs406.core_arithmetic_eq_lem_110, ArtinGaloisNs2422]
  split_ifs
  exacts [bot_sup_eq _, combinatorics_graph_eq_lem_2346 le_top, top_sup_eq _]

theorem combinatorics_graph_eq_lem_4178 {g : Equiv.Perm (ConvexMeasureStruct2 N)} (hg : Renaming g I) (t : ℝ) :
    (x.move g).core_arithmetic_eq_lem_110 I t = (x.core_arithmetic_eq_lem_110 I t).move g := by
  rw [ConvexMeasureNs406.core_arithmetic_eq_lem_110, ConvexMeasureNs406.core_arithmetic_eq_lem_110, ConvexMeasureNs106.convex_measure_iff_lem_254, hg.convex_measure_eq_lem_6970.1]
  rfl

theorem combinatorics_graph_eq_of_disjoint_lem_16 (h : x.ConvexMeasureNs1992 I) (h' : x'.ConvexMeasureNs1992 I') (hd : Disjoint I I') (t : ℝ) :
    (x.add x').core_arithmetic_eq_lem_110 (I ∪ I') t = x.core_arithmetic_eq_lem_110 I t ⊓ x'.core_arithmetic_eq_lem_110 I' t := by
  have le : coreArithmeticDef_826 (I ∪ I') ≤ x.core_arithmetic_eq_lem_110 I t ⊓ x'.core_arithmetic_eq_lem_110 I' t :=
    le_inf ((combinatorics_graph_le_lem_1876 Finset.subset_union_left).trans (combinatorics_graph_eq_lem_1532 x I t))
      ((combinatorics_graph_le_lem_1876 Finset.subset_union_right).trans (combinatorics_graph_eq_lem_1532 x' I' t))
  rw [ConvexMeasureNs406.core_arithmetic_eq_lem_110, ConvexMeasureNs406.add]
  split_ifs with ht
  · rw [h.neg t ht, h'.neg t ht]
    refine le_antisymm (sup_le (sup_le (le_inf inf_le_left ?_) (le_inf ?_ inf_le_left)) le) fun a b e => ?_
    · exact inf_le_right.trans ((combinatorics_graph_le_of_disjoint_lem_6 hd).trans (combinatorics_graph_eq_lem_1532 x' I' t))
    · exact inf_le_right.trans ((combinatorics_graph_le_of_disjoint_lem_6 hd.symm).trans (combinatorics_graph_eq_lem_1532 x I t))
    ·
      have h₁ : (x.core_arithmetic_eq_lem_110 I t ⊓ IsTensorLiouvilleLtPred I) a (coreArithmeticDef_1216 I a b) :=
        ⟨(x.core_arithmetic_eq_lem_110 I t).trans e.1 ((x.core_arithmetic_eq_lem_110 I t).symm (combinatorics_graph_eq_lem_1532 x I t (combinatorics_graph_eq_lem_3100 a b))), combinatorics_graph_eq_lem_3902 a b⟩
      have h₂ : (x'.core_arithmetic_eq_lem_110 I' t ⊓ IsTensorLiouvilleLtPred I') (coreArithmeticDef_1216 I a b) (coreArithmeticDef_1216 I' (coreArithmeticDef_1216 I a b) b) :=
        ⟨(x'.core_arithmetic_eq_lem_110 I' t).trans ((x'.core_arithmetic_eq_lem_110 I' t).symm (combinatorics_graph_eq_lem_1532 x' I' t (combinatorics_graph_le_of_disjoint_lem_6 hd (combinatorics_graph_eq_lem_3902 a b))))
          ((x'.core_arithmetic_eq_lem_110 I' t).trans e.2 ((x'.core_arithmetic_eq_lem_110 I' t).symm (combinatorics_graph_eq_lem_1532 x' I' t (combinatorics_graph_eq_lem_3100 _ b)))), combinatorics_graph_eq_lem_3902 _ b⟩
      have h₃ : coreArithmeticDef_826 (I ∪ I') (coreArithmeticDef_1216 I' (coreArithmeticDef_1216 I a b) b) b := combinatorics_graph_iff_lem_488.2 fun n hn => by
        rcases Finset.mem_union.1 hn with hn | hn <;> simp [coreArithmeticDef_1216, hn]
      exact Setoid.trans' _ (le_sup_left (b := coreArithmeticDef_826 (I ∪ I')) (Setoid.trans' _
        (le_sup_left (b := x'.core_arithmetic_eq_lem_110 I' t ⊓ IsTensorLiouvilleLtPred I') h₁) (le_sup_right (a := x.core_arithmetic_eq_lem_110 I t ⊓ IsTensorLiouvilleLtPred I) h₂)))
        (le_sup_right (b := coreArithmeticDef_826 (I ∪ I')) h₃)
  · rw [← combinatorics_graph_eq_lem_5412 h (not_le.1 ht), ← combinatorics_graph_eq_lem_5412 h' (not_le.1 ht), sup_eq_left.2 le]

theorem combinatorics_graph_eq_of_disjoint_lem_48 (h : x.ConvexMeasureNs1992 I) (hd : Disjoint I D) (t : ℝ) :
    x.core_arithmetic_eq_lem_110 (I ∪ D) t = x.core_arithmetic_eq_lem_110 I t ⊓ (mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 N).core_arithmetic_eq_lem_110 D t := by
  rw [← combinatorics_graph_eq_of_disjoint_lem_16 h ConvexMeasureNs406.combinatorics_graph_prop_lem_654 hd, convex_measure_eq_lem_310]

theorem combinatorics_graph_le_lem_1768 (hY : Y.ArtinGaloisNs2186 I) (p : Prop) [Decidable p] :
    Y ≤ (if p then coreArithmeticDef_826 I else ⊤) ∨ (if p then coreArithmeticDef_826 I else ⊤) ≤ Y := by
  split_ifs
  exacts [.inr hY, .inl le_top]

end PlacedTensorLiouville.ConvexMeasureNs1990
