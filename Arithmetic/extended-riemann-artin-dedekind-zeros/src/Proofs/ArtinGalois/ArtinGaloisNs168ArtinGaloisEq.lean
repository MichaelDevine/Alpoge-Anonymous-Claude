module

public import Proofs.ArtinGalois.ConvexMeasureIncNsArtinGaloisEq

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs168
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {c : ArtinGaloisStruct10 h.toExt} {p : CoreArithmeticNs226 L}
  (S : ConvexMeasureIncNs h c p)

theorem artin_galois_eq_lem_9586 {u u' x t : h.W.M.F} (hu : Quantitative.CoreArithmeticNs3832 h u) (hu' : Quantitative.CoreArithmeticNs3832 h u') (h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs u u')
    (hx : FilteredRingGrading.WittSubspacePointsNs4 u u' x) (ht : FilteredRingGrading.WittSubspacePointsNs4 u u' t) (e : tensorLiouvilleDef_126 (S.zmodZmodDef x) (S.zmodZmodDef t) = tensorLiouvilleDef_126 x t) :
    tensorLiouvilleDef_126 (S.zmodZmodDef x) (S.zmodZmodDef (t ⊞₂ u)) = tensorLiouvilleDef_126 x (t ⊞₂ u) := by
  obtain ⟨kt, -, IsMvpolyPolyCoeffNeZeroPred⟩ := artin_galois_eq_lem_10246 S hu hu' h_eq_hyp_3362 ht
  obtain ⟨card_le_lem_444, primeDef_258, -⟩ := artin_galois_eq_lem_10246 S hu hu' h_eq_hyp_3362 hx
  rw [IsMvpolyPolyCoeffNeZeroPred, (artin_galois_prop_lem_1314 S hu hu' h_eq_hyp_3362).convex_measure_le_lem_3684 kt card_le_lem_444, h_eq_hyp_3362.convex_measure_le_lem_3684 ht hx, e, primeDef_258]

theorem artin_galois_ne_of_abs_lem {n n' : h.W.M.F} (h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs n n') {σ : Type} (u : σ → h.W.M.F) :
    ∀ l : List σ, (∀ i ∈ l, FilteredRingGrading.WittSubspacePointsNs4 n n' (u i)) → FilteredRingGrading.WittSubspacePointsNs4 n n' ((l.map u).foldr (· ⊞₂ ·) 0)
  | [], _ => h_eq_hyp_3362.convex_measure_eq_lem_7012 0
  | a :: l, hl => h_eq_hyp_3362.convex_measure_eq_lem_6714 (hl a List.mem_cons_self)
      (artin_galois_ne_of_abs_lem h_eq_hyp_3362 u l fun i hi => hl i (List.mem_cons_of_mem _ hi))

theorem abs_ne_lem_22 {σ : Type} (u u' : σ → h.W.M.F) (x : h.W.M.F) :
    ∀ l : List σ, l ≠ [] → (∀ i ∈ l, Quantitative.CoreArithmeticNs3832 h (u i) ∧ Quantitative.CoreArithmeticNs3832 h (u' i) ∧ FilteredRingGrading.ConvexMeasureShiftNs (u i) (u' i) ∧
      FilteredRingGrading.WittSubspacePointsNs4 (u i) (u' i) x ∧ ∀ j ∈ l, FilteredRingGrading.WittSubspacePointsNs4 (u i) (u' i) (u j)) →
    tensorLiouvilleDef_126 (S.zmodZmodDef x) (S.zmodZmodDef ((l.map u).foldr (· ⊞₂ ·) 0)) = tensorLiouvilleDef_126 x ((l.map u).foldr (· ⊞₂ ·) 0)
  | [], h0, _ => absurd rfl h0
  | [a], _, hl => by
      obtain ⟨hu, hu', h_eq_hyp_3362, hx, -⟩ := hl a List.mem_cons_self
      simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, convex_measure_eq_lem_2852]
      exact (artin_galois_eq_lem_10246 S hu hu' h_eq_hyp_3362 hx).2.1
  | a :: b :: l, _, hl => by
      obtain ⟨hu, hu', h_eq_hyp_3362, hx, hj⟩ := hl a List.mem_cons_self
      have ht : FilteredRingGrading.WittSubspacePointsNs4 (u a) (u' a) (((b :: l).map u).foldr (· ⊞₂ ·) 0) :=
        artin_galois_ne_of_abs_lem h_eq_hyp_3362 u (b :: l) fun j hj' => hj j (List.mem_cons_of_mem _ hj')
      have ih := abs_ne_lem_22 u u' x (b :: l) (List.cons_ne_nil _ _) fun i hi => by
        obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736⟩ := hl i (List.mem_cons_of_mem _ hi)
        exact ⟨p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, fun j hj' => core_arithmetic_iff_lem_736 j (List.mem_cons_of_mem _ hj')⟩
      rw [List.map_cons, List.foldr_cons, convex_measure_eq_lem_5090 (u a)]
      exact artin_galois_eq_lem_9586 S hu hu' h_eq_hyp_3362 hx ht ih

theorem artin_galois_eq_lem_5986 {σ : Type} (s : Finset σ) (u u' : σ → h.W.M.F) (x : h.W.M.F) (hs : s.Nonempty)
    (hg : ∀ i ∈ s, Quantitative.CoreArithmeticNs3832 h (u i) ∧ Quantitative.CoreArithmeticNs3832 h (u' i) ∧ FilteredRingGrading.ConvexMeasureShiftNs (u i) (u' i) ∧ FilteredRingGrading.WittSubspacePointsNs4 (u i) (u' i) x ∧
      ∀ j ∈ s, FilteredRingGrading.WittSubspacePointsNs4 (u i) (u' i) (u j)) :
    tensorLiouvilleDef_126 (S.zmodZmodDef x) (S.zmodZmodDef (core_arithmetic_prop_lem_1546 s u)) = tensorLiouvilleDef_126 x (core_arithmetic_prop_lem_1546 s u) := by
  unfold core_arithmetic_prop_lem_1546
  refine abs_ne_lem_22 S u u' x s.toList (fun h0 => hs.ne_empty (Finset.toList_eq_nil.1 h0)) fun i hi => ?_
  obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736⟩ := hg i (Finset.mem_toList.1 hi)
  exact ⟨p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, fun j hj => core_arithmetic_iff_lem_736 j (Finset.mem_toList.1 hj)⟩

end ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs168

end
