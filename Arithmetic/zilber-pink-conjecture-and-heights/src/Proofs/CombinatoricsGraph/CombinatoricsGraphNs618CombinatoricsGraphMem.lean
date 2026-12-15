module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticEqPart2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618SumLeLog
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
public import Proofs.CoreArithmetic.AnalyticZeroFreeDisjointExists36

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370

theorem combinatorics_graph_mem_lem_324 {X σ : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {K : Set X} (hK : ConvexMeasureConeNs22 K) (u : σ → X)
    (l : List σ) (hu : ∀ j ∈ l, u j ∈ K) : (l.map u).foldr (· ⊞₂ ·) 0 ∈ K := by
  induction l with
  | nil => exact hK.zero
  | cons j l ih => exact hK.box _ (hu j (by simp)) _ (ih fun k hk => hu k (by simp [hk]))

theorem disjoint_eq_lem_30 {A : MatrixLinearNs110} {σ : Type} [DecidableEq σ] (L : σ → Finset CombinatoricsGraphNs16) (y b : σ → A.M.F)
    (hy : ∀ k, ConvexMeasureConeNs26 (L k) (y k)) (hb : ∀ k, ConvexMeasureConeNs26 (L k) (b k)) (hy0 : ∀ k, (y k).integrable_integral_eq_of_tendsto_lem = 0)
    (polynomial_rings_eq_lem_496 : ∀ k, (b k).integrable_integral_eq_of_tendsto_lem = 0) :
    ∀ l : List σ, l.Pairwise (fun a c => Disjoint (L a) (L c)) →
      dist ((l.map y).foldr (· ⊞₂ ·) 0) ((l.map b).foldr (· ⊞₂ ·) 0) ^ 2 =
        (l.map fun k => dist (y k) (b k) ^ 2).sum := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons j l ih =>
    intro hp
    rw [List.pairwise_cons] at hp
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    have hjl : Disjoint (L j) (l.toFinset.biUnion L) :=
      (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk => hp.1 k (List.mem_toFinset.mp hk)
    have hon : ∀ u : σ → A.M.F, (∀ k, ConvexMeasureConeNs26 (L k) (u k)) →
        (WittSubspaceNs122.core_arithmetic_le_lem_6 (L j)).MatrixLinearNs2764 A.toConvexMeasureNs210 ((l.map u).foldr (· ⊞₂ ·) 0) := fun u hu => by
      show ConvexMeasureNs352 _ (L j) ((1 : convexMeasureDef_312)⁻¹ • (l.map u).foldr (· ⊞₂ ·) 0)
      rw [inv_one, one_smul]
      exact ConvexMeasureConeNs26.IsTensorLiouvilleLtPred (combinatorics_graph_mem_lem_324 (closed_disjoint_abs_exists_lem _).1 u l fun k hk =>
        (hu k).mono (Finset.subset_biUnion_of_mem L (List.mem_toFinset.mpr hk))) hjl
    have hK : ConvexMeasureConeNs22 {x : A.M.F | ConvexMeasureConeNs26 (L j) x ∧ x.integrable_integral_eq_of_tendsto_lem = 0} :=
      ⟨⟨(closed_disjoint_abs_exists_lem _).1.zero, FilteredRingGrading.convex_measure_eq_zero_lem_854⟩, fun c u hu => ⟨(closed_disjoint_abs_exists_lem _).1.smul c u hu.1, by
        rw [FilteredRingGrading.integral_le_lem_12, hu.2, mul_zero]⟩, fun u hu v core_arithmetic_eq_lem_15176 => ⟨(closed_disjoint_abs_exists_lem _).1.box u hu.1 v core_arithmetic_eq_lem_15176.1, by
        rw [FilteredRingGrading.convex_measure_eq_lem_1062, hu.2, core_arithmetic_eq_lem_15176.2, add_zero]⟩⟩
    have h := (convex_measure_eq_lem_2246 (B := WittSubspaceNs122.core_arithmetic_le_lem_6 (L j)) hK (fun x hx => ⟨convex_measure_eq_lem_3976 hx.2, ConvexMeasureNs878.convex_measure_iff_lem_40.mpr hx.1⟩)
      (x := y j) (x' := b j) ⟨hy j, hy0 j⟩ ⟨hb j, polynomial_rings_eq_lem_496 j⟩ (hon y hy) (hon b hb)).1
    rw [h, ih hp.2]

variable (w : CombinatoricsGraphNs232)

theorem combinatorics_graph_prop_lem_966 {Γ h_step_hyp_2262 : Type} [Fintype Γ] [Fintype h_step_hyp_2262] (IsAbelianHeightsLtPred32 : (towerBound → Γ) → w.A.M.F) (h_coeff_hyp_82 : Eqv IsAbelianHeightsLtPred32)
    (h_ne_zero_hyp_1232 : ∀ X, MatrixLinearNs1134 X → (IsAbelianHeightsLtPred32 X).integrable_integral_eq_of_tendsto_lem = 0) {R D ε' : ℝ}
    (hy₀ : ∀ X, MatrixLinearNs1134 X → ∃ y₀, IsRat w.d y₀ R D ∧ dist y₀ (IsAbelianHeightsLtPred32 X) ≤ ε')
    {N : ℕ} (hN : 1 ≤ N) (CombinatoricsGraphNs270 : Fin N → towerBound → Γ) (h_step_hyp_18274 : Fin N → towerBound → h_step_hyp_2262)
    (hU : MatrixLinearNs1134 fun ω i => (CombinatoricsGraphNs270 i ω, h_step_hyp_18274 i ω))
    (I : Fin N → Finset CombinatoricsGraphNs16) (hIn : ∀ i, DependsOn (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i)) (I i : Set CombinatoricsGraphNs16))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) :
    ∃ y : Fin N → w.A.M.F, (∀ i, IsRat w.d (y i) R D) ∧ (∀ i, dist (y i) (IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) ≤ ε') ∧
      dist (core_arithmetic_prop_lem_1546 Finset.univ y) (core_arithmetic_prop_lem_1546 Finset.univ fun i => IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) ≤ √N * ε' ∧
      ∀ i j, i ≠ j → ∀ u : w.A.M.F, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 j) (h_step_hyp_18274 j)) u → tensorLiouvilleDef_126 (y i) u = 0 := by
  classical
  obtain ⟨h_step_hyp_61630, -⟩ := (convex_measure_iff_lem_316 (E := fun i => mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i))).mp hU
  have h_det_hyp_82 : ∀ i, MatrixLinearNs1134 (CombinatoricsGraphNs270 i) := fun i => (convex_measure_iff_lem_102.mp (h_step_hyp_61630 i)).1
  have h_mem_hyp_2866 : ∀ i, DependsOn (CombinatoricsGraphNs270 i) (I i : Set CombinatoricsGraphNs16) := fun i ω ω' h => congrArg Prod.fst (hIn i h)
  choose sumDef_200 h_step_hyp_13632 h_step_hyp_40924 using fun i => hy₀ (CombinatoricsGraphNs270 i) (h_det_hyp_82 i)
  choose K hK using fun i => convex_measure_exists_lem_76 (h_step_hyp_13632 i).fin
  obtain ⟨g, J, h_step_hyp_36114, h_le_hyp_4674⟩ := disjoint_exists_lem_36 Finset.univ (fun i => K i \ I i) (Finset.univ.biUnion I)
  have h_step_hyp_18658 : ∀ i, I i ⊆ Finset.univ.biUnion I := fun i => Finset.subset_biUnion_of_mem I (Finset.mem_univ i)
  have hJI : ∀ i j, Disjoint (J i) (I j) := fun i j =>
    ((Finset.disjoint_union_right.mp (h_step_hyp_36114 i (Finset.mem_univ i)).2).2).mono_right (h_step_hyp_18658 j)
  have h_le_hyp_12090 : ∀ i, Disjoint (K i \ I i ∪ J i) (I i) := fun i =>
    Finset.disjoint_union_left.mpr ⟨Finset.sdiff_disjoint, hJI i i⟩
  have h_eq_hyp_9790 : ∀ i, Renaming (g i).1 (K i \ I i ∪ J i) := fun i => (h_step_hyp_36114 i (Finset.mem_univ i)).1.renaming.1
  have h_step_hyp_54224 : ∀ i, convex_measure_eq_lem_1760 (g i) (CombinatoricsGraphNs270 i) = CombinatoricsGraphNs270 i := fun i => Renaming.combinatorics_graph_eq_of_disjoint_lem_20 (h_eq_hyp_9790 i) (h_le_hyp_12090 i) (h_mem_hyp_2866 i)
  have hBg : ∀ i, g i • IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i) = IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i) := fun i => by rw [h_coeff_hyp_82 (g i) (CombinatoricsGraphNs270 i) (h_det_hyp_82 i), h_step_hyp_54224 i]
  have hyL : ∀ i, ConvexMeasureConeNs26 (I i ∪ J i) (g i • sumDef_200 i) := fun i =>
    ConvexMeasureConeNs26.convex_measure_eq_lem_6174 ((hK i).mono (by rw [Finset.union_sdiff_self_eq_union]; exact Finset.subset_union_right))
      (h_step_hyp_36114 i (Finset.mem_univ i)).1 (h_le_hyp_12090 i).symm
  have h_step_hyp_30772 : ∀ i, ConvexMeasureConeNs26 (I i ∪ J i) (IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) := fun i =>
    (h_coeff_hyp_82.polynomial_rings_exists_lem (h_det_hyp_82 i)).convex_measure_prop_lem_1182 ((h_mem_hyp_2866 i).mono (by exact_mod_cast Finset.subset_union_left))
  have h_finrank_le_hyp_46 : Pairwise fun i j => Disjoint (I i ∪ J i) (I j ∪ J j) := fun i j hij =>
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hId hij, (hJI j i).symm⟩,
      Finset.disjoint_union_right.mpr ⟨hJI i j, h_le_hyp_4674 i (Finset.mem_univ i) j (Finset.mem_univ j) hij⟩⟩
  have h_step_hyp_37684 : ∀ i, dist (g i • sumDef_200 i) (IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) ≤ ε' := fun i => by
    rw [← hBg i, _root_.dist_smul]; exact h_step_hyp_40924 i
  refine ⟨fun i => g i • sumDef_200 i, fun i => IsRat.g w.witt_subspace_eq_of_mvpoly_poly_lem_350 (h_step_hyp_13632 i) (g i), h_step_hyp_37684, ?_, ?_⟩
  · have hsq := disjoint_eq_lem_30 (fun i => I i ∪ J i) (fun i => g i • sumDef_200 i) (fun i => IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) hyL h_step_hyp_30772
      (fun i => (IsRat.g w.witt_subspace_eq_of_mvpoly_poly_lem_350 (h_step_hyp_13632 i) (g i)).mean) (fun i => h_ne_zero_hyp_1232 _ (h_det_hyp_82 i)) Finset.univ.toList
      ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ c _ hac => h_finrank_le_hyp_46 hac)
    have hs : (Finset.univ.toList.map fun k => dist (g k • sumDef_200 k) (IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 k)) ^ 2).sum ≤ N * ε' ^ 2 := by
      rw [Finset.sum_map_toList (s := Finset.univ) (f := fun k => dist (g k • sumDef_200 k) (IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 k)) ^ 2)]
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ =>
        pow_le_pow_left₀ dist_nonneg (h_step_hyp_37684 i) 2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have hε : 0 ≤ ε' := le_trans dist_nonneg (h_step_hyp_37684 ⟨0, hN⟩)
    have h2 : dist (core_arithmetic_prop_lem_1546 Finset.univ fun i => g i • sumDef_200 i) (core_arithmetic_prop_lem_1546 Finset.univ fun i => IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) ^ 2 ≤
        (√N * ε') ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      exact (show dist (core_arithmetic_prop_lem_1546 Finset.univ fun i => g i • sumDef_200 i) (core_arithmetic_prop_lem_1546 Finset.univ fun i => IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) ^ 2 = _
        from hsq) ▸ hs
    exact abs_le_of_sq_le_sq' h2 (by positivity) |>.2
  · intro i j hij u hu
    exact convex_measure_eq_zero_of_disjoint_lem_2 ((h_finrank_le_hyp_46 hij).mono_right Finset.subset_union_left) (convex_measure_eq_lem_3976 (IsRat.g w.witt_subspace_eq_of_mvpoly_poly_lem_350 (h_step_hyp_13632 i) (g i)).mean)
      (hyL i) (hu.convex_measure_prop_lem_1182 (hIn j))

end AnalyticZeroFree
