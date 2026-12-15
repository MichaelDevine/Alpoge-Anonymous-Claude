module

public import Proofs.ArtinGalois.QuantitativeMatrixLinearEqPart2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ArtinDedekindLSeries.CoreArithmeticNs202.CoreArithmeticNs3972
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

theorem artin_galois_prop_lem_1080 {β : Type} [Fintype β] [DecidableEq β] {Γ : β → Type} [∀ b, Fintype (Γ b)]
    (IsAbelianHeightsLtPred32 : ∀ b, (towerBound → Γ b) → w.W.M.F) (h_coeff_hyp_82 : ∀ b, Eqv (IsAbelianHeightsLtPred32 b)) (h_ne_zero_hyp_1232 : ∀ b X, MatrixLinearNs1134 X → ConvexMeasureConeNs14 (IsAbelianHeightsLtPred32 b X))
    {R δ : ℝ} (D e : β → ℝ) (CombinatoricsGraphNs270 : ∀ b, towerBound → Γ b) (h_det_hyp_82 : ∀ b, MatrixLinearNs1134 (CombinatoricsGraphNs270 b))
    (hy₀ : ∀ b, ∃ y₀, w.IsRat y₀ R (D b) ∧ dist y₀ (IsAbelianHeightsLtPred32 b (CombinatoricsGraphNs270 b)) ≤ e b ∧ norm_integral_eq_of_measurable_lem (absDef_564 y₀) ≤ δ)
    (I : β → Finset CombinatoricsGraphNs16) (h_mem_hyp_2866 : ∀ b, DependsOn (CombinatoricsGraphNs270 b) (I b : Set CombinatoricsGraphNs16))
    (hId : Pairwise fun a c => Disjoint (I a) (I c)) :
    ∃ y : β → w.W.M.F, (∀ b, w.IsRat (y b) R (D b)) ∧
      dist (core_arithmetic_prop_lem_1546 Finset.univ y) (core_arithmetic_prop_lem_1546 Finset.univ fun b => IsAbelianHeightsLtPred32 b (CombinatoricsGraphNs270 b)) ≤
        √(∑ b, e b ^ 2) + Fintype.card β * δ := by
  classical
  choose sumDef_200 h_step_hyp_13632 h_step_hyp_40924 h_step_hyp_62894 using hy₀
  choose K hK using fun b => ArtinGaloisNs2038.convex_measure_exists_lem_76 w.toExt (h_step_hyp_13632 b).fin
  obtain ⟨g, J, h_step_hyp_36114, h_le_hyp_4674⟩ := disjoint_exists_lem_36 Finset.univ (fun b => K b \ I b) (Finset.univ.biUnion I)
  have h_step_hyp_18658 : ∀ b, I b ⊆ Finset.univ.biUnion I := fun b =>
    Finset.subset_biUnion_of_mem I (Finset.mem_univ b)
  have hJI : ∀ a c, Disjoint (J a) (I c) := fun a c =>
    ((Finset.disjoint_union_right.mp (h_step_hyp_36114 a (Finset.mem_univ a)).2).2).mono_right (h_step_hyp_18658 c)
  have h_le_hyp_12090 : ∀ b, Disjoint (K b \ I b ∪ J b) (I b) := fun b =>
    Finset.disjoint_union_left.mpr ⟨Finset.sdiff_disjoint, hJI b b⟩
  have h_eq_hyp_9790 : ∀ b, Renaming (g b).1 (K b \ I b ∪ J b) := fun b =>
    (h_step_hyp_36114 b (Finset.mem_univ b)).1.renaming.1
  have h_step_hyp_54224 : ∀ b, convex_measure_eq_lem_1760 (g b) (CombinatoricsGraphNs270 b) = CombinatoricsGraphNs270 b := fun b => Renaming.combinatorics_graph_eq_of_disjoint_lem_20 (h_eq_hyp_9790 b) (h_le_hyp_12090 b) (h_mem_hyp_2866 b)
  have hBg : ∀ b, g b • IsAbelianHeightsLtPred32 b (CombinatoricsGraphNs270 b) = IsAbelianHeightsLtPred32 b (CombinatoricsGraphNs270 b) := fun b => by
    rw [h_coeff_hyp_82 b (g b) (CombinatoricsGraphNs270 b) (h_det_hyp_82 b), h_step_hyp_54224 b]
  have hyL : ∀ b, ConvexMeasureConeNs26 (I b ∪ J b) (g b • sumDef_200 b) := fun b =>
    ConvexMeasureConeNs26.convex_measure_eq_lem_6174 ((hK b).mono (by rw [Finset.union_sdiff_self_eq_union]; exact Finset.subset_union_right))
      (h_step_hyp_36114 b (Finset.mem_univ b)).1 (h_le_hyp_12090 b).symm
  have h_step_hyp_30772 : ∀ b, ConvexMeasureConeNs26 (I b ∪ J b) (IsAbelianHeightsLtPred32 b (CombinatoricsGraphNs270 b)) := fun b =>
    ((h_coeff_hyp_82 b).polynomial_rings_exists_lem (h_det_hyp_82 b)).convex_measure_prop_lem_1182 ((h_mem_hyp_2866 b).mono (by exact_mod_cast Finset.subset_union_left))
  have h_finrank_le_hyp_46 : Pairwise fun a c => Disjoint (I a ∪ J a) (I c ∪ J c) := fun a c hac =>
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hId hac, (hJI c a).symm⟩,
      Finset.disjoint_union_right.mpr ⟨hJI a c, h_le_hyp_4674 a (Finset.mem_univ a) c (Finset.mem_univ c) hac⟩⟩
  have h_step_hyp_37684 : ∀ b, dist (g b • sumDef_200 b) (IsAbelianHeightsLtPred32 b (CombinatoricsGraphNs270 b)) ≤ e b := fun b => by
    rw [← hBg b, _root_.dist_smul]; exact h_step_hyp_40924 b
  have hyp : ∀ b, absDef_564 (g b • sumDef_200 b) = absDef_564 (sumDef_200 b) := fun b => (convex_measure_eq_lem_3160 (g b) (sumDef_200 b)).1
  have hB0 : ∀ b, ConvexMeasureConeNs14 (IsAbelianHeightsLtPred32 b (CombinatoricsGraphNs270 b)) := fun b => h_ne_zero_hyp_1232 b _ (h_det_hyp_82 b)
  have h_eq_hyp_1612 : ∀ f : β → ℝ, ((Finset.univ.toList).map f).sum = ∑ b, f b := fun f =>
    Finset.sum_map_toList _ _
  refine ⟨fun b => g b • sumDef_200 b, fun b => CombinatoricsGraphNs232.IsRat.g w (h_step_hyp_13632 b) (g b), ?_⟩
  have h1 : dist (core_arithmetic_prop_lem_1546 Finset.univ fun b => g b • sumDef_200 b) (core_arithmetic_prop_lem_1546 Finset.univ fun b => w.matrixMatrixDef_14 (g b • sumDef_200 b)) ≤
      Fintype.card β * δ := by
    refine (ArtinGaloisNs2038.artin_galois_le_lem_704 _ _ _).trans ?_
    rw [h_eq_hyp_1612]
    have : ∀ b, dist (g b • sumDef_200 b) (w.matrixMatrixDef_14 (g b • sumDef_200 b)) ≤ δ := fun b => by
      rw [dist_comm, (w.artin_galois_eq_lem_2322 (g b • sumDef_200 b)).2.2, hyp b]; exact h_step_hyp_62894 b
    calc ∑ b, dist (g b • sumDef_200 b) (w.matrixMatrixDef_14 (g b • sumDef_200 b)) ≤ ∑ _b : β, δ := Finset.sum_le_sum fun b _ => this b
      _ = Fintype.card β * δ := by simp
  have hsq := disjoint_eq_lem_30 (h := w.toConvexMeasureReductionNs) (fun b => I b ∪ J b) (fun b => w.matrixMatrixDef_14 (g b • sumDef_200 b))
    (fun b => IsAbelianHeightsLtPred32 b (CombinatoricsGraphNs270 b)) (fun b => (w.artin_galois_prop_lem_206 (g b • sumDef_200 b) (I b ∪ J b) (CombinatoricsGraphNs270 b)).1 (hyL b)) h_step_hyp_30772
    (fun b => (w.artin_galois_eq_lem_2322 (g b • sumDef_200 b)).1) hB0 Finset.univ.toList
    ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ c _ hac => h_finrank_le_hyp_46 hac)
  have hrd : ∀ b, dist (w.matrixMatrixDef_14 (g b • sumDef_200 b)) (IsAbelianHeightsLtPred32 b (CombinatoricsGraphNs270 b)) ≤ e b := fun b => by
    calc dist (w.matrixMatrixDef_14 (g b • sumDef_200 b)) (IsAbelianHeightsLtPred32 b (CombinatoricsGraphNs270 b)) = dist (w.matrixMatrixDef_14 (g b • sumDef_200 b)) (w.matrixMatrixDef_14 (IsAbelianHeightsLtPred32 b (CombinatoricsGraphNs270 b))) := by
          rw [w.artin_galois_eq_zero_lem_592 _ (hB0 b)]
      _ ≤ dist (g b • sumDef_200 b) (IsAbelianHeightsLtPred32 b (CombinatoricsGraphNs270 b)) := w.artin_galois_le_lem_2952 _ _
      _ ≤ e b := h_step_hyp_37684 b
  have hs : ∑ b, dist (w.matrixMatrixDef_14 (g b • sumDef_200 b)) (IsAbelianHeightsLtPred32 b (CombinatoricsGraphNs270 b)) ^ 2 ≤ ∑ b, e b ^ 2 :=
    Finset.sum_le_sum fun b _ => pow_le_pow_left₀ dist_nonneg (hrd b) 2
  have h_step_hyp_59064 : dist (core_arithmetic_prop_lem_1546 Finset.univ fun b => w.matrixMatrixDef_14 (g b • sumDef_200 b)) (core_arithmetic_prop_lem_1546 Finset.univ fun b => IsAbelianHeightsLtPred32 b (CombinatoricsGraphNs270 b)) ^ 2 ≤
      ∑ b, e b ^ 2 := by
    have e1 : dist (core_arithmetic_prop_lem_1546 Finset.univ fun b => w.matrixMatrixDef_14 (g b • sumDef_200 b)) (core_arithmetic_prop_lem_1546 Finset.univ fun b => IsAbelianHeightsLtPred32 b (CombinatoricsGraphNs270 b)) ^ 2 =
        ∑ b, dist (w.matrixMatrixDef_14 (g b • sumDef_200 b)) (IsAbelianHeightsLtPred32 b (CombinatoricsGraphNs270 b)) ^ 2 := by
      rw [← h_eq_hyp_1612]; exact hsq
    rw [e1]; exact hs
  have h2 : dist (core_arithmetic_prop_lem_1546 Finset.univ fun b => w.matrixMatrixDef_14 (g b • sumDef_200 b)) (core_arithmetic_prop_lem_1546 Finset.univ fun b => IsAbelianHeightsLtPred32 b (CombinatoricsGraphNs270 b)) ≤
      √(∑ b, e b ^ 2) := by
    rw [← Real.sqrt_sq dist_nonneg]
    exact Real.sqrt_le_sqrt h_step_hyp_59064
  linarith [dist_triangle (core_arithmetic_prop_lem_1546 Finset.univ fun b => g b • sumDef_200 b)
    (core_arithmetic_prop_lem_1546 Finset.univ fun b => w.matrixMatrixDef_14 (g b • sumDef_200 b)) (core_arithmetic_prop_lem_1546 Finset.univ fun b => IsAbelianHeightsLtPred32 b (CombinatoricsGraphNs270 b))]

end ArtinDedekindLSeries.CoreArithmeticNs202.CoreArithmeticNs3972
