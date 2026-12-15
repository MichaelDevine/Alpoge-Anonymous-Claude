module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticEqPart3
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SumLeLog
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart26
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart82
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
public import Proofs.CoreArithmetic.AnalyticZeroFreeDisjointExists36
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphMem

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2038

theorem matrix_linear_eq_lem_4282 {R : Type} [CommRing R] {M : CoreArithmeticNs170 R} {𝒰 𝒱 : Set (M.Sub Unit)} (h𝒰 : 𝒰 ⊆ 𝒱) {ι : Type}
    [Fintype ι] {S : M.Sub ι} (hS : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι S) : CoreArithmeticNs170.ConvexMeasureNs104 𝒱 ι S := by
  induction hS with
  | gen hU => exact .gen (h𝒰 hU)
  | bot ι => exact .bot ι
  | inf _ _ ih1 ih2 => exact .inf ih1 ih2
  | sup _ _ ih1 ih2 => exact .sup ih1 ih2
  | map t _ ih => exact .map t ih
  | comap t _ ih => exact .comap t ih

theorem convex_measure_exists_lem_76 (h : Ext L) {y : h.W.M.F} (hy : h.ConvexMeasureReductionNs2 y) : ∃ I : Finset CombinatoricsGraphNs16, ConvexMeasureConeNs26 I y := by
  classical
  let f : h.W.M.Sub Unit → Finset CombinatoricsGraphNs16 := fun S =>
    if hS : h.W.ConvexMeasureNs104 S then (convex_measure_exists_lem_498 (W := h.W) hS).choose else ∅
  refine ⟨hy.1.toFinset.biUnion f, convex_measure_prop_lem_890 fun t => ConvexMeasureNs826.convex_measure_mem_lem_376 ?_⟩
  have hw : h.W.ConvexMeasureNs104 (y.step t) := hy.2 t
  have hf : CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 h.W.F (f (y.step t))) Unit (y.step t) := by
    simp only [f, dif_pos hw]; exact (convex_measure_exists_lem_498 (W := h.W) hw).choose_spec
  exact matrix_linear_eq_lem_4282 (disjoint_mem_lem_4 (W := h.W) (Finset.subset_biUnion_of_mem f
    (hy.1.mem_toFinset.mpr ⟨t, rfl⟩))) hf

theorem disjoint_eq_zero_lem (h : Ext L) {a : h.W.M.F} (ha : ConvexMeasureConeNs14 a) (c : h.W.M.F) : tensorLiouvilleDef_126 (absDef_564 a) (absDef_564 c) = 0 := by
  rw [← h.artin_galois_eq_lem_9522 a (absDef_564 c) (h.artin_galois_eq_lem_348 c c 0 1).1]
  exact (h.convex_measure_iff_lem_368 a).1 ha _ (h.artin_galois_eq_lem_348 c c 0 1).1

theorem norm_eq_zero_lem_44 (h : Ext L) {I J : Finset CombinatoricsGraphNs16} (hIJ : Disjoint I J) {x x' u u' : h.W.M.F} (hx : ConvexMeasureConeNs26 I x)
    (hx' : ConvexMeasureConeNs26 I x') (hu : ConvexMeasureConeNs26 J u) (hu' : ConvexMeasureConeNs26 J u') (hN : ConvexMeasureConeNs14 x) (hN' : ConvexMeasureConeNs14 x') :
    dist (x ⊞₂ u) (x' ⊞₂ u') ^ 2 = dist x x' ^ 2 + dist u u' ^ 2 := by
  have e1 := (h.artin_galois_prop_lem_18 I J hIJ x x u u hx hx hu hu).2.2
  have e2 := (h.artin_galois_prop_lem_18 I J hIJ x' x' u' u' hx' hx' hu' hu').2.2
  have matrix_linear_eq_lem_9940 := (h.artin_galois_prop_lem_18 I J hIJ x x' u u' hx hx' hu hu').2.2
  simp only [disjoint_eq_zero_lem h hN, disjoint_eq_zero_lem h hN', add_zero] at e1 e2 matrix_linear_eq_lem_9940
  rw [abs_le_lem_16 (x ⊞₂ u), abs_le_lem_16 x x', abs_le_lem_16 u u', ← convex_measure_eq_zero_lem_266 (x ⊞₂ u), ← convex_measure_eq_zero_lem_266 (x' ⊞₂ u'),
    ← convex_measure_eq_zero_lem_266 x, ← convex_measure_eq_zero_lem_266 x', ← convex_measure_eq_zero_lem_266 u, ← convex_measure_eq_zero_lem_266 u', e1, e2, matrix_linear_eq_lem_9940]
  ring

theorem artin_galois_le_lem_704 {X σ : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (u v : σ → X) (l : List σ) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ (l.map fun k => dist (u k) (v k)).sum := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add le_rfl ih)

end ArtinGaloisNs2038

theorem disjoint_eq_lem_30 {h : ConvexMeasureReductionNs L} {σ : Type} [DecidableEq σ] (CoreArithmeticNs1946 : σ → Finset CombinatoricsGraphNs16) (y b : σ → h.W.M.F)
    (hy : ∀ k, ConvexMeasureConeNs26 (CoreArithmeticNs1946 k) (y k)) (hb : ∀ k, ConvexMeasureConeNs26 (CoreArithmeticNs1946 k) (b k)) (hy0 : ∀ k, ConvexMeasureConeNs14 (y k))
    (polynomial_rings_eq_lem_496 : ∀ k, ConvexMeasureConeNs14 (b k)) :
    ∀ l : List σ, l.Pairwise (fun a c => Disjoint (CoreArithmeticNs1946 a) (CoreArithmeticNs1946 c)) →
      dist ((l.map y).foldr (· ⊞₂ ·) 0) ((l.map b).foldr (· ⊞₂ ·) 0) ^ 2 =
        (l.map fun k => dist (y k) (b k) ^ 2).sum := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons j l ih =>
    intro hp
    rw [List.pairwise_cons] at hp
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    have hjl : Disjoint (CoreArithmeticNs1946 j) (l.toFinset.biUnion CoreArithmeticNs1946) :=
      (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk => hp.1 k (List.mem_toFinset.mp hk)
    have hon : ∀ u : σ → h.W.M.F, (∀ k, ConvexMeasureConeNs26 (CoreArithmeticNs1946 k) (u k)) →
        ConvexMeasureConeNs26 (l.toFinset.biUnion CoreArithmeticNs1946) ((l.map u).foldr (· ⊞₂ ·) 0) := fun u hu =>
      AnalyticZeroFree.combinatorics_graph_mem_lem_324 (closed_disjoint_abs_exists_lem _).1 u l fun k hk =>
        (hu k).mono (Finset.subset_biUnion_of_mem CoreArithmeticNs1946 (List.mem_toFinset.mpr hk))
    rw [← ih hp.2]
    exact ArtinGaloisNs2038.norm_eq_zero_lem_44 h.toExt hjl (hy j) (hb j) (hon y hy) (hon b hb) (hy0 j) (polynomial_rings_eq_lem_496 j)

variable (w : CombinatoricsGraphNs232 L)

theorem combinatorics_graph_prop_lem_966 {Γ h_step_hyp_2262 : Type} [Fintype Γ] [Fintype h_step_hyp_2262] (IsAbelianHeightsLtPred32 : (towerBound → Γ) → w.W.M.F) (h_coeff_hyp_82 : Eqv IsAbelianHeightsLtPred32)
    (h_ne_zero_hyp_1232 : ∀ X, MatrixLinearNs1134 X → ConvexMeasureConeNs14 (IsAbelianHeightsLtPred32 X)) {R D ε' δ : ℝ}
    (hy₀ : ∀ X, MatrixLinearNs1134 X → ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ (IsAbelianHeightsLtPred32 X) ≤ ε' ∧ norm_integral_eq_of_measurable_lem (absDef_564 y₀) ≤ δ)
    {N : ℕ} (hN : 1 ≤ N) (CombinatoricsGraphNs270 : Fin N → towerBound → Γ) (h_step_hyp_18274 : Fin N → towerBound → h_step_hyp_2262)
    (hU : MatrixLinearNs1134 fun ω i => (CombinatoricsGraphNs270 i ω, h_step_hyp_18274 i ω))
    (I : Fin N → Finset CombinatoricsGraphNs16) (hIn : ∀ i, DependsOn (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i)) (I i : Set CombinatoricsGraphNs16))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) :
    ∃ y : Fin N → w.W.M.F, (∀ i, w.IsRat (y i) R D) ∧ (∀ i, dist (y i) (IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) ≤ ε') ∧
      (∀ i, norm_integral_eq_of_measurable_lem (absDef_564 (y i)) ≤ δ) ∧
      dist (core_arithmetic_prop_lem_1546 Finset.univ y) (core_arithmetic_prop_lem_1546 Finset.univ fun i => IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) ≤ √N * ε' + N * δ ∧
      ∀ i j, i ≠ j → ∀ u : w.W.M.F, ConvexMeasureConeNs14 u → ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 j) (h_step_hyp_18274 j)) u → tensorLiouvilleDef_126 (y i) u = 0 := by
  classical
  obtain ⟨h_step_hyp_61630, -⟩ := (convex_measure_iff_lem_316 (E := fun i => mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i))).mp hU
  have h_det_hyp_82 : ∀ i, MatrixLinearNs1134 (CombinatoricsGraphNs270 i) := fun i => (convex_measure_iff_lem_102.mp (h_step_hyp_61630 i)).1
  have h_mem_hyp_2866 : ∀ i, DependsOn (CombinatoricsGraphNs270 i) (I i : Set CombinatoricsGraphNs16) := fun i ω ω' h => congrArg Prod.fst (hIn i h)
  choose sumDef_200 h_step_hyp_13632 h_step_hyp_40924 h_step_hyp_62894 using fun i => hy₀ (CombinatoricsGraphNs270 i) (h_det_hyp_82 i)
  choose K hK using fun i => ArtinGaloisNs2038.convex_measure_exists_lem_76 w.toExt (h_step_hyp_13632 i).fin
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
  have hyp : ∀ i, absDef_564 (g i • sumDef_200 i) = absDef_564 (sumDef_200 i) := fun i => (convex_measure_eq_lem_3160 (g i) (sumDef_200 i)).1
  have hB0 : ∀ i, ConvexMeasureConeNs14 (IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) := fun i => h_ne_zero_hyp_1232 _ (h_det_hyp_82 i)
  have h_eq_hyp_1612 : ∀ f : Fin N → ℝ, ((Finset.univ.toList).map f).sum = ∑ i, f i := fun f => Finset.sum_map_toList _ _
  refine ⟨fun i => g i • sumDef_200 i, fun i => CombinatoricsGraphNs232.IsRat.g w (h_step_hyp_13632 i) (g i), h_step_hyp_37684, fun i => (hyp i) ▸ h_step_hyp_62894 i, ?_, ?_⟩
  · have h1 : dist (core_arithmetic_prop_lem_1546 Finset.univ fun i => g i • sumDef_200 i) (core_arithmetic_prop_lem_1546 Finset.univ fun i => w.matrixMatrixDef_14 (g i • sumDef_200 i)) ≤
        N * δ := by
      refine (ArtinGaloisNs2038.artin_galois_le_lem_704 _ _ _).trans ?_
      rw [h_eq_hyp_1612]
      have : ∀ i, dist (g i • sumDef_200 i) (w.matrixMatrixDef_14 (g i • sumDef_200 i)) ≤ δ := fun i => by
        rw [dist_comm, (w.artin_galois_eq_lem_2322 (g i • sumDef_200 i)).2.2, hyp i]; exact h_step_hyp_62894 i
      calc ∑ i, dist (g i • sumDef_200 i) (w.matrixMatrixDef_14 (g i • sumDef_200 i)) ≤ ∑ _i : Fin N, δ := Finset.sum_le_sum fun i _ => this i
        _ = N * δ := by simp
    have hsq := disjoint_eq_lem_30 (h := w.toConvexMeasureReductionNs) (fun i => I i ∪ J i) (fun i => w.matrixMatrixDef_14 (g i • sumDef_200 i))
      (fun i => IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) (fun i => (w.artin_galois_prop_lem_206 (g i • sumDef_200 i) (I i ∪ J i) (CombinatoricsGraphNs270 i)).1 (hyL i)) h_step_hyp_30772
      (fun i => (w.artin_galois_eq_lem_2322 (g i • sumDef_200 i)).1) hB0 Finset.univ.toList
      ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ c _ hac => h_finrank_le_hyp_46 hac)
    have hrd : ∀ i, dist (w.matrixMatrixDef_14 (g i • sumDef_200 i)) (IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) ≤ ε' := fun i => by
      calc dist (w.matrixMatrixDef_14 (g i • sumDef_200 i)) (IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) = dist (w.matrixMatrixDef_14 (g i • sumDef_200 i)) (w.matrixMatrixDef_14 (IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i))) := by
            rw [w.artin_galois_eq_zero_lem_592 _ (hB0 i)]
        _ ≤ dist (g i • sumDef_200 i) (IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) := w.artin_galois_le_lem_2952 _ _
        _ ≤ ε' := h_step_hyp_37684 i
    have hs : (Finset.univ.toList.map fun k => dist (w.matrixMatrixDef_14 (g k • sumDef_200 k)) (IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 k)) ^ 2).sum ≤ N * ε' ^ 2 := by
      rw [h_eq_hyp_1612]
      calc ∑ i, dist (w.matrixMatrixDef_14 (g i • sumDef_200 i)) (IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) ^ 2 ≤ ∑ _i : Fin N, ε' ^ 2 :=
            Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (hrd i) 2
        _ = N * ε' ^ 2 := by simp
    have hε : 0 ≤ ε' := le_trans dist_nonneg (h_step_hyp_37684 ⟨0, hN⟩)
    have h_step_hyp_59064 : dist (core_arithmetic_prop_lem_1546 Finset.univ fun i => w.matrixMatrixDef_14 (g i • sumDef_200 i)) (core_arithmetic_prop_lem_1546 Finset.univ fun i => IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) ^ 2 ≤
        (√N * ε') ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      exact (show dist (core_arithmetic_prop_lem_1546 Finset.univ fun i => w.matrixMatrixDef_14 (g i • sumDef_200 i)) (core_arithmetic_prop_lem_1546 Finset.univ fun i => IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) ^ 2 = _
        from hsq) ▸ hs
    have h2 := abs_le_of_sq_le_sq' h_step_hyp_59064 (by positivity) |>.2
    linarith [dist_triangle (core_arithmetic_prop_lem_1546 Finset.univ fun i => g i • sumDef_200 i)
      (core_arithmetic_prop_lem_1546 Finset.univ fun i => w.matrixMatrixDef_14 (g i • sumDef_200 i)) (core_arithmetic_prop_lem_1546 Finset.univ fun i => IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i))]
  · intro i j hij u hu hfix
    have h_log_le_hyp_706 : ConvexMeasureConeNs26 (I j) u := hfix.convex_measure_prop_lem_1182 (hIn j)
    have hd : Disjoint (I i ∪ J i) (I j) := (h_finrank_le_hyp_46 hij).mono_right Finset.subset_union_left
    rw [(w.artin_galois_prop_lem_18 (I i ∪ J i) (I j) hd (g i • sumDef_200 i) 0 u 0 (hyL i) (closed_disjoint_abs_exists_lem _).1.zero h_log_le_hyp_706
      (closed_disjoint_abs_exists_lem _).1.zero).2.1, convex_measure_eq_lem_500 (absDef_564 (g i • sumDef_200 i)) (absDef_564 u)]
    exact ArtinGaloisNs2038.disjoint_eq_zero_lem w.toExt hu _

end AnalyticZeroFree.Field.Quantitative
