import Proofs.CoreArithmetic.CoreArithmeticNs48CoreArithmeticEqPart4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMove
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMem
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart33

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs48.CombinatoricsGraphNs812.ConvexMeasureNs64
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.CoreArithmeticNs48

theorem combinatorics_graph_subset_lem_2 {L : Type*} [CoreArithmeticExtendNs4 L] (u v : FilteredRingGrading L) : u.matrix_linear_eq_lem_3254 ⊞₂ v.matrix_linear_eq_lem_3254 = (u ⊞₂ v).matrix_linear_eq_lem_3254 := by
  rw [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.convex_measure_eq_lem_6664, CoreArithmeticNs3666.convex_measure_eq_lem_5090, FilteredRingGrading.convex_measure_eq_lem_6664, CoreArithmeticNs3666.convex_measure_eq_lem_5090,
    FilteredRingGrading.convex_measure_eq_lem_364, FilteredRingGrading.convex_measure_eq_lem_1062, neg_add_rev]

theorem combinatorics_graph_prop_lem_912 {Γ : Type} {E : towerBound → Γ} {J J' : Finset CombinatoricsGraphNs16} (h : DependsOn E (J : Set CombinatoricsGraphNs16))
    (matrix_eq_zero_lem_168 : J ⊆ J') :
    DependsOn E (J' : Set CombinatoricsGraphNs16) :=
  fun _ _ hx => h fun i hi => hx i (Finset.mem_coe.2 (matrix_eq_zero_lem_168 (Finset.mem_coe.1 hi)))

theorem SchemesCurvesNs32 {ι : Type} (W : Finset ι) (q : ι → Finset CombinatoricsGraphNs16 → Prop)
    (mono : ∀ i J J', J ⊆ J' → q i J → q i J') (h : ∀ i ∈ W, ∃ J, q i J) :
    ∃ N : Finset CombinatoricsGraphNs16, ∀ i ∈ W, q i N := by
  classical
  induction W using Finset.induction_on with
  | empty => exact ⟨∅, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | @insert a s ha ih =>
    obtain ⟨N, hN⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨J, matrix_eq_zero_lem_168⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨N ∪ J, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact mono _ _ _ Finset.subset_union_right matrix_eq_zero_lem_168
    · exact mono _ _ _ Finset.subset_union_left (hN i hi)

theorem sqrt_le_lem_98 {X r D δ : ℝ} (h_step_hyp_61424 : 0 ≤ X) (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hD0 : 0 ≤ D)
    (hX2 : X ^ 2 = 4 * r ^ 2 - D ^ 2) (hD : Real.sqrt 2 * r - δ ≤ D) : X ≤ Real.sqrt 2 * r + δ := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsr : (Real.sqrt 2 * r) ^ 2 = 2 * r ^ 2 := by rw [mul_pow, hs]
  have hB : 0 ≤ Real.sqrt 2 * r + δ := by positivity
  have hsq : X ^ 2 ≤ (Real.sqrt 2 * r + δ) ^ 2 := by
    rcases le_total δ (Real.sqrt 2 * r) with hc | hc
    · have h2 : (Real.sqrt 2 * r - δ) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith) hD 2
      nlinarith [sq_nonneg δ, mul_nonneg (mul_nonneg hs0 hr) hδ]
    · have h_le_hyp_7764 : 2 * r ≤ Real.sqrt 2 * r + δ := by nlinarith [mul_nonneg (sub_nonneg.2 hs1) hr]
      have h4 : (2 * r) ^ 2 ≤ (Real.sqrt 2 * r + δ)     ^ 2 := pow_le_pow_left₀ (by positivity) h_le_hyp_7764 2
      nlinarith [sq_nonneg D]
  exact (pow_le_pow_iff_left₀ h_step_hyp_61424 hB two_ne_zero).1 hsq

theorem combinatorics_graph_eq_lem_6076 {A : MatrixLinearNs110} (g : SchemesCurvesNs400) (y : A.M.F) :
    norm_integral_eq_of_measurable_lem (y ⊞₂ g • y).matrix_linear_eq_lem_3254 ^ 2 = 4 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ^ 2 - dist y (g • y) ^ 2 := by
  have hm : PlacedTensorLiouville.mass_2 (A.M.Sub Unit) = 1 := A.mass
  have hnm : norm_integral_eq_of_measurable_lem (g • y).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := ConvexMeasureNs118.combinatorics_graph_eq_lem_1390 g y
  have h_eq_hyp_8354 : (g • y).integrable_integral_eq_of_tendsto_lem = y.integrable_integral_eq_of_tendsto_lem := ConvexMeasureNs210.convex_measure_eq_lem_6816 A.toConvexMeasureNs210 g y
  have e1 := CoreArithmeticNs3666.convex_measure_le_lem_3988 y.matrix_linear_eq_lem_3254 (g • y).matrix_linear_eq_lem_3254
  have e2 := CoreArithmeticNs3666.abs_le_lem_16 y.matrix_linear_eq_lem_3254 (g • y).matrix_linear_eq_lem_3254
  have matrix_linear_eq_lem_9940 : dist y (g • y) ^ 2 = dist y.matrix_linear_eq_lem_3254 (g • y).matrix_linear_eq_lem_3254 ^ 2 := by
    rw [FilteredRingGrading.convex_measure_le_lem_2794 hm y (g • y), h_eq_hyp_8354]; ring
  rw [← combinatorics_graph_subset_lem_2]
  rw [hnm] at e1 e2
  linarith

theorem combinatorics_graph_eq_lem_6272 (hR : IsCoreArithmeticEqPred1736) (hX : DisjointStruct8) (hD : CoreArithmeticStruct270) (hF : IsDisjointExistsPred10) : IsCardExistsPred28 := by
  classical
  have hT : HeightTransfer := hR.2.2.2.1
  have h_eq_hyp_9294 : IsCoreArithmeticEqPred3042 := hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro A d n S I y e m h_le_hyp_4390 h_step_hyp_22306 he h_card_lt_hyp
  obtain ⟨cardDef_78, h_step_hyp_26126, h_step_hyp_13630⟩ := id h_le_hyp_4390
  have h_step_hyp_63096 : ∀ g : SchemesCurvesNs400, S.AbelianHeightsNs112 (g • y) := fun g => by
    obtain ⟨a, b, c⟩ := h_eq_hyp_9294 d y S.CombinatoricsGraphNs470 g cardDef_78 h_step_hyp_26126
    exact (show A.ConvexMeasureReductionNs2 (g • y) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (g • y) S.CombinatoricsGraphNs470 ∧ d.D (g • y) ≤
        S.AbelianHeightsNs490 from ⟨a, b, c.le.trans h_step_hyp_13630⟩)
  have matrix_linear_mem_lem_1702 : 0 ≤ S.mvpoly_poly_eq_lem_4 := Real.sqrt_nonneg _
  have h_cont_hyp_126 : ∀ (P : Nat.Primes) (k : SchemesCurvesNs400), A.primeDef_126 P (k • y) = k • A.primeDef_126 P y :=
      fun P k => A.convex_measure_eq_lem_7158 P k y
  obtain ⟨WittSubspaceNs1172, hB1, h1⟩ := h_step_hyp_22306
  obtain ⟨N₀, hN₀⟩ := SchemesCurvesNs32 S.W (fun P J => P ∉ WittSubspaceNs1172 → ∃ (Γ : Type) (E : towerBound → Γ) (w : (A.res P).M.F),
      DependsOn E (J : Set CombinatoricsGraphNs16) ∧ Indep E (MatrixLinearNs370.IsPrimeLePred116 I) ∧ (∀ h : SchemesCurvesNs400, convex_measure_eq_lem_1760 h E = E → h • w = w) ∧
      dist (A.primeDef_126 P y) w ≤ e)
    (fun P J J' matrix_eq_zero_lem_168 hq hP => by
      obtain ⟨Γ, E, w, hE, h_prod_mem_hyp_4⟩ := hq hP
      exact ⟨Γ, E, w, combinatorics_graph_prop_lem_912 hE matrix_eq_zero_lem_168, h_prod_mem_hyp_4⟩)
    (fun P hP => by
      by_cases h_le_hyp_15198 : P ∈ WittSubspaceNs1172
      · exact ⟨∅, fun h => absurd h_le_hyp_15198 h⟩
      · obtain ⟨Γ, E, w, h_step_hyp_26658, hfix, hdist⟩ := h1 P hP h_le_hyp_15198
        obtain ⟨J, matrix_eq_zero_lem_168⟩ := h_step_hyp_26658.1
        exact ⟨J, fun _ => ⟨Γ, E, w, matrix_eq_zero_lem_168, h_step_hyp_26658, hfix, hdist⟩⟩)
  have hN : ∀ P ∈ S.W, P ∉ WittSubspaceNs1172 → ∃ (Γ : Type) (E : towerBound → Γ) (w : (A.res P).M.F),
      DependsOn E ((I ∪ N₀ : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) ∧ Indep E (MatrixLinearNs370.IsPrimeLePred116 I) ∧
      (∀ h : SchemesCurvesNs400, convex_measure_eq_lem_1760 h E = E → h • w = w) ∧ dist (A.primeDef_126 P y) w ≤ e := fun P hP h_le_hyp_15198 => by
    obtain ⟨Γ, E, w, hE, h_prod_mem_hyp_4⟩ := hN₀ P hP h_le_hyp_15198
    exact ⟨Γ, E, w, combinatorics_graph_prop_lem_912 hE Finset.subset_union_right, h_prod_mem_hyp_4⟩
  obtain ⟨g, K', hK', h_step_hyp_10822⟩ := MatrixLinearNs370.disjoint_exists_lem_6 ((I ∪ N₀) \ I) (I ∪ (I ∪ N₀))
  have core_arithmetic_eq_lem_3242 : Disjoint I ((I ∪ N₀) \ I ∪ K') := Finset.disjoint_left.2 fun x hxI hx => by
    rcases Finset.mem_union.1 hx with h | h
    · exact (Finset.mem_sdiff.1 h).2 hxI
    · exact Finset.disjoint_left.1 hK' h (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
  have has_deriv_eq_lem_62 : Disjoint K' ((I ∪ N₀) \ I) :=
    Finset.disjoint_left.2 fun x hx hx' =>
        Finset.disjoint_left.1 hK' hx (Finset.mem_union_left _ hx')
  have h_subset_hyp_82 : I ∪ N₀ ⊆ I ∪ ((I ∪ N₀) \ I) := fun x hx => by
    simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
  have zmodZmodDef_144 : IsDisjointExistsPred12 I g := by
    unfold IsDisjointExistsPred12; exact ⟨(I ∪ N₀) \ I ∪ K', core_arithmetic_eq_lem_3242, (MatrixLinearNs370.CombinatoricsGraphNs702.renaming h_step_hyp_10822).1⟩
  obtain ⟨g', N', hNN', h_norm_le_hyp_172, matrix_linear_mem_of_ideal_lem_42⟩ := hF y cardDef_78 (I ∪ N₀)
  obtain ⟨CoreArithmeticNs626, val_fld_5392, h3⟩ := hT S y (g' • y) h_le_hyp_4390 (h_step_hyp_63096 g')
  obtain ⟨P, h_step_hyp_48220, h_le_hyp_15198⟩ : ∃ P ∈ S.W, P ∉ WittSubspaceNs1172 ∪ CoreArithmeticNs626 := by
    by_contra hno
    push_neg at hno
    have hc1 := Finset.card_le_card (show S.W ⊆ WittSubspaceNs1172 ∪ CoreArithmeticNs626 from fun P hP => hno P hP)
    have norm_le_lem_26 := Finset.card_union_le WittSubspaceNs1172 CoreArithmeticNs626
    have hc : (S.W.card : ℝ) ≤ WittSubspaceNs1172.card + CoreArithmeticNs626.card := by exact_mod_cast hc1.trans norm_le_lem_26
    have h0 : (0 : ℝ) ≤ CoreArithmeticNs626.card := Nat.cast_nonneg _
    linarith
  rw [Finset.mem_union, not_or] at h_le_hyp_15198
  obtain ⟨Γ, E, w, h_le_hyp_8370, h_step_hyp_26658, hfix, hdist⟩ := hN P h_step_hyp_48220 h_le_hyp_15198.1
  obtain ⟨-, -, h_step_hyp_42088, -⟩ := h3 P h_step_hyp_48220 h_le_hyp_15198.2
  rw [h_cont_hyp_126 P g'] at h_step_hyp_42088
  have h_eq_hyp_3916 := hX E I ((I ∪ N₀) \ I) K' g core_arithmetic_eq_lem_3242 has_deriv_eq_lem_62 (combinatorics_graph_prop_lem_912 h_le_hyp_8370 h_subset_hyp_82) h_step_hyp_10822 h_step_hyp_26658
  have h_step_hyp_33310 : Indep (convex_measure_eq_lem_1760 g' E) E := MatrixLinearNs370.convex_measure_prop_of_disjoint_lem_2 (matrix_linear_mem_of_ideal_lem_42 E h_le_hyp_8370) h_le_hyp_8370 hNN'.symm
  have heq := hD E w g g' hfix h_eq_hyp_3916.1 h_step_hyp_33310
  have hlip : dist (A.primeDef_126 P y) (A.primeDef_126 P (g • y)) ≤ dist y (g • y) := by
    simpa using (A.convex_measure_le_lem_2554 P).dist_le_mul y (g • y)
  rw [h_cont_hyp_126 P g] at hlip
  have a1 := dist_triangle4 w (A.primeDef_126 P y) (g • A.primeDef_126 P y) (g • w)
  have a2 := dist_triangle4 (A.primeDef_126 P y) w (g' • w) (g' • A.primeDef_126 P y)
  have mvpoly_poly_eq_lem_1986 := _root_.dist_smul g (A.primeDef_126 P y) w
  have polynomial_rings_eq_lem_4406 := _root_.dist_smul g' w (A.primeDef_126 P y)
  have polynomial_rings_eq_lem_3516 := dist_comm w (A.primeDef_126 P y)
  have hd' : Real.sqrt 2 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ dist y (g' • y) := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hB : 0 ≤ Real.sqrt 2 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := mul_nonneg (Real.sqrt_nonneg _) (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _)
    refine (pow_le_pow_iff_left₀ hB dist_nonneg two_ne_zero).1 ?_
    rw [h_norm_le_hyp_172, mul_pow, hs]
  have hchain : Real.sqrt 2 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 - (4 * e + S.mvpoly_poly_eq_lem_4) ≤ dist y (g • y) := by linarith
  have hnorm : norm_integral_eq_of_measurable_lem (y ⊞₂ g • y).matrix_linear_eq_lem_3254 ≤ Real.sqrt 2 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + (4 * e + S.mvpoly_poly_eq_lem_4) :=
    sqrt_le_lem_98 (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) (by linarith) dist_nonneg
        (combinatorics_graph_eq_lem_6076 g y) hchain
  obtain ⟨SchemesCurvesNs650, val_fld_2436, h2⟩ := hT S y (g • y) h_le_hyp_4390 (h_step_hyp_63096 g)
  refine ⟨g, zmodZmodDef_144, hnorm, ?_⟩
  unfold IsCoreArithmeticExistsPred16 ConvexMeasureNs412.ConvexMeasureNs2124
  refine ⟨WittSubspaceNs1172 ∪ SchemesCurvesNs650, ?_, fun Q hQ h_step_hyp_18422 => ?_⟩
  · have hc := Finset.card_union_le WittSubspaceNs1172 SchemesCurvesNs650
    have hc' : ((WittSubspaceNs1172 ∪ SchemesCurvesNs650).card : ℝ) ≤ WittSubspaceNs1172.card + SchemesCurvesNs650.card := by exact_mod_cast hc
    linarith
  · rw [Finset.mem_union, not_or] at h_step_hyp_18422
    obtain ⟨Γ, E, w, h_le_hyp_8370, h_step_hyp_26658, hfix, hdist⟩ := hN Q hQ h_step_hyp_18422.1
    obtain ⟨-, h2b, -, -⟩ := h2 Q hQ h_step_hyp_18422.2
    rw [h_cont_hyp_126 Q g] at h2b
    have h_eq_hyp_3916 := hX E I ((I ∪ N₀) \ I) K' g core_arithmetic_eq_lem_3242 has_deriv_eq_lem_62 (combinatorics_graph_prop_lem_912 h_le_hyp_8370 h_subset_hyp_82) h_step_hyp_10822 h_step_hyp_26658
    refine ⟨Γ × Γ, MatrixLinearNs370.mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g E) E, w ⊞₂ g • w, h_eq_hyp_3916.2, fun h hh => ?_, ?_⟩
    · have hA : convex_measure_eq_lem_1760 h (convex_measure_eq_lem_1760 g E) = convex_measure_eq_lem_1760 g E := congrArg (fun F : towerBound → Γ × Γ => fun ω => (F ω).1) hh
      have hB : convex_measure_eq_lem_1760 h E = E := congrArg (fun F : towerBound → Γ × Γ => fun ω => (F ω).2) hh
      have hw : h • w = w := hfix h hB
      have h_step_hyp_46626 : h • g • w = g • w := by
        have hc := hfix (g⁻¹ * h * g) (by
          show convex_measure_eq_lem_1760 g⁻¹ (convex_measure_eq_lem_1760 h (convex_measure_eq_lem_1760 g E)) = E
          rw [hA]; exact funext fun ω => congrArg E (g.1.symm_apply_apply ω))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
        exact hc
      calc h • (w ⊞₂ g • w) = h • w ⊞₂ h • (g • w) := ConvexMeasureNs210.convex_measure_eq_lem_4974 (A.res Q) h w (g • w)
        _ = w ⊞₂ g • w := by rw [hw, h_step_hyp_46626]
    · have prod_prop_lem := CoreArithmeticNs3666.convex_measure_eq_lem_7224 (A.primeDef_126 Q y) (g • A.primeDef_126 Q y) w (g • w)
      have mvpoly_poly_eq_lem_1986 := _root_.dist_smul g (A.primeDef_126 Q y) w
      have det_eq_lem_342 := dist_triangle (A.primeDef_126 Q (y ⊞₂ g • y)) (A.primeDef_126 Q y ⊞₂ g • A.primeDef_126 Q y) (w ⊞₂ g • w)
      linarith

theorem combinatorics_graph_eq_lem_5042 : IsCoreArithmeticEqPred2518 := fun _ _ hR hX hD hF => combinatorics_graph_eq_lem_6272 hR hX hD hF

end Arithmetic2.E.CoreArithmeticNs48.CombinatoricsGraphNs812.ConvexMeasureNs64
