import Proofs.CombinatoricsGraph.ConvexMeasureNs182CombinatoricsGraphIff
import Proofs.CoreArithmetic.ECoreArithmeticEqPart13
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart3
import Proofs.CoreArithmetic.CoreArithmeticNs2854WittSubspacePoints

noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E
open PlacedTensorLiouville.MatrixLinearNs370 (mvpoly_poly_eq_lem_28 IsPrimeLePred116)

theorem combinatorics_graph_eq_lem_6060 {Γ : Type} {E : towerBound → Γ} {I : Finset CombinatoricsGraphNs16} (h : DependsOn E (I : Set CombinatoricsGraphNs16)) : MatrixLinearNs370.IsConvexMeasureEqPred184 E (IsPrimeLePred116 I) :=
  fun _ _ e => h fun n hn => congrFun e ⟨n, hn⟩

theorem WittSubspacePointsNs4.combinatorics_graph_eq_of_disjoint_lem_20 {Γ : Type} {E : towerBound → Γ} {I : Finset CombinatoricsGraphNs16} {g : SchemesCurvesNs400} (k : WittSubspacePointsNs4 I g) (h : DependsOn E (I : Set CombinatoricsGraphNs16)) :
    convex_measure_eq_lem_1760 g E = E := funext fun ω => combinatorics_graph_eq_lem_6060 h _ _ (congrFun k ω)

theorem WittSubspacePointsNs4.mono {I I' : Finset CombinatoricsGraphNs16} {g : SchemesCurvesNs400} (k : WittSubspacePointsNs4 I g) (h : I' ⊆ I) : WittSubspacePointsNs4 I' g :=
  k.combinatorics_graph_eq_of_disjoint_lem_20 ((MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_6710 I').mono (Finset.coe_subset.2 h))

theorem WittSubspacePointsNs4.mul {I : Finset CombinatoricsGraphNs16} {g h : SchemesCurvesNs400} (k : WittSubspacePointsNs4 I g) (k' : WittSubspacePointsNs4 I h) : WittSubspacePointsNs4 I (g * h) :=
  (congrArg (convex_measure_eq_lem_1760 g) k').trans k

theorem WittSubspacePointsNs4.core_arithmetic_eq_lem_90 {I : Finset CombinatoricsGraphNs16} {g : SchemesCurvesNs400} (k : WittSubspacePointsNs4 I g) : WittSubspacePointsNs4 I g⁻¹ :=
  (congrArg (convex_measure_eq_lem_1760 g⁻¹) k).symm.trans (funext fun ω => congrArg (IsPrimeLePred116 I) (g.1.symm_apply_apply ω))

theorem core_arithmetic_eq_lem_11732 : DisjointStruct10 := by
  intro Γ E I K K' g hI hK dep convex_measure_eq_lem_6174 ind
  have mvpolyPolyDerivDef_18 := MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_6710 I
  have keep : WittSubspacePointsNs4 I g := MatrixLinearNs370.Renaming.combinatorics_graph_eq_of_disjoint_lem_20 (MatrixLinearNs370.CombinatoricsGraphNs702.renaming convex_measure_eq_lem_6174).1 hI.symm mvpolyPolyDerivDef_18
  have IsSumEqZeroPred6 : Indep (convex_measure_eq_lem_1760 g E) (IsPrimeLePred116 I) := keep ▸ ind.convex_measure_eq_lem_1760 g
  have both : DependsOn (mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g E) (IsPrimeLePred116 I)) ((I ∪ K' : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := fun _ _ e =>
    Prod.ext (convex_measure_eq_lem_6174.combinatorics_graph_prop_of_disjoint_lem hI dep e) (mvpolyPolyDerivDef_18 fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_left _ hn)))
  have IsMatrixLePred24 := MatrixLinearNs370.convex_measure_prop_of_disjoint_lem_2 (MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_6710 K) both
    (Finset.disjoint_union_right.2 ⟨(hI.mono_right Finset.subset_union_left).symm, hK.symm⟩)
  refine ⟨keep, (IsMatrixLePred24.convex_measure_eq_lem_18 IsSumEqZeroPred6).2.mono (fun _ _ e => e) fun _ _ e => funext fun n => ?_⟩
  rcases Finset.mem_union.1 n.2 with h | h
  exacts [congrFun (congrArg Prod.snd e) ⟨n, h⟩, congrFun (congrArg Prod.fst e) ⟨n, h⟩]

theorem core_arithmetic_eq_lem_4856 : DisjointZmodStruct6 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_41474, -⟩ := core_arithmetic_eq_lem_19060
  intro σ _ _ q _ V I I' E₀ p h_step_hyp_58730 h_step_hyp_432 h_step_hyp_40588
  obtain ⟨⟨J, matrix_eq_zero_lem_168⟩, -⟩ := h_step_hyp_40588.1
  obtain ⟨g, K, hK, hex⟩ := MatrixLinearNs370.disjoint_exists_lem_6 (J \ I') (I ∪ I')
  have h_eq_hyp_9790 := (MatrixLinearNs370.CombinatoricsGraphNs702.renaming hex).1
  have hdisj : Disjoint (J \ I' ∪ K) I' := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    rcases Finset.mem_union.1 hx with hx | hx
    · exact (Finset.mem_sdiff.1 hx).2 hx'
    · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_right _ hx'))
  have hfix : convexMeasureDef_90 g V = V := funext fun α => MatrixLinearNs370.Renaming.combinatorics_graph_eq_of_disjoint_lem_20 h_eq_hyp_9790 hdisj (h_step_hyp_58730 α)
  have h_eq_hyp_4374 := h_step_hyp_41474 q V E₀ p h_step_hyp_40588 (fun α => ⟨I', h_step_hyp_58730 α⟩) g
  rw [hfix] at h_eq_hyp_4374
  have hJ' : DependsOn (fun ω α => E₀ α ω) (((J ∩ I' ∪ J \ I' : Finset CombinatoricsGraphNs16)) : Set CombinatoricsGraphNs16) := by
    have e : J ∩ I' ∪ J \ I' = J := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [e]; exact matrix_eq_zero_lem_168
  have h_disjoint_hyp_26 : Disjoint (J ∩ I') (J \ I' ∪ K) := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    have h_eq_hyp_5142 := (Finset.mem_inter.1 hx).2
    rcases Finset.mem_union.1 hx' with hx' | hx'
    · exact (Finset.mem_sdiff.1 hx').2 h_eq_hyp_5142
    · exact hK hx' (Finset.mem_union_right _ (Finset.mem_union_right _ h_eq_hyp_5142))
  have h_lin_indep_not_hyp : DependsOn (fun ω α => convex_measure_eq_lem_1760 g (E₀ α) ω) (((J ∩ I' ∪ K : Finset CombinatoricsGraphNs16)) : Set CombinatoricsGraphNs16) :=
    MatrixLinearNs370.CombinatoricsGraphNs702.combinatorics_graph_prop_of_disjoint_lem hex h_disjoint_hyp_26 hJ'
  refine ⟨fun α => convex_measure_eq_lem_1760 g (E₀ α), J ∩ I' ∪ K, h_eq_hyp_4374, ?_, fun α ω ω' e => congrFun (h_lin_indep_not_hyp e) α⟩
  rw [Finset.disjoint_left] at hK h_step_hyp_432 ⊢
  intro x hxI hx
  rcases Finset.mem_union.1 hx with hx | hx
  · exact h_step_hyp_432 hxI (Finset.mem_inter.1 hx).2
  · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))

private theorem combinatorics_graph_eq_lem_1390 {K : Type} [Field K] (W : ConvexMeasureNs210 K) (g : SchemesCurvesNs400) (z : W.M.F) :
    norm_integral_eq_of_measurable_lem (W.matrix_linear_eq_lem_120 g z).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem z.matrix_linear_eq_lem_3254 := by
  have e : (W.matrix_linear_eq_lem_120 g z).matrix_linear_eq_lem_3254 = W.matrix_linear_eq_lem_120 g z.matrix_linear_eq_lem_3254 := by rw [FilteredRingGrading.matrix_linear_eq_lem_3254, W.convex_measure_eq_lem_6816]; rfl
  rw [e, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem, ← (W.convex_measure_eq_lem_2734 g).dist_eq z.matrix_linear_eq_lem_3254 0, W.convex_measure_eq_zero_lem_490]

private theorem combinatorics_graph_le_lem_3088 {K : Type} [Field K] (W : ConvexMeasureNs210 K) (g : SchemesCurvesNs400) (z : W.M.F) :
    dist z (W.matrix_linear_eq_lem_120 g z) ≤ 2 * norm_integral_eq_of_measurable_lem z.matrix_linear_eq_lem_3254 := by
  have e : dist z (W.matrix_linear_eq_lem_120 g z) = dist z.matrix_linear_eq_lem_3254 (W.matrix_linear_eq_lem_120 g z.matrix_linear_eq_lem_3254) := by
    rw [← FilteredRingGrading.convex_measure_eq_lem_4590 z (W.matrix_linear_eq_lem_120 g z) (-z.integrable_integral_eq_of_tendsto_lem)]
    rfl
  have e0 : dist 0 (W.matrix_linear_eq_lem_120 g z.matrix_linear_eq_lem_3254) = norm_integral_eq_of_measurable_lem z.matrix_linear_eq_lem_3254 := by
    rw [← W.convex_measure_eq_zero_lem_490 g, (W.convex_measure_eq_lem_2734 g).dist_eq, dist_comm]
    rfl
  rw [e]
  calc dist z.matrix_linear_eq_lem_3254 (W.matrix_linear_eq_lem_120 g z.matrix_linear_eq_lem_3254) ≤ dist z.matrix_linear_eq_lem_3254 0 + dist 0 (W.matrix_linear_eq_lem_120 g z.matrix_linear_eq_lem_3254) := dist_triangle _ _ _
    _ = 2 * norm_integral_eq_of_measurable_lem z.matrix_linear_eq_lem_3254 := by rw [e0, two_mul]; rfl

private theorem combinatorics_graph_eq_lem_6174 {A : ConvexMeasureReductionNs} (P : A.CoreArithmeticInjNs2) (y : A.M.F) :
    norm_integral_eq_of_measurable_lem (A.primeDef_126 P y).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
  change norm_integral_eq_of_measurable_lem ((A.primeDef_126 P y).convex_measure_eq_lem_126 (-(A.primeDef_126 P y).integrable_integral_eq_of_tendsto_lem)) = norm_integral_eq_of_measurable_lem (y.convex_measure_eq_lem_126 (-y.integrable_integral_eq_of_tendsto_lem))
  rw [ConvexMeasureReductionNs.convex_measure_eq_lem_1674, ← ConvexMeasureReductionNs.convex_measure_eq_lem_7690, ConvexMeasureReductionNs.convex_measure_eq_lem_3584]

theorem core_arithmetic_eq_lem_6662 : IsCoreArithmeticEqPred3030 := by
  intro convexMeasureDef_102 A n S 𝒜 _ _ F I₀ I g y e p m m' core_arithmetic_prop_lem_586 free
  refine (convexMeasureDef_102 S).mono ((convexMeasureDef_102 S).and core_arithmetic_prop_lem_586 free) le_rfl fun P _ ⟨hx, E, hE, Γ, V, hV, fix⟩ => ?_
  obtain ⟨x, hfix, hd⟩ := hx E hE
  have hr : A.primeDef_126 P (g • y) = g • A.primeDef_126 P y := ConvexMeasureReductionNs.convex_measure_eq_lem_7158 P g y
  have hd' : dist (g • A.primeDef_126 P y) (g • x) ≤ e := by rwa [_root_.dist_smul]
  refine ⟨Γ, V, g • x, hV, fun h k e => ?_, fun h _ _ => ?_, hr ▸ hd'⟩
  · have := hfix (g⁻¹ * h * g) fun α =>
      (congrArg (convex_measure_eq_lem_1760 g⁻¹) (fix h k e α)).trans (funext fun ω => congrArg (E α) (g.1.symm_apply_apply ω))
    rwa [mul_smul, mul_smul, inv_smul_eq_iff] at this
  · have hz : dist (g • A.primeDef_126 P y) (h • g • A.primeDef_126 P y) ≤ _ := combinatorics_graph_le_lem_3088 (A.tensor_liouville_le_lem_2 P) h (g • A.primeDef_126 P y)
    have hc : norm_integral_eq_of_measurable_lem (g • A.primeDef_126 P y).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := (combinatorics_graph_eq_lem_1390 (A.tensor_liouville_le_lem_2 P) g (A.primeDef_126 P y)).trans (combinatorics_graph_eq_lem_6174 P y)
    have h₁ := dist_triangle4 (g • x) (g • A.primeDef_126 P y) (h • g • A.primeDef_126 P y) (h • g • x)
    have h₂ : dist (h • g • A.primeDef_126 P y) (h • g • x) ≤ e := by rwa [_root_.dist_smul]
    rw [dist_comm] at hd'
    linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
