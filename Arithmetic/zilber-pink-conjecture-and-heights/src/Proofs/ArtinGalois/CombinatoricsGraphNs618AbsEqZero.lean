module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Zmod96
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs3832
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEqPart8
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.MatrixLinearNs370DefsTowerBound
public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618LogSum12
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618BoxConvexMeasureLe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs976
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConeAbs56
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42
public import Proofs.CombinatoricsGraph.MatrixLinearNs370ConjPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.MatrixLinearNs1402
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

variable {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : κ → Type} (Z : ∀ k, towerBound → Γ k) (s : κ → ℝ≥0)

theorem abs_eq_zero_lem_428 : ConvexMeasureConeNs22 {y : h.W.M.F | y.integrable_integral_eq_of_tendsto_lem = 0} where
  zero := FilteredRingGrading.convex_measure_eq_zero_lem_854
  smul c x hx := by
    show (c • x).integrable_integral_eq_of_tendsto_lem = 0
    rw [FilteredRingGrading.integral_le_lem_12, show x.integrable_integral_eq_of_tendsto_lem = 0 from hx, mul_zero]
  box x hx y hy := by
    show (x ⊞₂ y).integrable_integral_eq_of_tendsto_lem = 0
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, show x.integrable_integral_eq_of_tendsto_lem = 0 from hx, show y.integrable_integral_eq_of_tendsto_lem = 0 from hy, add_zero]

theorem combinatorics_graph_eq_lem_3636 {y : h.W.M.F} (hy : y.integrable_integral_eq_of_tendsto_lem = 0) : y.matrix_linear_eq_lem_3254 = y := by
  unfold FilteredRingGrading.matrix_linear_eq_lem_3254
  rw [hy, neg_zero, FilteredRingGrading.convex_measure_eq_lem_2798]

theorem artin_galois_eq_zero_lem_788 (hL : ∀ k, Loc (Z k)) : (coreArithmeticDef_1216 h.W Z s).integrable_integral_eq_of_tendsto_lem = 0 :=
  (abs_eq_zero_lem_428 h).core_arithmetic_prop_lem_1546 fun k _ => (abs_eq_zero_lem_428 h).smul _ _ (h.W.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 (hL k))).1

theorem artin_galois_eq_lem_7782 (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 Z) {Θ : κ → Type} {A : ∀ k, towerBound → Θ k} (h_step_hyp_36432 : ∀ k, Loc (A k))
    (h_card_le_hyp_46 : ∀ k, IsConvexMeasureEqPred184 (A k) (Z k)) :
    IsMvpolyPolyIdealEqZeroPred12 h.W (fun o k => A k o) = core_arithmetic_prop_lem_1546 Finset.univ fun k => IsMvpolyPolyIdealEqZeroPred12 h.W (A k) := by
  obtain ⟨g, I, hd, h_lin_indep_not_hyp⟩ := IsConvexMeasureExistsPred82.disjoint_exists_lem_48
  apply MulAction.injective g
  beta_reduce
  rw [abs_eq_lem_178, convex_measure_eq_lem_5350 g (convex_measure_eq_zero_lem_358 h_step_hyp_36432)]
  have h1 : (fun k => g • IsMvpolyPolyIdealEqZeroPred12 h.W (A k)) = fun k => IsMvpolyPolyIdealEqZeroPred12 h.W (convex_measure_eq_lem_1760 g (A k)) :=
    funext fun k => convex_measure_eq_lem_5350 g (h_step_hyp_36432 k)
  rw [h1]
  exact convex_measure_eq_of_disjoint_lem_58 h.W (Z := fun k => convex_measure_eq_lem_1760 g (A k))
    (fun k => fun _ _ hxy => h_card_le_hyp_46 k _ _ (h_lin_indep_not_hyp k hxy)) hd

theorem log_card_sum_le_lem_60 (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 Z) (hL : ∀ k, Loc (Z k)) {Θ : κ → Type} [∀ k, Fintype (Θ k)]
    {A : ∀ k, towerBound → Θ k} (hA : ∀ k, MatrixLinearNs1134 (A k)) (h_card_le_hyp_46 : ∀ k, IsConvexMeasureEqPred184 (A k) (Z k)) :
    ∑ k, (s k : ℝ) * Real.log (Fintype.card (Θ k)) ≤ tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 h.W (fun o k => A k o)) (coreArithmeticDef_1216 h.W Z s) := by
  have h_step_hyp_36432 : ∀ k, Loc (A k) := fun k => (hL k).convex_measure_eq_lem_7476 (h_card_le_hyp_46 k)
  rw [artin_galois_eq_lem_7782 h Z IsConvexMeasureExistsPred82 h_step_hyp_36432 h_card_le_hyp_46, show coreArithmeticDef_1216 h.W Z s = core_arithmetic_prop_lem_1546 Finset.univ (fun k => s k • IsMvpolyPolyIdealEqZeroPred12 h.W (Z k)) from rfl]
  haveI : h.W.IsDense := h.toExt.artin_galois_eq_lem_1964
  have key := (sum_eq_lem_2354 (W := h.W) IsConvexMeasureExistsPred82 (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_eq_lem_6748 (convex_measure_eq_zero_lem_358 hL))
    (𝒦 := fun k => {y : h.W.M.F | ConvexMeasureConeNs14 y ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (Z k) y}) (fun k => abs_prop_lem_56 (h := h) (Z k))
    (fun k y hy => hy) (x := fun k => IsMvpolyPolyIdealEqZeroPred12 h.W (A k)) (x' := fun k => s k • IsMvpolyPolyIdealEqZeroPred12 h.W (Z k))
    (fun k => ⟨convex_measure_eq_lem_3042 (h_step_hyp_36432 k), (convex_measure_eq_lem_6708 (h_step_hyp_36432 k)).mono (h_card_le_hyp_46 k)⟩)
    (fun k => abs_mem_lem_248 (h := h) (hL k) (fun _ _ e => e) (s k))
    ((closed_abs_eq_lem_2 _).1.zero) ((closed_abs_eq_lem_2 _).1.zero)).2.2.1
  simp only [convex_measure_eq_lem_2852, convex_measure_eq_zero_lem_578, add_zero] at key
  rw [key]
  refine le_of_eq (Finset.sum_congr rfl fun k _ => ?_)
  rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_500, convex_measure_eq_lem_470 (hL k) (h_card_le_hyp_46 k), (hA k).H]

theorem log_card_sum_le_lem_58 (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 Z) (hL : ∀ k, Loc (Z k)) {Θ : κ → Type} [∀ k, Fintype (Θ k)]
    {A : ∀ k, towerBound → Θ k} (hA : ∀ k, MatrixLinearNs1134 (A k)) (h_card_le_hyp_46 : ∀ k, IsConvexMeasureEqPred184 (A k) (Z k)) (p : CoreArithmeticNs226 L) :
    ∑ k, (s k : ℝ) * Real.log (Fintype.card (Θ k)) ≤
      (h.norm_iff_lem p).b (IsMvpolyPolyIdealEqZeroPred12 h.W (fun o k => A k o)) ((h.norm_iff_lem p).nu_2 (coreArithmeticDef_1216 h.W Z s)) := by
  have h_step_hyp_36432 : ∀ k, Loc (A k) := fun k => (hL k).convex_measure_eq_lem_7476 (h_card_le_hyp_46 k)
  have h1 := ArtinGaloisNs3136.convex_measure_le_lem_492 h p (IsMvpolyPolyIdealEqZeroPred12 h.W (fun o k => A k o)) (coreArithmeticDef_1216 h.W Z s)
  have hm : (IsMvpolyPolyIdealEqZeroPred12 h.W (fun o k => A k o)).integrable_integral_eq_of_tendsto_lem = 0 := (h.W.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 (convex_measure_eq_zero_lem_358 h_step_hyp_36432))).1
  rw [combinatorics_graph_eq_lem_3636 h hm, combinatorics_graph_eq_lem_3636 h (artin_galois_eq_zero_lem_788 h Z s hL)] at h1
  exact (log_card_sum_le_lem_60 h Z s IsConvexMeasureExistsPred82 hL hA h_card_le_hyp_46).trans h1

theorem artin_galois_prop_lem_3038 (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 Z) (hL : ∀ k, Loc (Z k)) : ConvexMeasureConeNs14 (coreArithmeticDef_1216 h.W Z s) :=
  ((abs_prop_lem_56 (h := h) (fun o k => Z k o)).core_arithmetic_prop_lem_1546 fun k _ =>
    abs_mem_lem_248 (h := h) (convex_measure_eq_zero_lem_358 hL) (fun _ _ e => congrFun e k) (s k)).1

theorem disjoint_exists_lem_42 (hL : ∀ k, Loc (Z k)) : ConvexMeasureConeNs2 (fun o k => Z k o) (coreArithmeticDef_1216 h.W Z s) :=
  (closed_abs_eq_lem_2 _).1.core_arithmetic_prop_lem_1546 fun k _ => (closed_abs_eq_lem_2 _).1.smul _ _ ((convex_measure_eq_lem_6708 (hL k)).mono fun _ _ e => congrFun e k)

theorem combinatorics_graph_eq_of_disjoint_lem_30 {ι : Type} [DecidableEq ι] (I : ι → Finset CombinatoricsGraphNs16)
    (hd : Pairwise fun a b => Disjoint (I a) (I b)) (t : ι → ℝ≥0) (y : ι → ConvexMeasureNs406 CombinatoricsGraphNs16)
    (hy : ∀ a, (y a).ConvexMeasureNs1992 (I a)) :
    ∀ l : List ι, l.Nodup → ∃ x : ConvexMeasureNs406 CombinatoricsGraphNs16, x.ConvexMeasureNs1992 (l.toFinset.biUnion I) ∧
      h.W.F x = (l.map fun a => t a • h.W.F (y a)).foldr (· ⊞₂ ·) 0 := by
  classical
  intro l hl
  induction l with
  | nil => exact ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, ConvexMeasureNs406.combinatorics_graph_prop_lem_654, h.W.integral_ne_zero_lem_4⟩
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨x, hx, hF⟩ := ih hl'
    have hda : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hd fun e => ha (e ▸ List.mem_toFinset.mp hb)
    obtain ⟨xa, hxa, hFa⟩ : ∃ xa : ConvexMeasureNs406 CombinatoricsGraphNs16, xa.ConvexMeasureNs1992 (I a) ∧ h.W.F xa = t a • h.W.F (y a) := by
      by_cases h0 : t a = 0
      · exact ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, ConvexMeasureNs406.combinatorics_graph_prop_lem_654, by rw [h0, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]; exact h.W.integral_ne_zero_lem_4⟩
      · exact ⟨(y a).tensorLiouvilleDef_6 (t a), (hy a).tensorLiouvilleDef_6 (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h0)),
          h.W.scale (t a) (y a) h0 ⟨I a, hy a⟩⟩
    refine ⟨xa.add x, ?_, ?_⟩
    · rw [List.toFinset_cons, Finset.biUnion_insert]
      exact hxa.add hx hda
    · rw [h.W.add (I a) _ xa x hxa hx hda, hFa, hF]
      rfl

theorem combinatorics_graph_eq_of_zmod_lem_158 (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 Z) (hL : ∀ k, Loc (Z k)) : CoreArithmeticNs3832 h (coreArithmeticDef_1216 h.W Z s) := by
  classical
  obtain ⟨g, I, hd, h_lin_indep_not_hyp⟩ := IsConvexMeasureExistsPred82.disjoint_exists_lem_48
  have hy : ∀ k, (ConvexMeasureNs406.F (Setoid.ker (convex_measure_eq_lem_1760 g (Z k)))).ConvexMeasureNs1992 (I k) :=
    fun k => ConvexMeasureNs406.convex_measure_eq_lem_6660 (convex_measure_iff_lem_274.mp (h_lin_indep_not_hyp k))
  obtain ⟨x, hx, hF⟩ := combinatorics_graph_eq_of_disjoint_lem_30 h I hd s _ hy Finset.univ.toList (Finset.nodup_toList _)
  have hg : g • coreArithmeticDef_1216 h.W Z s = core_arithmetic_prop_lem_1546 Finset.univ fun k => s k • h.W.F (ConvexMeasureNs406.F (Setoid.ker (convex_measure_eq_lem_1760 g (Z k)))) := by
    unfold coreArithmeticDef_1216
    rw [abs_eq_lem_178]
    congr 1
    funext k
    rw [smul_comm g (s k), convex_measure_eq_lem_5350 g (hL k)]
    rfl
  have hP : x.CombinatoricsGraphNs34 := ⟨_, hx⟩
  have hx' : h.W.F x = g • coreArithmeticDef_1216 h.W Z s := by
    rw [hg, hF]
    rfl
  have hr : ConvexMeasureNs1526 (g⁻¹).1 := (g⁻¹).2
  refine ⟨x.move (g⁻¹).1, hP.move hr, ?_⟩
  rw [← h.W.convex_measure_eq_zero_lem_816 (g⁻¹) hP, ← h.W.convex_measure_eq_lem_14, hx', inv_smul_smul]

theorem convex_measure_eq_of_measurable_lem_158 (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 Z) (hL : ∀ k, Loc (Z k)) :
    norm_integral_eq_of_measurable_lem (coreArithmeticDef_1216 h.W Z s) ^ 2 = ∑ k, (s k : ℝ) ^ 2 * H (Z k) := by
  rw [← convex_measure_eq_zero_lem_266, convex_measure_eq_lem_2882 h.W ⟨2, two_ne_zero, by norm_num⟩ IsConvexMeasureExistsPred82 hL s s]
  exact Finset.sum_congr rfl fun k _ => by ring

end AnalyticZeroFree.Field.Quantitative.MatrixLinearNs1402
