module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticEqPart3
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SumLeLog
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEqPart4
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois182
import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart4
import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2
import Proofs.ConvexMeasure.MatrixLinearNs370ResConvexMeasureLe
import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

theorem artin_galois_prop_lem_2476 (hI : IsArtinGaloisEqPred1330 w.toConvexMeasureReductionNs) {Γ h_step_hyp_2262 : Type} [Fintype Γ] [Fintype h_step_hyp_2262] (Θ : CoreArithmeticNs226 L → Type)
    [∀ p, Fintype (Θ p)] [∀ p, Nonempty (Θ p)] (Ps : Finset (CoreArithmeticNs226 L))
    (IsAbelianHeightsLtPred32 : (towerBound → Γ) → w.W.M.F) (h_coeff_hyp_82 : Eqv IsAbelianHeightsLtPred32) (h_ne_zero_hyp_1232 : ∀ X, MatrixLinearNs1134 X → ConvexMeasureConeNs14 (IsAbelianHeightsLtPred32 X))
    {R D ε' ζ δ : ℝ}
    (hy₀ : ∀ X, MatrixLinearNs1134 X → ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ (IsAbelianHeightsLtPred32 X) ≤ ε' ∧ norm_integral_eq_of_measurable_lem (absDef_564 y₀) ≤ δ)
    (hζ : ∀ X, MatrixLinearNs1134 X → norm_integral_eq_of_measurable_lem (IsAbelianHeightsLtPred32 X) ≤ ζ)
    (t : CoreArithmeticNs226 L → (towerBound → Γ × h_step_hyp_2262) → w.W.M.F) (ht : ∀ p, ConvexMeasureStruct116 (t p))
    (htp : ∀ p E, MatrixLinearNs1134 E → CoreArithmeticNs3832 w.toConvexMeasureReductionNs (t p E))
    (r : (p : CoreArithmeticNs226 L) → (towerBound → Θ p) → w.W.M.F) (hr : ∀ p, Eqv (r p))
    (hr0 : ∀ p G, MatrixLinearNs1134 G → ConvexMeasureConeNs14 (r p G)) (γ ϱ : CoreArithmeticNs226 L → ℝ)
    (hγ : ∀ p ∈ Ps, ∀ (X : towerBound → Γ) (Rx : towerBound → h_step_hyp_2262) (G : towerBound → Θ p), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Rx) G) →
      γ p ≤ (w.norm_iff_lem p).b (IsAbelianHeightsLtPred32 X) ((w.norm_iff_lem p).nu_2 (t p (mvpoly_poly_eq_lem_28 X Rx) ⊞₂ r p G)))
    (h_lt_hyp_82 : ∀ p ∈ Ps, ∀ (X : towerBound → Γ) (Rx : towerBound → h_step_hyp_2262) (G : towerBound → Θ p), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Rx) G) →
      norm_integral_eq_of_measurable_lem (t p (mvpoly_poly_eq_lem_28 X Rx) ⊞₂ r p G) ≤ ϱ p ∧ norm_integral_eq_of_measurable_lem (r p G) ≤ ϱ p)
    {N : ℕ} (hN : 1 ≤ N) (CombinatoricsGraphNs270 : Fin N → towerBound → Γ) (h_step_hyp_18274 : Fin N → towerBound → h_step_hyp_2262)
    (hU : MatrixLinearNs1134 fun ω i => (CombinatoricsGraphNs270 i ω, h_step_hyp_18274 i ω))
    (I : Fin N → Finset CombinatoricsGraphNs16) (hIn : ∀ i, DependsOn (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i)) (I i : Set CombinatoricsGraphNs16))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) (ν : w.ConvexMeasureNs)
    (h_lt_hyp_1986 : ∀ p ∈ Ps, ν.n p = (w.norm_iff_lem p).nu_2 (core_arithmetic_prop_lem_1546 Finset.univ fun i => t p (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i)))) :
    ∃ (y : Fin N → w.W.M.F) (x : CoreArithmeticNs226 L → w.W.M.F), (∀ p ∈ Ps, 0 ≤ ϱ p) ∧
      (∀ i, w.IsRat (y i) R D) ∧ (∀ i, norm_integral_eq_of_measurable_lem (absDef_564 (y i)) ≤ δ) ∧
      dist (core_arithmetic_prop_lem_1546 Finset.univ y) (core_arithmetic_prop_lem_1546 Finset.univ fun i => IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) ≤ √N * ε' + N * δ ∧
      norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun i => IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) ≤ √N * ζ ∧ (∀ p, ConvexMeasureConeNs14 (x p)) ∧
      (∀ p ∈ Ps, ∀ i, γ p - ε' * ϱ p ≤ (w.norm_iff_lem p).b (y i) ((w.norm_iff_lem p).nu_2 (x p))) ∧
      (∀ p ∈ Ps, norm_integral_eq_of_measurable_lem (x p) ≤ 3 * N * ϱ p) ∧
      (∀ p ∈ Ps, dist ((w.norm_iff_lem p).nu_2 (x p)) (ν.n p) ≤ ϱ p) := by
  haveI : w.W.IsDense := w.toConvexMeasureReductionNs.artin_galois_eq_lem_1964
  obtain ⟨h_step_hyp_61630, h_finite_hyp_74⟩ := (convex_measure_iff_lem_316 (E := fun i => mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i))).mp hU
  obtain ⟨y, hyR, h_step_hyp_37684, hyp, hyb, hyo⟩ := combinatorics_graph_prop_lem_966 w IsAbelianHeightsLtPred32 h_coeff_hyp_82 h_ne_zero_hyp_1232 hy₀ hN CombinatoricsGraphNs270 h_step_hyp_18274 hU I hIn hId
  classical
  choose G J h_disjoint_hyp_26 h_det_hyp_70 h_mem_hyp_1874 using fun p => disjoint_exists_lem_62 (Θ p) (Finset.univ.biUnion I)
  have h_step_hyp_54284 : ∀ p, DependsOn (G p) (J p : Set CombinatoricsGraphNs16) := fun p => CombinatoricsGraphNs104.card_eq_lem_652 (h_mem_hyp_1874 p)
  have h_step_hyp_51326 : DependsOn (fun ω i => (CombinatoricsGraphNs270 i ω, h_step_hyp_18274 i ω)) ((Finset.univ.biUnion I : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) :=
    fun ω ω' h => funext fun i => hIn i fun n hn =>
      h n (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_coe.mp hn⟩))
  have h_step_hyp_31806 : ∀ p, Indep (G p) fun ω i => (CombinatoricsGraphNs270 i ω, h_step_hyp_18274 i ω) := fun p =>
    convex_measure_prop_of_disjoint_lem_2 (h_step_hyp_54284 p) h_step_hyp_51326 (h_disjoint_hyp_26 p).symm
  have val_fld_4290 : ∀ p i, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i)) (G p)) := fun p i =>
    convex_measure_iff_lem_102.mpr ⟨h_step_hyp_61630 i, h_det_hyp_70 p, ((h_step_hyp_31806 p).symm.mono (fun ω ω' h => by
      have := congrFun h i; exact this) (fun ω ω' h => h))⟩
  have h_lt_hyp_1714 : ∀ p ∈ Ps, 0 ≤ ϱ p := by
    intro p hp
    have i0 : Fin N := ⟨0, hN⟩
    exact le_trans (convex_measure_eq_zero_lem_728 _) (h_lt_hyp_82 p hp (CombinatoricsGraphNs270 i0) (h_step_hyp_18274 i0) (G p) (val_fld_4290 p i0)).2
  have hZT : ∀ α, IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 α) (h_step_hyp_18274 α)) (fun ω i => (CombinatoricsGraphNs270 i ω, h_step_hyp_18274 i ω)) := fun α ω ω' h => congrFun h α
  have h_step_hyp_47444 : ∀ p, Indep (fun ω α => mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 α) (h_step_hyp_18274 α) ω) (G p) := fun p => (h_step_hyp_31806 p).symm
  let K : Fin N → Set w.W.M.F := fun α => {u | ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 α) (h_step_hyp_18274 α)) u ∧ ConvexMeasureConeNs14 u}
  have hK : ∀ α, ConvexMeasureConeNs22 (K α) := fun α =>
    ⟨⟨Chain2.zmod_eventually_lem_12 _, CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_170⟩, fun c u hu => ⟨ConvexMeasureNs506.convex_measure_eq_lem_7566 hu.1 c,
      w.toConvexMeasureReductionNs.convex_measure_prop_lem_88.2.2 c u hu.2⟩, fun u hu v core_arithmetic_eq_lem_15176 => ⟨ConvexMeasureNs506.convex_measure_eq_lem_178 hu.1 core_arithmetic_eq_lem_15176.1,
      w.toConvexMeasureReductionNs.convex_measure_prop_lem_88.2.1 u v hu.2 core_arithmetic_eq_lem_15176.2⟩⟩
  have hKN : ∀ α, ∀ u ∈ K α, ConvexMeasureConeNs14 u ∧ ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 α) (h_step_hyp_18274 α)) u := fun α u hu => ⟨hu.2, hu.1⟩
  have h0K : ∀ α, (0 : w.W.M.F) ∈ K α := fun α => (hK α).zero
  have cardSumDef_10 : ∀ p α, t p (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 α) (h_step_hyp_18274 α)) ∈ K α := fun p α =>
    ⟨(ht p).eqv.polynomial_rings_exists_lem (h_step_hyp_61630 α), (ht p).coreArithmeticDef_824 _ (h_step_hyp_61630 α)⟩
  have h_step_hyp_50392 : ∀ α, IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 α) ∈ K α := fun α =>
    ⟨(h_coeff_hyp_82.polynomial_rings_exists_lem (convex_measure_iff_lem_102.mp (h_step_hyp_61630 α)).1).mono (fun ω ω' h => congrArg Prod.fst h),
      h_ne_zero_hyp_1232 _ (convex_measure_iff_lem_102.mp (h_step_hyp_61630 α)).1⟩
  have h_mem_hyp_1012 : core_arithmetic_prop_lem_1546 (Finset.univ : Finset (Fin N)) (fun _ => (0 : w.W.M.F)) = 0 := ConvexMeasureNs878.convex_measure_eq_zero_lem_176 fun _ _ => rfl
  have h_le_hyp_12014 : ∀ p, ConvexMeasureConeNs2 (G p) (r p (G p)) := fun p => (hr p).polynomial_rings_exists_lem (h_det_hyp_70 p)
  have h_poly_hyp_34 : ∀ p, ConvexMeasureConeNs14 (r p (G p)) := fun p => hr0 p (G p) (h_det_hyp_70 p)
  have h_step_hyp_52886 : ∀ p, ConvexMeasureConeNs2 (G p) (0 : w.W.M.F) := fun p => (closed_abs_eq_lem_2 _).1.zero
  have i0 : Fin N := ⟨0, hN⟩
  have prop_fld_972 : 0 ≤ ζ := le_trans (convex_measure_eq_zero_lem_728 _) (hζ _ (convex_measure_iff_lem_102.mp (h_step_hyp_61630 i0)).1)
  have hb : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun i => IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) ≤ √N * ζ := by
    have h := (sum_eq_lem_2354 h_finite_hyp_74 (ConvexMeasureNs72.convex_measure_eq_lem_6748 (Loc.coreArithmeticDef_34 h_finite_hyp_74.1)) hK hKN (x := fun i => IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i))
      (x' := fun _ => 0) h_step_hyp_50392 h0K (y := 0) (y' := 0) (Chain2.zmod_eventually_lem_12 _) (Chain2.zmod_eventually_lem_12 _)).2.1
    simp only [h_mem_hyp_1012, convex_measure_eq_lem_2852, dist_self] at h
    have hs : ∑ i, dist (IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) 0 ^ 2 ≤ N * ζ ^ 2 := by
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ =>
        pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) (hζ _ (convex_measure_iff_lem_102.mp (h_step_hyp_61630 i)).1) 2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have hsq : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun i => IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) ^ 2 ≤ (√N * ζ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      show dist _ 0 ^ 2 ≤ _
      nlinarith
    exact abs_le_of_sq_le_sq' hsq (by positivity) |>.2
  refine ⟨y, fun p => (core_arithmetic_prop_lem_1546 Finset.univ fun i => t p (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i))) ⊞₂ r p (G p), h_lt_hyp_1714, hyR, hyp, hyb,
    hb, ?_, ?_, ?_, ?_⟩
  · intro p
    exact w.toConvexMeasureReductionNs.convex_measure_prop_lem_88.2.1 _ _ (sum_eq_lem_2354 h_finite_hyp_74 (h_step_hyp_47444 p) hK hKN (x := fun i => t p (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i)))
      (x' := fun _ => 0) (cardSumDef_10 p) h0K (h_le_hyp_12014 p) (h_step_hyp_52886 p)).1 (h_poly_hyp_34 p)
  · intro p hp i
    have h_step_hyp_22812 : (y i).integrable_integral_eq_of_tendsto_lem = 0 := (hyR i).mean
    have h_eq_zero_hyp_28 : (IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)).integrable_integral_eq_of_tendsto_lem = 0 := (h_ne_zero_hyp_1232 _ (convex_measure_iff_lem_102.mp (h_step_hyp_61630 i)).1).integrable_integral_eq_of_tendsto_lem
    have h_eq_zero_hyp_132 : (t p (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i)) ⊞₂ r p (G p)).integrable_integral_eq_of_tendsto_lem = 0 :=
      (w.toConvexMeasureReductionNs.convex_measure_prop_lem_88.2.1 _ _ (cardSumDef_10 p i).2 (h_poly_hyp_34 p)).integrable_integral_eq_of_tendsto_lem
    have hlip := abs_le_lem_404 (w.norm_iff_lem p) h_step_hyp_22812 h_eq_zero_hyp_28 (((w.norm_iff_lem p).abs_eq_zero_lem_218
      (t p (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i)) ⊞₂ r p (G p)) 0).2.1)
    rw [(w.norm_iff_lem p).abs_eq_zero_lem_38, core_arithmetic_eq_zero_lem_808 h_eq_zero_hyp_132] at hlip
    have hn := (h_lt_hyp_82 p hp (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i) (G p) (val_fld_4290 p i)).1
    have hε : 0 ≤ ε' := le_trans dist_nonneg (h_step_hyp_37684 i)
    have hm : dist (y i) (IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) * norm_integral_eq_of_measurable_lem (t p (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i)) ⊞₂ r p (G p)) ≤ ε' * ϱ p :=
      mul_le_mul (h_step_hyp_37684 i) hn (convex_measure_eq_zero_lem_728 _) hε
    have hg := hγ p hp (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i) (G p) (val_fld_4290 p i)
    have h1 : γ p - ε' * ϱ p ≤ (w.norm_iff_lem p).b (y i) ((w.norm_iff_lem p).nu_2 (t p (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i)) ⊞₂ r p (G p))) := by
      have := (abs_le.mp hlip).1
      linarith
    refine h1.trans ?_
    have huf : ∀ j, ConvexMeasureConeNs2 (IsPrimeLePred116 (I j)) (t p (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 j) (h_step_hyp_18274 j))) := fun j =>
      (cardSumDef_10 p j).1.mono (ConvexMeasureNs182.combinatorics_graph_eq_lem_6060 (hIn j))
    have hρ : ConvexMeasureConeNs2 (IsPrimeLePred116 (J p)) (r p (G p)) := (h_le_hyp_12014 p).mono (ConvexMeasureNs182.combinatorics_graph_eq_lem_6060 (h_step_hyp_54284 p))
    have hJI : ∀ j, Disjoint (J p) (I j) := fun j =>
      ((h_disjoint_hyp_26 p).symm).mono_right (Finset.subset_biUnion_of_mem I (Finset.mem_univ j))
    exact disjoint_mem_lem_8 hI p h_step_hyp_22812 (fun j => t p (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 j) (h_step_hyp_18274 j))) I (fun j => htp p _ (h_step_hyp_61630 j)) huf
      (fun j => (cardSumDef_10 p j).2) i (fun j hj => hyo i j (Ne.symm hj) _ (cardSumDef_10 p j).2 (cardSumDef_10 p j).1) (J p) (r p (G p))
      hρ (h_poly_hyp_34 p) Finset.univ.toList (Finset.mem_toList.mpr (Finset.mem_univ i)) (Finset.nodup_toList _)
      (fun j _ => hJI j) ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ b _ hab => hId hab)
  · intro p hp
    have hsum := (sum_eq_lem_2354 h_finite_hyp_74 (h_step_hyp_47444 p) hK hKN (x := fun i => t p (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i))) (x' := fun _ => 0)
      (cardSumDef_10 p) h0K (h_le_hyp_12014 p) (h_step_hyp_52886 p)).2.1
    simp only [h_mem_hyp_1012, convex_measure_eq_lem_2852] at hsum
    have matrix_linear_le_lem_796 : ∀ i, dist (t p (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i))) 0 ^ 2 ≤ ϱ p ^ 2 := by
      intro i
      have hi : Indep (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i)) (G p) := (h_step_hyp_31806 p).symm.mono (hZT i) (fun ω ω' h => h)
      have h_le_hyp_7226 : ConvexMeasureConeNs14 (0 : w.W.M.F) := CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_170
      have h2 := (convex_measure_eq_lem_7626 (x := t p (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i))) (x' := 0)
        (y := r p (G p)) (y' := 0) hi (hKN i _ (cardSumDef_10 p i)).1 h_le_hyp_7226 (by rw [convex_measure_eq_lem_2852]; exact (hKN i _ (cardSumDef_10 p i)).1)
        (cardSumDef_10 p i).1 (closed_abs_eq_lem_2 _).1.zero (h_le_hyp_12014 p) (h_step_hyp_52886 p)).1
      simp only [convex_measure_eq_lem_2852] at h2
      have hn := (h_lt_hyp_82 p hp (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i) (G p) (val_fld_4290 p i)).1
      have hn2 : dist (t p (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i)) ⊞₂ r p (G p)) 0 ^ 2 ≤ ϱ p ^ 2 :=
        pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) hn 2
      nlinarith [sq_nonneg (dist (r p (G p)) 0)]
    have norm_le_lem_480 : dist (r p (G p)) 0 ^ 2 ≤ ϱ p ^ 2 :=
      pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) (h_lt_hyp_82 p hp (CombinatoricsGraphNs270 i0) (h_step_hyp_18274 i0) (G p) (val_fld_4290 p i0)).2 2
    have hs : ∑ i, dist (t p (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i))) 0 ^ 2 ≤ N * ϱ p ^ 2 := by
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ => matrix_linear_le_lem_796 i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hsq : norm_integral_eq_of_measurable_lem ((core_arithmetic_prop_lem_1546 Finset.univ fun i => t p (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i))) ⊞₂ r p (G p)) ^ 2 ≤
        (3 * N * ϱ p) ^ 2 := by
      show dist _ 0 ^ 2 ≤ _
      have e : dist ((core_arithmetic_prop_lem_1546 Finset.univ fun i => t p (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i))) ⊞₂ r p (G p)) 0 ^ 2 =
          ∑ i, dist (t p (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i))) 0 ^ 2 + dist (r p (G p)) 0 ^ 2 := hsum
      have hq : 0 ≤ ϱ p ^ 2 := sq_nonneg _
      have hN2 : (N : ℝ) ≤ N ^ 2 := by nlinarith
      have a1 : (N : ℝ) * ϱ p ^ 2 ≤ N ^ 2 * ϱ p ^ 2 := mul_le_mul_of_nonneg_right hN2 hq
      have a2 : ϱ p ^ 2 ≤ N ^ 2 * ϱ p ^ 2 := by nlinarith
      have a3 : (3 * N * ϱ p) ^ 2 = 9 * (N ^ 2 * ϱ p ^ 2) := by ring
      rw [e, a3]
      nlinarith
    exact abs_le_of_sq_le_sq' hsq (by have := h_lt_hyp_1714 p hp; positivity) |>.2
  · intro p hp
    have h_le_hyp_10528 := (sum_eq_lem_2354 h_finite_hyp_74 (h_step_hyp_47444 p) hK hKN (x := fun i => t p (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i))) (x' := fun _ => 0)
      (cardSumDef_10 p) h0K (h_le_hyp_12014 p) (h_step_hyp_52886 p)).1
    have h_mem_hyp_3206 : ConvexMeasureConeNs2 (fun ω i => (CombinatoricsGraphNs270 i ω, h_step_hyp_18274 i ω)) (core_arithmetic_prop_lem_1546 Finset.univ fun i => t p (mvpoly_poly_eq_lem_28 (CombinatoricsGraphNs270 i) (h_step_hyp_18274 i))) :=
      (closed_abs_eq_lem_2 _).1.core_arithmetic_prop_lem_1546 fun i _ => (cardSumDef_10 p i).1.mono (hZT i)
    have hc := (convex_measure_eq_lem_3186 (h_step_hyp_47444 p) h_le_hyp_10528 h_mem_hyp_3206 (h_le_hyp_12014 p) (h_step_hyp_52886 p)).1
    rw [convex_measure_eq_lem_2852] at hc
    rw [h_lt_hyp_1986 p hp]
    refine le_trans ((w.norm_iff_lem p).abs_eq_zero_lem_218 _ _).1 ?_
    rw [core_arithmetic_eq_zero_lem_808 (w.toConvexMeasureReductionNs.convex_measure_prop_lem_88.2.1 _ _ h_le_hyp_10528 (h_poly_hyp_34 p)).integrable_integral_eq_of_tendsto_lem, core_arithmetic_eq_zero_lem_808 h_le_hyp_10528.integrable_integral_eq_of_tendsto_lem, hc]
    exact (h_lt_hyp_82 p hp (CombinatoricsGraphNs270 i0) (h_step_hyp_18274 i0) (G p) (val_fld_4290 p i0)).2

end AnalyticZeroFree.Field.Quantitative
