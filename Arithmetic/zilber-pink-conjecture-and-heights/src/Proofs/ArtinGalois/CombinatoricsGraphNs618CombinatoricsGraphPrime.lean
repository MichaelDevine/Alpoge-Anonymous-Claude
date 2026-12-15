module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticEqPart3
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618BoxConvexMeasureLe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConeAbs56

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L}

theorem combinatorics_graph_prop_of_prime_lem_8 (hI : IsArtinGaloisEqPred1330 h) (p : CoreArithmeticNs226 L) {σ : Type} [Fintype σ] [DecidableEq σ]
    {Γ₁ Γ₂ h_step_hyp_48056 h_step_hyp_15500 h_step_hyp_51268 h_step_hyp_45954 prop_fld_206 : σ → Type} [∀ α, Fintype (Γ₁ α)] [∀ α, Fintype (Γ₂ α)] [∀ α, Fintype (h_step_hyp_48056 α)]
    [∀ α, Fintype (h_step_hyp_15500 α)] [∀ α, Fintype (h_step_hyp_51268 α)] {Θ : Type} [Fintype Θ]
    (X'' : ∀ α, towerBound → Γ₁ α) (Y₀ : ∀ α, towerBound → Γ₂ α) (X : ∀ α, towerBound → h_step_hyp_48056 α) (Y' : ∀ α, towerBound → h_step_hyp_15500 α)
    (Rx : ∀ α, towerBound → h_step_hyp_51268 α) (C : ∀ α, towerBound → h_step_hyp_45954 α) (MvpolyPolyStruct214 : ∀ α, towerBound → prop_fld_206 α) (G : towerBound → Θ)
    (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω α => ((X'' α ω, Y₀ α ω), Rx α ω)) G))
    (hC : ∀ α, IsConvexMeasureEqPred184 (C α) (mvpoly_poly_eq_lem_28 (X'' α) (Y₀ α))) (h_step_hyp_44032 : ∀ α, Indep (C α) (X'' α))
    (hXY : ∀ α, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (X α) (Y' α))) (h_step_hyp_13808 : ∀ α, IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (X α) (Y' α)) (mvpoly_poly_eq_lem_28 (X'' α) (Y₀ α)))
    (h_step_hyp_12896 : ∀ α, IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (X'' α) (Y₀ α)) (mvpoly_poly_eq_lem_28 (X α) (Y' α))) (h_le_hyp_11556 : ∀ α, IsConvexMeasureEqPred184 (MvpolyPolyStruct214 α) (X α))
    {φ : ℝ} (hφ : ∀ α, dist (IsMvpolyPolyIdealEqZeroPred12 h.W (mvpoly_poly_eq_lem_28 (X'' α) (C α))) (IsMvpolyPolyIdealEqZeroPred12 h.W (mvpoly_poly_eq_lem_28 (MvpolyPolyStruct214 α) (Y' α))) ≤ φ)
    {y : h.W.M.F} (hy0 : ConvexMeasureConeNs14 y) (hy : ConvexMeasureConeNs2 (fun ω α => X α ω) y) {o : ℝ} (h_le_hyp_1724 : 0 ≤ o)
    (ho : ∀ α, -o ≤ tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 h.W (C α))) {r : h.W.M.F} (hr0 : ConvexMeasureConeNs14 r) (hr : ConvexMeasureConeNs2 G r)
    (s : σ → ℝ≥0) {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) :
    (h.norm_iff_lem p).b y ((h.norm_iff_lem p).nu_2 (coreArithmeticDef_1216 h.W X'' s ⊞₂ r)) - Fintype.card σ * s₀ * o -
        norm_integral_eq_of_measurable_lem y * (Fintype.card σ * s₀ * φ) ≤
      (h.norm_iff_lem p).b y ((h.norm_iff_lem p).nu_2 (coreArithmeticDef_1216 h.W (fun α => mvpoly_poly_eq_lem_28 (MvpolyPolyStruct214 α) (Rx α)) s ⊞₂ r)) := by
  haveI : h.W.IsDense := h.toExt.artin_galois_eq_lem_1964
  set T : ∀ α, towerBound → (Γ₁ α × Γ₂ α) × h_step_hyp_51268 α := fun α => mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (X'' α) (Y₀ α)) (Rx α) with h_step_hyp_60652
  have hU' : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω α => T α ω) G) := hU
  obtain ⟨h_step_hyp_98, -, h_step_hyp_47444⟩ := convex_measure_iff_lem_102.1 hU'
  obtain ⟨h_step_hyp_23524, h_mem_hyp_3206⟩ := convex_measure_iff_lem_316.1 h_step_hyp_98
  have h_step_hyp_26658 := combinatorics_graph_le_lem_1764 hU'
  have h_step_hyp_26054 : ∀ α, Indep (mvpoly_poly_eq_lem_28 (X'' α) (Y₀ α)) (Rx α) := fun α => (convex_measure_iff_lem_102.1 (h_step_hyp_23524 α)).2.2
  have mvpolyPolyProdDef_12 : ∀ α, IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (X'' α) (Y₀ α)) (T α) := fun α => CombinatoricsGraphNs104.convex_measure_eq_lem_7102 _ _
  have h_step_hyp_9874 : ∀ α, IsConvexMeasureEqPred184 (Rx α) (T α) := fun α => CombinatoricsGraphNs104.inj_eq_lem_156 _ _
  have h_step_hyp_42554 : ∀ α, IsConvexMeasureEqPred184 (X'' α) (T α) := fun α => convex_measure_eq_lem_1398 (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 _ _) (mvpolyPolyProdDef_12 α)
  have polynomial_rings_eq_lem_3538 : ∀ α, IsConvexMeasureEqPred184 (C α) (T α) := fun α => convex_measure_eq_lem_1398 (hC α) (mvpolyPolyProdDef_12 α)
  have h_step_hyp_55842 : ∀ α, IsConvexMeasureEqPred184 (X α) (mvpoly_poly_eq_lem_28 (X'' α) (Y₀ α)) :=
    fun α => convex_measure_eq_lem_1398 (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 _ _) (h_step_hyp_13808 α)
  have h_step_hyp_15292 : ∀ α, IsConvexMeasureEqPred184 (Y' α) (mvpoly_poly_eq_lem_28 (X'' α) (Y₀ α)) :=
    fun α => convex_measure_eq_lem_1398 (CombinatoricsGraphNs104.inj_eq_lem_156 _ _) (h_step_hyp_13808 α)
  have combinatorics_graph_mem_lem_228 : ∀ α, IsConvexMeasureEqPred184 (X α) (T α) := fun α => convex_measure_eq_lem_1398 (h_step_hyp_55842 α) (mvpolyPolyProdDef_12 α)
  have h_step_hyp_14456 : ∀ α, IsConvexMeasureEqPred184 (Y' α) (T α) := fun α => convex_measure_eq_lem_1398 (h_step_hyp_15292 α) (mvpolyPolyProdDef_12 α)
  have h_step_hyp_23136 : ∀ α, IsConvexMeasureEqPred184 (MvpolyPolyStruct214 α) (T α) := fun α => convex_measure_eq_lem_1398 (h_le_hyp_11556 α) (combinatorics_graph_mem_lem_228 α)
  have h_step_hyp_53134 : ∀ α, IsConvexMeasureEqPred184 (MvpolyPolyStruct214 α) (mvpoly_poly_eq_lem_28 (X'' α) (Y₀ α)) := fun α => convex_measure_eq_lem_1398 (h_le_hyp_11556 α) (h_step_hyp_55842 α)
  have hL : ∀ α, Loc (T α) := fun α => (h_step_hyp_23524 α).1
  have i₁ : ∀ α, Indep (C α) (mvpoly_poly_eq_lem_28 (X'' α) (mvpoly_poly_eq_lem_28 (fun ω (β : {β // β ≠ α}) => T β ω) G)) := fun α =>
    core_arithmetic_prop_lem_1422 (h_step_hyp_44032 α) ((h_step_hyp_26658 α).mono (core_arithmetic_eq_lem_21136 (polynomial_rings_eq_lem_3538 α) (h_step_hyp_42554 α)) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _))
  have h_step_hyp_10006 : ∀ α, Indep (X α) (Y' α) := fun α => (convex_measure_iff_lem_102.1 (hXY α)).2.2
  have i₃ : ∀ α, Indep (Y' α) (mvpoly_poly_eq_lem_28 (X α) (mvpoly_poly_eq_lem_28 (fun ω (β : {β // β ≠ α}) => T β ω) G)) := fun α =>
    core_arithmetic_prop_lem_1422 (h_step_hyp_10006 α).symm ((h_step_hyp_26658 α).mono (core_arithmetic_eq_lem_21136 (h_step_hyp_14456 α) (combinatorics_graph_mem_lem_228 α)) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _))
  have i₄ : ∀ α, Indep (Rx α)
      (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (X'' α) (Y₀ α)) (mvpoly_poly_eq_lem_28 (fun ω (β : {β // β ≠ α}) => T β ω) G)) := fun α =>
    core_arithmetic_prop_lem_1422 (h_step_hyp_26054 α).symm ((h_step_hyp_26658 α).mono (core_arithmetic_eq_lem_21136 (h_step_hyp_9874 α) (mvpolyPolyProdDef_12 α)) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _))

  set a : σ → h.W.M.F := fun α => s α • IsMvpolyPolyIdealEqZeroPred12 h.W (X'' α)
  set v : σ → h.W.M.F := fun α => s α • IsMvpolyPolyIdealEqZeroPred12 h.W (MvpolyPolyStruct214 α)
  have ha : ∀ α, a α ∈ {z : h.W.M.F | ConvexMeasureConeNs14 z ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T α) z} :=
    fun α => AnalyticZeroFree.Field.Quantitative.abs_mem_lem_248 (hL α) (h_step_hyp_42554 α) (s α)
  have core_arithmetic_eq_lem_15176 : ∀ α, v α ∈ {z : h.W.M.F | ConvexMeasureConeNs14 z ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T α) z} :=
    fun α => AnalyticZeroFree.Field.Quantitative.abs_mem_lem_248 (hL α) (h_step_hyp_23136 α) (s α)
  have h_subset_hyp_164 : ∀ α, MatrixLinearNs370.ConvexMeasureConeNs2 (X'' α) (a α) :=
    fun α => (closed_abs_eq_lem_2 _).1.smul _ _ (convex_measure_eq_lem_6708 ((hL α).convex_measure_eq_lem_7476 (h_step_hyp_42554 α)))
  have h_le_hyp_15368 : ∀ α, MatrixLinearNs370.ConvexMeasureConeNs2 (X α) (v α) :=
    fun α => ((closed_abs_eq_lem_2 _).1.smul _ _ (convex_measure_eq_lem_6708 ((hL α).convex_measure_eq_lem_7476 (h_step_hyp_23136 α)))).mono (h_le_hyp_11556 α)
  have h_step_hyp_46874 : ∀ α, MatrixLinearNs370.ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (X'' α) (Y₀ α)) (v α) :=
    fun α => ((closed_abs_eq_lem_2 _).1.smul _ _ (convex_measure_eq_lem_6708 ((hL α).convex_measure_eq_lem_7476 (h_step_hyp_23136 α)))).mono (h_step_hyp_53134 α)
  set ψ : (σ → h.W.M.F) → ℝ := fun x => (h.norm_iff_lem p).b y ((h.norm_iff_lem p).nu_2 (core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ r)) with hψ
  have s₁ := AnalyticZeroFree.Field.Quantitative.artin_galois_prop_of_abs_lem_6 hI p h_mem_hyp_3206 h_step_hyp_47444 hr hr0 hy0 ha h_subset_hyp_164 i₁ polynomial_rings_eq_lem_3538 s
  have h_eq_hyp_4934 : -(Fintype.card σ * s₀ * o) ≤ ∑ α, (s α : ℝ) * tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 h.W (C α)) := by
    have h : ∀ α ∈ Finset.univ, -((s₀ : ℝ) * o) ≤ (s α : ℝ) * tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 h.W (C α)) := by
      intro α _
      have h₁ : (s α : ℝ) ≤ s₀ := hs α
      have h₂ : (0 : ℝ) ≤ s α := (s α).2
      nlinarith [ho α]
    have := Finset.sum_le_sum h
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  set ac : σ → h.W.M.F := fun α => a α ⊞₂ s α • IsMvpolyPolyIdealEqZeroPred12 h.W (C α)
  set e : σ → h.W.M.F := fun α => v α ⊞₂ s α • IsMvpolyPolyIdealEqZeroPred12 h.W (Y' α)
  have hac : ∀ α, ac α = s α • IsMvpolyPolyIdealEqZeroPred12 h.W (mvpoly_poly_eq_lem_28 (X'' α) (C α)) := fun α => by
    simp only [ac, a]
    rw [(convex_measure_eq_zero_lem_1022 (h_step_hyp_44032 α).symm).1, convex_measure_eq_lem_5054]
  have he : ∀ α, e α = s α • IsMvpolyPolyIdealEqZeroPred12 h.W (mvpoly_poly_eq_lem_28 (MvpolyPolyStruct214 α) (Y' α)) := fun α => by
    simp only [e, v]
    rw [(convex_measure_eq_zero_lem_1022 ((h_step_hyp_10006 α).mono (h_le_hyp_11556 α) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _))).1, convex_measure_eq_lem_5054]
  have hK : ∀ α, ConvexMeasureConeNs22 {z : h.W.M.F | ConvexMeasureConeNs14 z ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T α) z} := fun α => AnalyticZeroFree.Field.Quantitative.abs_prop_lem_56 _
  have h_mem_hyp_166 : ∀ α, ac α ∈ {z : h.W.M.F | ConvexMeasureConeNs14 z ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T α) z} :=
    fun α => (hK α).box _ (ha α) _ (AnalyticZeroFree.Field.Quantitative.abs_mem_lem_248 (hL α) (polynomial_rings_eq_lem_3538 α) (s α))
  have hem : ∀ α, e α ∈ {z : h.W.M.F | ConvexMeasureConeNs14 z ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T α) z} :=
    fun α => (hK α).box _ (core_arithmetic_eq_lem_15176 α) _ (AnalyticZeroFree.Field.Quantitative.abs_mem_lem_248 (hL α) (h_step_hyp_14456 α) (s α))
  have h_step_hyp_14680 : ∀ x : σ → h.W.M.F, (∀ α, x α ∈ {z : h.W.M.F | ConvexMeasureConeNs14 z ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (T α) z}) →
      (core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ r).integrable_integral_eq_of_tendsto_lem = 0 := fun x hx => by
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, ((AnalyticZeroFree.Field.Quantitative.abs_prop_lem_56 (h := h) (fun ω α => T α ω)).core_arithmetic_prop_lem_1546 (fun β _ =>
      ⟨(hx β).1, (hx β).2.mono fun ω ω' hω => congrFun hω β⟩)).1.integrable_integral_eq_of_tendsto_lem, hr0.integrable_integral_eq_of_tendsto_lem, add_zero]
  have hdist : dist (core_arithmetic_prop_lem_1546 Finset.univ ac ⊞₂ r) (core_arithmetic_prop_lem_1546 Finset.univ e ⊞₂ r) ≤ Fintype.card σ * s₀ * φ := by
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (sum_le_lem_206 _ _ _).trans ?_
    have h : ∀ α ∈ Finset.univ, dist (ac α) (e α) ≤ (s₀ : ℝ) * φ := by
      intro α _
      rw [hac, he, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
      have h₀ := dist_nonneg.trans (hφ α)
      exact mul_le_mul (hs α) (hφ α) dist_nonneg s₀.2
    refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have s₂ := abs_le_lem_1186 (h.norm_iff_lem p) hy0.integrable_integral_eq_of_tendsto_lem hy0.integrable_integral_eq_of_tendsto_lem (h_step_hyp_14680 ac h_mem_hyp_166) (h_step_hyp_14680 e hem)
  rw [dist_self, zero_mul, add_zero] at s₂
  have hny : 0 ≤ norm_integral_eq_of_measurable_lem y := dist_nonneg
  have s₂' : ψ ac - norm_integral_eq_of_measurable_lem y * (Fintype.card σ * s₀ * φ) ≤ ψ e := by
    have := (abs_le.1 s₂).2
    nlinarith [mul_le_mul_of_nonneg_left hdist hny]
  have s₃ := AnalyticZeroFree.Field.Quantitative.artin_galois_prop_of_abs_lem_14 hI p h_mem_hyp_3206 h_step_hyp_47444 hr hr0 hy0 core_arithmetic_eq_lem_15176 h_le_hyp_15368 (fun α => CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (hXY α)) i₃ h_step_hyp_14456
    (fun α => AnalyticZeroFree.Field.Quantitative.zmod_eq_lem_544 hy combinatorics_graph_mem_lem_228 α (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)) s
  have s₄ := AnalyticZeroFree.Field.Quantitative.artin_galois_prop_of_abs_lem_6 hI p h_mem_hyp_3206 h_step_hyp_47444 hr hr0 hy0 core_arithmetic_eq_lem_15176 h_step_hyp_46874 i₄ h_step_hyp_9874 s
  have h_sum_hyp_96 : ∑ α, (s α : ℝ) * tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 h.W (Rx α)) = 0 := by
    refine Finset.sum_eq_zero fun α _ => ?_
    have hfr := AnalyticZeroFree.Field.Quantitative.zmod_eq_lem_544 (h := h) (G := G) hy combinatorics_graph_mem_lem_228 α (h_step_hyp_55842 α)
    have hip := convex_measure_eq_zero_lem_106 (W := h.W) (i₄ α).symm hfr
    rw [hip.2, mul_zero]
  have IsTensorLiouvillePropPred10 : (fun α => v α ⊞₂ s α • IsMvpolyPolyIdealEqZeroPred12 h.W (Rx α)) =
      fun α => s α • IsMvpolyPolyIdealEqZeroPred12 h.W (mvpoly_poly_eq_lem_28 (MvpolyPolyStruct214 α) (Rx α)) := funext fun α => by
    simp only [v]
    rw [(convex_measure_eq_zero_lem_1022 ((h_step_hyp_26054 α).mono (h_step_hyp_53134 α) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _))).1, convex_measure_eq_lem_5054]
  rw [IsTensorLiouvillePropPred10, h_sum_hyp_96, add_zero] at s₄
  have h_step_hyp_49962 : coreArithmeticDef_1216 h.W X'' s = core_arithmetic_prop_lem_1546 Finset.univ a := rfl
  have h_step_hyp_41808 : coreArithmeticDef_1216 h.W (fun α => mvpoly_poly_eq_lem_28 (MvpolyPolyStruct214 α) (Rx α)) s =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => s α • IsMvpolyPolyIdealEqZeroPred12 h.W (mvpoly_poly_eq_lem_28 (MvpolyPolyStruct214 α) (Rx α)) := rfl
  rw [h_step_hyp_49962, h_step_hyp_41808]
  change ψ a - _ - _ ≤ ψ (fun α => s α • IsMvpolyPolyIdealEqZeroPred12 h.W (mvpoly_poly_eq_lem_28 (MvpolyPolyStruct214 α) (Rx α)))
  have s₁' : ψ a + ∑ α, (s α : ℝ) * tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 h.W (C α)) ≤ ψ ac := s₁
  have h_le_hyp_9844 : ψ e ≤ ψ v := s₃
  linarith

end AnalyticZeroFree.Field.Quantitative
