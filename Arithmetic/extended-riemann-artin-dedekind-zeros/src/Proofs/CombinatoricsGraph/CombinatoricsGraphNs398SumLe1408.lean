module

public import Proofs.CoreArithmetic.CoreArithmeticNs3632GenCoreArithmetic936
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEqPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart26
public import Proofs.ConvexMeasure.MatrixLinearNs370FramesSurjectivePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasure1572
public import Proofs.CoreArithmetic.CoreArithmeticBlocksNsBlocksAbsZmod36
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeConvexMeasureEq
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart17
public import Proofs.CoreArithmetic.ConvexMeasureNs1320MvpolyPoly60
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeAbsZmodStruct
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEqPart2

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3632.CombinatoricsGraphNs398

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs810 ArtinDedekindLSeries.CoreArithmeticBlocksNs

theorem sum_le_lem_1408 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {ι : Type} (s : Finset ι) (u u' : ι → w.A.M.F) :
    dist (core_arithmetic_prop_lem_1546 s u) (core_arithmetic_prop_lem_1546 s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add le_rfl ih)

theorem combinatorics_graph_eq_lem_1948 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Pl h_step_hyp_49496 : Type} [Fintype Pl] [Fintype h_step_hyp_49496] {K : Set w.A.M.F}
    (hK : CoreArithmeticNs488 K) (x : Pl → w.A.M.F) (y : h_step_hyp_49496 → w.A.M.F) (hx : ∀ π, x π ∈ K) (hy : ∀ i, y i ∈ K) :
    core_arithmetic_prop_lem_1546 Finset.univ (Sum.elim x y) = core_arithmetic_prop_lem_1546 Finset.univ x ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ y := by
  have hxK : core_arithmetic_prop_lem_1546 Finset.univ x ∈ K := AnalyticZeroFree.core_arithmetic_mem_lem_690 hK _ fun π _ => hx π
  have h_step_hyp_17542 : core_arithmetic_prop_lem_1546 Finset.univ y ∈ K := AnalyticZeroFree.core_arithmetic_mem_lem_690 hK _ fun i _ => hy i
  have h2 := core_arithmetic_eq_lem_11726 ![core_arithmetic_prop_lem_1546 Finset.univ x, core_arithmetic_prop_lem_1546 Finset.univ y]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h2
  rw [← h2]
  refine hK.core_arithmetic_eq_of_sum_lem_12 (fun β _ => ?_) (fun k _ => ?_) fun z hz => ?_
  · rcases β with π | i
    · exact hx π
    · exact hy i
  · fin_cases k
    · exact hxK
    · exact h_step_hyp_17542
  · rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [CombinatoricsGraphVarNs.sum_mem_lem_1902 hK hz fun π _ => hx π, CombinatoricsGraphVarNs.sum_mem_lem_1902 hK hz fun i _ => hy i]

def IsZmodEqPred14 {σ Pl h_step_hyp_49496 : Type} (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) : Pl ⊕ h_step_hyp_49496 → σ :=
  Sum.elim (fun π => e.up π) (fun i => e (Sum.inr i))

theorem combinatorics_graph_prop_of_zmod_lem_32 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype h_step_hyp_49496] {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)]
    (h_le_hyp_7376 : e.MatrixLinearNs364 a Q) (J' : ∀ α, ConvexMeasureNs1988 w (ZMod (e.matrix_linear_prop_lem_860 a Q α))) (h_step_hyp_48312 : ∀ π, ConvexMeasureNs1988 w (ZMod (Q (e.lo π))))
    {e₁ : ℝ} (he₁ : 0 ≤ e₁)
    (h : ∀ X : towerBound → Box (e.matrix_linear_prop_lem_860 a Q), MatrixLinearNs1134 X → ∀ π,
      dist (((J' (e.up π)).Y (fun o => X o (e.up π)) ⊞₂ (h_step_hyp_48312 π).Y (fun o => zmodDef_90 e a π (X o))) ⊞₂
          IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => X o (e.up π)))
        (((J' (e.up π)).Y (fun o => X o (e.up π)) ⊞₂ (J' (e.lo π)).Y (fun o => X o (e.lo π))) ⊞₂
          IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => X o (e.up π))) ≤ e₁) :
    MatrixLinearExpansionNs (convex_measure_prop_lem_130 1 e.convexMeasureDef_64 (zmodDef_262 e h_le_hyp_7376 J' h_step_hyp_48312)) (convex_measure_prop_lem_130 1 e.convexMeasureDef_64 (ConvexMeasureNs1988.coreArithmeticDef_34 J')) (Fintype.card Pl * e₁) := by
  classical
  intro X hX
  have hU := (convex_measure_iff_lem_316 (E := fun α o => X o α)).mp hX
  have h_card_eq_hyp_30 : ∀ α, MatrixLinearNs1134 fun o => X o α := hU.1
  have hG : MatrixLinearNs1134 fun o => combinatorics_graph_eq_lem_20 e (e.matrix_linear_prop_lem_860 a Q) (X o) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX (IsCoreArithmeticPropPred4 e (e.matrix_linear_prop_lem_860 a Q))
  have hB := (convex_measure_iff_lem_316 (E := fun β o => combinatorics_graph_eq_lem_20 e (e.matrix_linear_prop_lem_860 a Q) (X o) β)).mp hG
  set Z : ∀ β, towerBound → WittSubspaceNs122 e (e.matrix_linear_prop_lem_860 a Q) β := fun β o => combinatorics_graph_eq_lem_20 e (e.matrix_linear_prop_lem_860 a Q) (X o) β with h_step_hyp_32496
  have h_step_hyp_47868 : CombinatoricsGraphNs454 Z := hB.2
  have h_step_hyp_62884 : ∀ π, IsConvexMeasureEqPred184 (fun o => X o (e.up π)) (Z (.inl π)) := fun π ω ω' hω =>
    congrFun hω (Sum.inl ((), 0))
  have h_step_hyp_25624 : ∀ π, IsConvexMeasureEqPred184 (fun o => X o (e.lo π)) (Z (.inl π)) := fun π ω ω' hω =>
    congrFun hω (Sum.inl ((), 1))
  have h_step_hyp_23398 : ∀ π, IsConvexMeasureEqPred184 (fun o => zmodDef_90 e a π (X o)) (Z (.inl π)) := fun π ω ω' hω => by
    have h1 : X ω (e.up π) = X ω' (e.up π) := h_step_hyp_62884 π ω ω' hω
    have h2 : X ω (e.lo π) = X ω' (e.lo π) := h_step_hyp_25624 π ω ω' hω
    simp only [zmodDef_90, CombinatoricsGraphPairNs.convexMeasureDef_160, h1, h2]
  have fId : ∀ i, IsConvexMeasureEqPred184 (fun o => X o (e (Sum.inr i))) (Z (.inr i)) := fun i ω ω' hω => hω
  set u : σ → w.A.M.F := fun α => (J' α).Y fun o => X o α with h_step_hyp_42056
  set matrixLinearDef_486 : Pl → w.A.M.F := fun π => (h_step_hyp_48312 π).Y fun o => zmodDef_90 e a π (X o) with h_step_hyp_37668
  have h_step_hyp_11858 : ∀ α, ConvexMeasureConeNs2 (fun o => X o α) (u α) := fun α => (J' α).fix _ (h_card_eq_hyp_30 α)
  have hum : ∀ α, (u α).integrable_integral_eq_of_tendsto_lem = 0 := fun α => (J' α).mean _ (h_card_eq_hyp_30 α)
  have h_step_hyp_52902 : ∀ π, MatrixLinearNs1134 fun o => zmodDef_90 e a π (X o) := fun π =>
    convex_measure_eq_lem_5558 (core_arithmetic_prop_lem_2238 e h_le_hyp_7376 π) X hX
  have h_step_hyp_35122 : ∀ π, ConvexMeasureConeNs2 (fun o => zmodDef_90 e a π (X o)) (matrixLinearDef_486 π) := fun π => (h_step_hyp_48312 π).fix _ (h_step_hyp_52902 π)
  set fr : Pl ⊕ h_step_hyp_49496 → w.A.M.F := Sum.elim (fun π => u (e.up π) ⊞₂ matrixLinearDef_486 π) (fun i => u (e (Sum.inr i)))
    with h_step_hyp_28906
  set pr : Pl ⊕ h_step_hyp_49496 → w.A.M.F := Sum.elim (fun π => u (e.up π) ⊞₂ u (e.lo π)) (fun i => u (e (Sum.inr i)))
    with h_step_hyp_22686
  have hfr : ∀ β, (fr β).integrable_integral_eq_of_tendsto_lem = 0 ∧ ConvexMeasureConeNs2 (Z β) (fr β) := by
    rintro (π | i)
    · exact ⟨(add (tensorLiouvilleDef_10 (proj (e.up π)) (core_arithmetic_prop_lem_1512 _) (J' (e.up π)))
          (tensorLiouvilleDef_10 (zmodDef_90 e a π) (core_arithmetic_prop_lem_2238 e h_le_hyp_7376 π) (h_step_hyp_48312 π))).mean X hX,
        (closed_abs_eq_lem_2 _).1.box _ ((h_step_hyp_11858 _).mono (h_step_hyp_62884 π)) _ ((h_step_hyp_35122 π).mono (h_step_hyp_23398 π))⟩
    · exact ⟨hum _, (h_step_hyp_11858 _).mono (fId i)⟩
  have hpr : ∀ β, (pr β).integrable_integral_eq_of_tendsto_lem = 0 ∧ ConvexMeasureConeNs2 (Z β) (pr β) := by
    rintro (π | i)
    · exact ⟨(add (tensorLiouvilleDef_10 (proj (e.up π)) (core_arithmetic_prop_lem_1512 _) (J' (e.up π)))
          (tensorLiouvilleDef_10 (proj (e.lo π)) (core_arithmetic_prop_lem_1512 _) (J' (e.lo π)))).mean X hX,
        (closed_abs_eq_lem_2 _).1.box _ ((h_step_hyp_11858 _).mono (h_step_hyp_62884 π)) _ ((h_step_hyp_11858 _).mono (h_step_hyp_25624 π))⟩
    · exact ⟨hum _, (h_step_hyp_11858 _).mono (fId i)⟩
  have h_not_hyp_166 : ∀ π, ¬ e.IsCoreArithmeticExistsPred238 (e.up π) := by
    rintro π ⟨π', hπ'⟩
    simp [CombinatoricsGraphPairNs.lo, CombinatoricsGraphPairNs.up] at hπ'
  have h_not_hyp_168 : ∀ i, ¬ e.IsCoreArithmeticExistsPred238 (e (Sum.inr i)) := by
    rintro i ⟨π', hπ'⟩
    simp [CombinatoricsGraphPairNs.lo] at hπ'
  have h_lt_hyp_576 : ∀ π, e.IsCoreArithmeticExistsPred238 (e.lo π) := fun π => ⟨π, rfl⟩
  set V : ∀ β, towerBound → ZMod (e.matrix_linear_prop_lem_860 a Q (IsZmodEqPred14 e β)) := fun β o => X o (IsZmodEqPred14 e β) with h_step_hyp_56340
  have h_step_hyp_29060 : ∀ β, Loc (V β) := fun β => hU.2.1 (IsZmodEqPred14 e β)
  have h_step_hyp_4658 : ∀ β, IsConvexMeasureEqPred184 (V β) (Z β) := by
    rintro (π | i)
    · exact h_step_hyp_62884 π
    · exact fId i
  have h_step_hyp_58730 : CombinatoricsGraphNs454 V := CombinatoricsGraphNs454.combinatorics_graph_prop_lem_496 h_step_hyp_47868 h_step_hyp_4658
  set IsCoreArithmeticExistsPred90 : Pl ⊕ h_step_hyp_49496 → w.A.M.F := fun β => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (V β) with h_step_hyp_60660
  have h_step_hyp_10432 : ∀ β, (IsCoreArithmeticExistsPred90 β).integrable_integral_eq_of_tendsto_lem = 0 ∧ ConvexMeasureConeNs2 (Z β) (IsCoreArithmeticExistsPred90 β) := fun β =>
    ⟨combinatorics_graph_eq_zero_lem_344 w.A.toConvexMeasureNs210 (h_step_hyp_29060 β), (convex_measure_eq_lem_6708 (h_step_hyp_29060 β)).mono (h_step_hyp_4658 β)⟩
  have val_fld_1424 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => e.convexMeasureDef_64 (X o)) = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o β => V β o) := by
    refine ConvexMeasureNs1320.core_arithmetic_eq_lem_4158 (fun ω ω' hω => ?_) (fun ω ω' hω => ?_)
    · funext α
      obtain ⟨x, rfl⟩ := e.surjective α
      rcases x with ⟨π, k⟩ | i
      · obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
        · show e.convexMeasureDef_64 (X ω) (e.up π) = e.convexMeasureDef_64 (X ω') (e.up π)
          simp only [CombinatoricsGraphPairNs.convexMeasureDef_64, if_neg (h_not_hyp_166 π)]
          exact congrFun hω (Sum.inl π)
        · show e.convexMeasureDef_64 (X ω) (e.lo π) = e.convexMeasureDef_64 (X ω') (e.lo π)
          simp only [CombinatoricsGraphPairNs.convexMeasureDef_64, if_pos (h_lt_hyp_576 π)]
      · show e.convexMeasureDef_64 (X ω) (e (Sum.inr i)) = e.convexMeasureDef_64 (X ω') (e (Sum.inr i))
        simp only [CombinatoricsGraphPairNs.convexMeasureDef_64, if_neg (h_not_hyp_168 i)]
        exact congrFun hω (Sum.inr i)
    · funext β
      rcases β with π | i
      · show X ω (e.up π) = X ω' (e.up π)
        have h1 := congrFun hω (e.up π)
        simp only [CombinatoricsGraphPairNs.convexMeasureDef_64, if_neg (h_not_hyp_166 π)] at h1
        exact h1
      · show X ω (e (Sum.inr i)) = X ω' (e (Sum.inr i))
        have h1 := congrFun hω (e (Sum.inr i))
        simp only [CombinatoricsGraphPairNs.convexMeasureDef_64, if_neg (h_not_hyp_168 i)] at h1
        exact h1
  have val_fld_2760 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o β => V β o) = core_arithmetic_prop_lem_1546 Finset.univ IsCoreArithmeticExistsPred90 := (artin_galois_eq_lem_10080 w.A h_step_hyp_58730 h_step_hyp_29060).symm
  have hframe : (zmodDef_262 e h_le_hyp_7376 J' h_step_hyp_48312).Y X = core_arithmetic_prop_lem_1546 Finset.univ fr := by
    obtain ⟨K, hK, hmem, -⟩ := convex_measure_mem_lem_294 h_step_hyp_47868 (x := fr) fun β => ⟨convex_measure_eq_lem_3976 (hfr β).1, (hfr β).2⟩
    rw [h_step_hyp_28906, combinatorics_graph_eq_lem_1948 hK (fun π => u (e.up π) ⊞₂ matrixLinearDef_486 π) (fun i => u (e (Sum.inr i)))
      (fun π => hmem (.inl π)) (fun i => hmem (.inr i))]
    show (sum_le_of_fin_place_lem_28 _).Y X ⊞₂ (sum_le_of_fin_place_lem_28 _).Y X = _
    rw [convex_measure_eq_lem_936, convex_measure_eq_lem_936]
    rfl
  have mvpoly_poly_tot_deg_le_lem_206 : (ConvexMeasureNs1988.coreArithmeticDef_34 J').Y X = core_arithmetic_prop_lem_1546 Finset.univ pr := by
    obtain ⟨K, hK, hmem, -⟩ := convex_measure_mem_lem_294 hU.2 (x := u) fun α => ⟨convex_measure_eq_lem_3976 (hum α), h_step_hyp_11858 α⟩
    show core_arithmetic_prop_lem_1546 Finset.univ u = _
    refine hK.core_arithmetic_eq_of_sum_lem_12 (fun α _ => hmem α) ?_ fun z hz => ?_
    · rintro (π | i) _
      · show u (e.up π) ⊞₂ u (e.lo π) ∈ K
        exact hK.box _ (hmem _) _ (hmem _)
      · exact hmem _
    · rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun π _ => ?_) (Finset.sum_congr rfl fun i _ => rfl)
      rw [Fin.sum_univ_two]
      exact (hK.add _ (hmem _) _ (hmem _) _ hz).symm
  have r1 := (IsMvpolyPolyEqPred34 h_step_hyp_47868 hfr h_step_hyp_10432).1
  have r2 := (IsMvpolyPolyEqPred34 h_step_hyp_47868 hpr h_step_hyp_10432).1
  show dist ((zmodDef_262 e h_le_hyp_7376 J' h_step_hyp_48312).Y X ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => e.convexMeasureDef_64 (X o)))
      ((ConvexMeasureNs1988.coreArithmeticDef_34 J').Y X ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => e.convexMeasureDef_64 (X o))) ≤ _
  rw [one_smul, val_fld_1424, val_fld_2760, hframe, mvpoly_poly_tot_deg_le_lem_206, r1, r2]
  refine (sum_le_lem_1408 _ _ _).trans ?_
  rw [Fintype.sum_sum_type]
  calc _ ≤ ∑ h_step_hyp_26946 : Pl, e₁ + ∑ _i : h_step_hyp_49496, (0 : ℝ) :=
        add_le_add (Finset.sum_le_sum fun π _ => h X hX π)
          (Finset.sum_le_sum fun i _ => (dist_self _).le)
    _ = Fintype.card Pl * e₁ := by simp [Finset.sum_const, Finset.card_univ]

end ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3632.CombinatoricsGraphNs398
