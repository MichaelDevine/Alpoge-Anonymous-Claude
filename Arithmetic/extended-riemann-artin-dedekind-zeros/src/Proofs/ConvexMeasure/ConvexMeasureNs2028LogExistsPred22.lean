module
public import Proofs.ConvexMeasure.ConvexMeasureNs1532LogLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEqPart7
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart26
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs1532.ConvexMeasureNs2028
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.ConvexMeasureNs1532

def IsLogExistsPred22 : Prop :=
  ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {σ σ' σ'' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ']
    [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] (d : σ' ⊕ σ'' ≃ σ) {P : σ → AbelianHeightsNs136} {q : ℕ} [NeZero q]
    {D R o ε : ℝ}, ConvexMeasureNs1482.IsTendstoEqPred20 sc → Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) → 0 ≤ ε →
    (∀ b j k, P (d (Sum.inr b)) j k = 0) →
    (∀ b, ∃ ζ : ZmodLogZmodStruct w sc q ((P (d (Sum.inr b))).convex_measure_eq_lem_2594 h η), ConvexMeasureNs1482.AbsZmodStruct2 ζ) →
    AbelianHeightsNs16 w sc h η (fun a => P (d (Sum.inl a))) (fun _ => q) D R o ε →
    Nonempty (AbelianHeightsNs16 w sc h η P (fun _ => q) D R o (ε + (Fintype.card σ'' : ℝ) / Real.sqrt sc.T))

theorem sum_le_lem_1446 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {ι : Type} (s : Finset ι)
    (u v : ι → X) : dist (core_arithmetic_prop_lem_1546 s u) (core_arithmetic_prop_lem_1546 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add le_rfl ih)

theorem convex_measure_eq_zero_lem_1102 {P : AbelianHeightsNs136} (hP : ∀ j k, P j k = 0) (n : ℕ) (h η : ℝ) :
    sumIntegralDef n (P.convex_measure_eq_lem_2594 h η) (P.convex_measure_eq_lem_2594 h η) = 0 := by
  have hs : P.convex_measure_eq_lem_2594 h η = fun _ _ => 0 := by
    funext j μ
    simp [AbelianHeightsNs136.convex_measure_eq_lem_2594, hP]
  simp [hs, sumIntegralDef]

theorem sqrt_le_of_zmod_lem {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q : ℕ} [NeZero q] {P : AbelianHeightsNs136} {h η : ℝ}
    (hP : ∀ j k, P j k = 0) {ζ : ZmodLogZmodStruct w sc q (P.convex_measure_eq_lem_2594 h η)} (hζ : ConvexMeasureNs1482.AbsZmodStruct2 ζ) (X : towerBound → ZMod q)
    (hX : MatrixLinearNs1134 X) : norm_integral_eq_of_measurable_lem (ζ.Y X) ≤ 1 / Real.sqrt sc.T := by
  have h1 := hζ.finrank_abs_zmod_eq_lem X hX
  rw [convex_measure_eq_zero_lem_1102 hP, sub_zero] at h1
  have h2 : norm_integral_eq_of_measurable_lem (ζ.Y X) ^ 2 ≤ 1 / sc.T := (le_abs_self _).trans h1
  calc norm_integral_eq_of_measurable_lem (ζ.Y X) ≤ |norm_integral_eq_of_measurable_lem (ζ.Y X)| := le_abs_self _
    _ ≤ Real.sqrt (1 / sc.T) := Real.abs_le_sqrt h2
    _ = 1 / Real.sqrt sc.T := by rw [one_div, Real.sqrt_inv, one_div]

theorem convex_measure_eq_lem_306 : IsLogExistsPred22 := by
  intro w sc h η σ σ' σ'' _ _ _ _ _ _ d P q _ D R o ε hT hq hε hP0 hcell st
  classical
  choose ζ₂ hζ₂ using hcell
  let C : σ → Type := fun α => ZmodLogZmodStruct w sc q ((P α).convex_measure_eq_lem_2594 h η)
  let Z : ∀ s, C (d s) := fun s =>
    match s with
    | .inl a => st.ζ a
    | .inr b => ζ₂ b
  let ζ : ∀ α, C α := Equiv.piCongrLeft C d Z
  have hζ : ∀ s, ζ (d s) = Z s := fun s => Equiv.piCongrLeft_apply_apply C d Z s
  have good : ∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α) := by
    intro α
    obtain ⟨s, rfl⟩ := d.surjective α
    rw [hζ]
    cases s with
    | inl a => exact st.good a
    | inr b => exact hζ₂ b
  refine ⟨{ ζ := ζ, good := good, y := ConvexMeasureNs1482.IsZmodZmodEqPred d.symm st.y, rat := convex_measure_prop_lem_496 _ st.rat, sum_ne_zero_of_abs_lem := ?_ }⟩
  intro X hX
  obtain ⟨h_det_hyp_82, h_step_hyp_38152⟩ := (convex_measure_iff_lem_316 (E := fun α ω => X ω α)).1 hX
  let x : σ → w.A.M.F := fun α => (ζ α).Y (fun o => X o α)
  have hx : ∀ α, ConvexMeasureConeNs14 (x α) ∧ ConvexMeasureConeNs2 (fun o => X o α) (x α) :=
    fun α => ⟨convex_measure_eq_lem_3976 ((ζ α).mean _ (h_det_hyp_82 α)), (ζ α).fix _ (h_det_hyp_82 α)⟩
  obtain ⟨K, hK, hxK, -⟩ := convex_measure_mem_lem_294 h_step_hyp_38152 hx
  let x0 : σ → w.A.M.F := fun α => Sum.elim (fun _ => x α) (fun _ => 0) (d.symm α)
  have h_ne_zero_hyp_1380 : ∀ α ∈ Finset.univ, x0 α ∈ K := by
    intro α _
    simp only [x0]
    cases d.symm α with
    | inl _ => exact hxK α
    | inr _ => exact hK.zero
  have e1 : core_arithmetic_prop_lem_1546 Finset.univ x0 = core_arithmetic_prop_lem_1546 Finset.univ fun a : σ' => x (d (Sum.inl a)) := by
    refine hK.core_arithmetic_eq_of_sum_lem_12 h_ne_zero_hyp_1380 (fun a _ => hxK _) fun z _ => ?_
    rw [← Equiv.sum_comp d, Fintype.sum_sum_type]
    simp [x0, convex_measure_eq_zero_lem_128]
  let X' : towerBound → Box fun _ : σ' => q := fun o => (ConvexMeasureNs1482.IsZmodPropPred4 d.symm (fun _ => q) (X o)).1
  have hX' : MatrixLinearNs1134 X' := convex_measure_eq_lem_5558 (ConvexMeasureNs1482.zmod_eq_lem_900 d.symm) X hX
  have h_step_hyp_47996 := st.sum_ne_zero_of_abs_lem X' hX'
  have matrix_linear_exists_lem_288 : (ConvexMeasureNs1988.coreArithmeticDef_34 fun a => (st.ζ a).toConvexMeasureNs1988).Y X' = core_arithmetic_prop_lem_1546 Finset.univ fun a : σ' => x (d (Sum.inl a)) := by
    show core_arithmetic_prop_lem_1546 _ _ = _
    refine convex_measure_eq_lem_5068 fun a _ => ?_
    simp only [x, hζ]
    rfl
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have h_step_hyp_47216 : ∀ b : σ'', dist (x0 (d (Sum.inr b))) (x (d (Sum.inr b))) ≤ 1 / Real.sqrt sc.T := by
    intro b
    have hb := sqrt_le_of_zmod_lem (hP0 b) (good (d (Sum.inr b))) _ (h_det_hyp_82 (d (Sum.inr b)))
    simp only [x0, Equiv.symm_apply_apply, Sum.elim_inr]
    rw [dist_comm]
    exact hb
  have hsum : ∑ α, dist (x0 α) (x α) ≤ (Fintype.card σ'' : ℝ) * (1 / Real.sqrt sc.T) := by
    rw [← Equiv.sum_comp d, Fintype.sum_sum_type]
    have hl : ∀ a : σ', dist (x0 (d (Sum.inl a))) (x (d (Sum.inl a))) = 0 := by
      intro a
      simp [x0]
    simp only [hl, Finset.sum_const_zero, zero_add]
    calc ∑ b : σ'', dist (x0 (d (Sum.inr b))) (x (d (Sum.inr b)))
        ≤ ∑ _b : σ'', 1 / Real.sqrt sc.T := Finset.sum_le_sum fun b _ => h_step_hyp_47216 b
      _ = (Fintype.card σ'' : ℝ) * (1 / Real.sqrt sc.T) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hcard : (Fintype.card σ : ℝ) = Fintype.card σ' + Fintype.card σ'' := by
    rw [← Fintype.card_congr d, Fintype.card_sum]
    push_cast
    ring
  have h1 : ε * Real.sqrt (Fintype.card σ') ≤ ε * Real.sqrt (Fintype.card σ) := by
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hε
    rw [hcard]
    linarith [(Nat.cast_nonneg (Fintype.card σ'') : (0 : ℝ) ≤ _)]
  have h2 : (Fintype.card σ'' : ℝ) * (1 / Real.sqrt sc.T) ≤
      (Fintype.card σ'' : ℝ) / Real.sqrt sc.T * Real.sqrt (Fintype.card σ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card σ'') with hb | hb
    · simp [hb]
    · have hn : 1 ≤ Real.sqrt (Fintype.card σ) := by
        rw [Real.one_le_sqrt, hcard]
        have : (1 : ℝ) ≤ Fintype.card σ'' := by exact_mod_cast hb
        linarith [(Nat.cast_nonneg (Fintype.card σ') : (0 : ℝ) ≤ _)]
      calc (Fintype.card σ'' : ℝ) * (1 / Real.sqrt sc.T)
          = (Fintype.card σ'' : ℝ) / Real.sqrt sc.T * 1 := by ring
        _ ≤ (Fintype.card σ'' : ℝ) / Real.sqrt sc.T * Real.sqrt (Fintype.card σ) :=
          mul_le_mul_of_nonneg_left hn (by positivity)
  show dist (st.y.Y X') (core_arithmetic_prop_lem_1546 Finset.univ x) ≤ _
  rw [matrix_linear_exists_lem_288] at h_step_hyp_47996
  calc dist (st.y.Y X') (core_arithmetic_prop_lem_1546 Finset.univ x)
      ≤ dist (st.y.Y X') (core_arithmetic_prop_lem_1546 Finset.univ x0) + dist (core_arithmetic_prop_lem_1546 Finset.univ x0) (core_arithmetic_prop_lem_1546 Finset.univ x) :=
        dist_triangle _ _ _
    _ ≤ ε * Real.sqrt (Fintype.card σ') + (Fintype.card σ'' : ℝ) * (1 / Real.sqrt sc.T) := by
        refine add_le_add ?_ ((sum_le_lem_1446 _ _ _).trans hsum)
        rw [e1]
        exact h_step_hyp_47996
    _ ≤ (ε + (Fintype.card σ'' : ℝ) / Real.sqrt sc.T) * Real.sqrt (Fintype.card σ) := by
        rw [add_mul]
        exact add_le_add h1 h2

end ArtinDedekindLSeries.ConvexMeasureNs1532.ConvexMeasureNs2028
