module

public import Proofs.CoreArithmetic.ArtinDedekindLSeriesAbelianHeightsNs136
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesLogExpIff
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodLogZmod
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesAuxConvexMeasureNs1988
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasure1572
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.ConvexMeasure.AnalyticZeroFreeExpMem20

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.ConvexMeasureNs642

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem convex_measure_le_lem_3722 {P : AbelianHeightsNs136} {m n : ℕ} {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (h_le_hyp_6070 : η ≤ 1 / 50)
    (hmn : m ≤ n) (hP : P.ConvexMeasureSitesNs2 m 0 (TensorLiouvilleNs168.logDef_38 η)) : sumIntegralDef n (P.convex_measure_eq_lem_2594 h η) (P.convex_measure_eq_lem_2594 h η) ≤ m := by
  have matrix_linear_mem_lem_1702 : sumIntegralDef n (P.convex_measure_eq_lem_2594 h η) (P.convex_measure_eq_lem_2594 h η) = sumIntegralDef m (P.convex_measure_eq_lem_2594 h η) (P.convex_measure_eq_lem_2594 h η) := by
    unfold sumIntegralDef
    symm
    refine Finset.sum_subset (Finset.range_mono hmn) fun j _ hj => ?_
    have hj' : m ≤ j := by simpa using hj
    have hz : ∀ μ, P.convex_measure_eq_lem_2594 h η j μ = 0 := by
      intro μ
      unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
      split_ifs
      · exact hP.2.2.1 j _ hj'
      · rfl
    simp [hz]
  rw [matrix_linear_mem_lem_1702]
  let g : AnalyticZeroFree.CoreArithmeticNs2422 := ⟨h, η, (TensorLiouvilleNs168.logDef_38 η).toNat, hh, hη, h_le_hyp_6070⟩
  have h_exists_hyp_350 : g.CoreArithmeticNs2604 (P.convex_measure_eq_lem_2594 h η) := AbelianHeightsNs136.convex_measure_le_lem_3280 hP g le_rfl (Int.self_le_toNat _)
  have h1 : ∀ j μ, P.convex_measure_eq_lem_2594 h η j μ ≤ 1 := by
    intro j μ
    unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
    split_ifs
    · exact hP.2.1 _ _
    · exact zero_le_one
  have hmeas := (AbelianHeightsNs136.measurable_lt_lem_22 hP h η).1
  refine (convex_measure_le_of_measurable_lem_44 h_exists_hyp_350 h1 hmeas).trans ?_
  have h0 : 0 ≤ Real.log 1.8 / η := div_nonneg (Real.log_nonneg (by norm_num)) hη.le
  have hK : ((TensorLiouvilleNs168.logDef_38 η).toNat : ℝ) < Real.log 1.8 / η + 1 := by
    unfold TensorLiouvilleNs168.logDef_38
    rw [Int.ceil_toNat]
    exact Nat.ceil_lt_add_one h0
  have hl : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h_le_hyp_7728 : ((TensorLiouvilleNs168.logDef_38 η).toNat : ℝ) * η ≤ 1 := by
    have e1 : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by
      field_simp
    have := mul_lt_mul_of_pos_right hK hη
    rw [e1] at this
    linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  show (m : ℝ) * (((TensorLiouvilleNs168.logDef_38 η).toNat : ℝ) * η) ≤ m
  nlinarith

theorem card_le_of_zmod_lem_30 {sc : CoreArithmeticNs3364} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q]
    {a : σ → AbelianHeightsNs136} {m : ℕ} (hT : 1 ≤ sc.T) (hh : 0 < h) (hη : 0 < η) (h_le_hyp_6070 : η ≤ 1 / 50) (hmn : m ≤ sc.n)
    (ha : ∀ α, (a α).ConvexMeasureSitesNs2 m 0 (TensorLiouvilleNs168.logDef_38 η)) (ζ : ∀ α, ZmodLogZmodStruct w sc q ((a α).convex_measure_eq_lem_2594 h η))
    (hζ : ∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) (X : towerBound → ∀ _ : σ, ZMod q) (hX : MatrixLinearNs1134 X) :
    norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).Y X) ^ 2 ≤ (m + 1) * Fintype.card σ := by
  have hBc := (convex_measure_iff_lem_316 (E := fun α ω => X ω α)).1 hX
  have h_step_hyp_22870 : ∀ α, (ζ α).Y (fun o => X o α) ∈ absDef_476 w.A (fun o => X o α) :=
    fun α => ⟨(ζ α).fix _ (hBc.1 α), (ζ α).mean _ (hBc.1 α)⟩
  have P : norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).Y X) ^ 2 = ∑ α, norm_integral_eq_of_measurable_lem ((ζ α).Y fun o => X o α) ^ 2 := by
    rw [← convex_measure_eq_zero_lem_266]
    simp only [← convex_measure_eq_zero_lem_266]
    exact ConvexMeasureNs1482.ConvexMeasureNs1524.sum_eq_lem_1202 hBc.2 h_step_hyp_22870 h_step_hyp_22870
  have val_fld_5822 : 1 / sc.T ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hT
  have artin_galois_eq_lem_548 : ∀ α, norm_integral_eq_of_measurable_lem ((ζ α).Y fun o => X o α) ^ 2 ≤ m + 1 := by
    intro α
    have e1 := (abs_le.1 ((hζ α).finrank_abs_zmod_eq_lem _ (hBc.1 α))).2
    have e2 := convex_measure_le_lem_3722 (n := sc.n) hh hη h_le_hyp_6070 hmn (ha α)
    linarith
  rw [P]
  calc ∑ α, norm_integral_eq_of_measurable_lem ((ζ α).Y fun o => X o α) ^ 2 ≤ ∑ _α : σ, ((m : ℝ) + 1) :=
        Finset.sum_le_sum fun α _ => artin_galois_eq_lem_548 α
    _ = (m + 1) * Fintype.card σ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end ArtinDedekindLSeries.CoreArithmeticNs130.ConvexMeasureNs642
