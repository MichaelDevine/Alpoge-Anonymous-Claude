module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEqPart2
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesSplitConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasure74

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1226

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

theorem convex_measure_prop_of_log_zmod_lem_6 (h_le_hyp_10488 : θ ≤ 1) (hT : IsTendstoEqPred20 sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q)
    (h_step_hyp_1282 : w.ConvexMeasureNs1206 sc Q (fun m μ => min (a m μ) θ)) (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (h_log_le_hyp_482 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_step_hyp_16946 : w.ConvexMeasureNs1206 sc Q₂ (fun m μ => min (a m μ) θ)) {h_step_hyp_55514 : ZmodLogZmodStruct w sc q (fun m μ => min (a m μ) θ)} (h_step_hyp_7920 : AbsZmodStruct2 h_step_hyp_55514)
    {Z : towerBound → ZMod q} {X' : towerBound → ZMod q'} (h_eq_hyp_4346 : MatrixLinearNs1134 fun o => (Z o, X' o)) :
    dist (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 1 (h_step_hyp_55514.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X' ⊞₂
        (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X'))
      (h_step_hyp_55514.Y Z ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') ≤ tendstoDef sc 2 := by
  classical
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z := MatrixLinearNs1134.computable_eq_lem_10 (E' := X') h_eq_hyp_4346
  have hX' : MatrixLinearNs1134 X' := MatrixLinearNs1134.snd (E := Z) h_eq_hyp_4346
  have hI : Indep Z X' := MatrixLinearNs1134.mvpoly_poly_val_le_lem h_eq_hyp_4346
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by
    exact le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h_step_hyp_62604 : (q' : ℝ) ≤ q := by
    have : (q' : ℝ) ≤ (q' : ℝ) * sc.T ^ 4 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ val_fld_5822)
    linarith
  have h_step_hyp_4534 : (q : ℝ) ≤ Q := by
    have : (q : ℝ) ≤ (q : ℝ) * sc.T ^ 10 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ val_fld_5822)
    linarith
  have h_le_hyp_7746 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hf1 : ∀ V : towerBound → ZMod q × ZMod q', MatrixLinearNs1134 V → MatrixLinearNs1134 fun o => (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) (V o) :=
    fun V hV => MatrixLinearNs1134.computable_eq_lem_10 (MatrixLinearNs1134.matrix_linear_eq_lem_2346 (E := fun o => (V o).1) (E' := fun o => (V o).2) hV (fun d : ZMod q' => ((d.val : ℕ) : ZMod q)))
  have hf2 : ∀ V : towerBound → ZMod q × ZMod q', MatrixLinearNs1134 V → MatrixLinearNs1134 fun o => (fun v : ZMod q × ZMod q' => v.1) (V o) :=
    fun V hV => MatrixLinearNs1134.computable_eq_lem_10 (E' := fun o => (V o).2) hV
  let polynomial_rings_eq_lem_4506 : ConvexMeasureNs1988 w (ZMod q × ZMod q') := convex_measure_prop_lem_130 θ Prod.snd (h_step_hyp_55514.toConvexMeasureNs1988.tensorLiouvilleDef_10 (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) hf1)
  let sumDef_200 : ConvexMeasureNs1988 w (ZMod q × ZMod q') := convex_measure_prop_lem_130 θ Prod.snd (h_step_hyp_55514.toConvexMeasureNs1988.tensorLiouvilleDef_10 (fun v : ZMod q × ZMod q' => v.1) hf2)
  have h_step_hyp_47996 : MatrixLinearExpansionNs polynomial_rings_eq_lem_4506 sumDef_200 (tendstoDef sc 2) := by
    intro V hV
    have val_fld_4958 : MatrixLinearNs1134 fun o => (V o).1 := hf2 V hV
    have polynomial_rings_le_lem_644 : MatrixLinearNs1134 fun o => (V o).2 := MatrixLinearNs1134.snd (E := fun o => (V o).1) hV
    have h_step_hyp_49376 : H (fun o => (V o).2) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      rw [polynomial_rings_le_lem_644.H, ZMod.card]
      calc Real.log (q' : ℝ) ≤ Real.log Q := Real.log_le_log h_le_hyp_7746 (h_step_hyp_62604.trans h_step_hyp_4534)
        _ ≤ _ := h_step_hyp_55370
    have key := convex_measure_prop_of_log_zmod_lem_14 (a := fun m μ => min (a m μ) θ) (θ := θ) (fun m μ => min_le_right _ _) h_le_hyp_10488 hQ h_step_hyp_55370 hT h_step_hyp_1282
      hQ₂ h_log_le_hyp_482 h_step_hyp_16946 h_step_hyp_7920 (β := fun o => (V o).2) polynomial_rings_le_lem_644.1 polynomial_rings_le_lem_644 h_step_hyp_49376 val_fld_4958 (MatrixLinearNs1134.mvpoly_poly_val_le_lem (E := fun o => (V o).1) (E' := fun o => (V o).2) hV)
      (fun d : ZMod q' => ((d.val : ℕ) : ℤ)) (fun d => by
        have core_arithmetic_eq_lem_15176 : ((d.val : ℕ) : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt d).le
        have : |(((d.val : ℕ) : ℤ) : ℝ)| = ((d.val : ℕ) : ℝ) := by push_cast; exact abs_of_nonneg (by positivity)
        rw [this]
        calc ((d.val : ℕ) : ℝ) * sc.T ^ 4 ≤ (q' : ℝ) * sc.T ^ 4 :=
              mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_15176 (by positivity)
          _ ≤ (q : ℝ) := hq)
    have h_coeff_eq_hyp_48 : mvpolyPolyDef_12 (fun o => (V o).1) ((fun d : ZMod q' => ((d.val : ℕ) : ℤ)) ∘ fun o => (V o).2) =
        fun o => (V o).1 + (((V o).2.val : ℕ) : ZMod q) := by
      funext o; simp [mvpolyPolyDef_12]
    rw [h_coeff_eq_hyp_48] at key
    exact key
  have h1 := MatrixLinearExpansionNs.ideal_exists_lem 1 Prod.fst Prod.snd h_step_hyp_47996 (mvpoly_poly_eq_lem_28 Z X') h_eq_hyp_4346
  have hx : ConvexMeasureConeNs2 Z (h_step_hyp_55514.Y Z) := h_step_hyp_55514.fix Z IsConvexMeasureExistsPred82
  have hx' : ConvexMeasureConeNs2 X' (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') := ConvexMeasureNs1988.convex_measure_eq_lem_5764 (w := w) θ X' hX'
  have h2 := convex_measure_eq_of_inj_lem_46 (w := w) 1 (φ := Prod.fst) (ψ := Prod.snd) (fun a b h => by simpa using h) sumDef_200 (mvpoly_poly_eq_lem_28 Z X') h_eq_hyp_4346 hI
    hx hx' (h_step_hyp_55514.mean Z IsConvexMeasureExistsPred82) (ConvexMeasureNs1988.convex_measure_eq_zero_lem_238 (w := w) θ X' hX') rfl
  have e1 : (ideal_exists_lem 1 Prod.fst Prod.snd polynomial_rings_eq_lem_4506).Y (mvpoly_poly_eq_lem_28 Z X') =
      core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 1 (h_step_hyp_55514.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X' ⊞₂
        (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') := rfl
  have e2 : sumDef_200.Y (mvpoly_poly_eq_lem_28 Z X') = h_step_hyp_55514.Y Z ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X' := rfl
  rw [← e1, ← e2, ← h2]
  exact h1

end ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1226
