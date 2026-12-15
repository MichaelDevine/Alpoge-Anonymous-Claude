module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEqPart2
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ConvexMeasureNs866ConvexMeasureExp
public import Proofs.ConvexMeasure.ConvexMeasureNs866ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs866AbsLe16
public import Proofs.ConvexMeasure.ConvexMeasureNs866ArtinGaloisEq
public import Proofs.ConvexMeasure.ConvexMeasureNs866LogLeZmod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

namespace ConvexMeasureNs1612

theorem convex_measure_eq_lem_3670 {Θ R : Type} [Fintype Θ] [AddGroup Θ] [Fintype R] (h : R → Θ) {Y : towerBound → Θ × R}
    (hY : MatrixLinearNs1134 Y) : MatrixLinearNs1134 fun o => (Y o).1 + h (Y o).2 := by
  have hp : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => (Y o).1) (fun o => (Y o).2)) := hY
  have := (Indep.wittSubspaceDef_454 (convex_measure_eq_lem_6298 hp) (convex_measure_iff_lem_102.1 hp).2.2 fun c => Equiv.addRight (h c)).1
  simpa using this

theorem zmod_mem_lem_36 {Θ R : Type} [Fintype Θ] [Fintype R] {Y : towerBound → Θ × R} (hY : MatrixLinearNs1134 Y) :
    MatrixLinearNs1134 fun o => (Y o).2 :=
  convex_measure_eq_lem_7358 (E := fun o => (Y o).1) (E' := fun o => (Y o).2) hY

theorem zmod_eq_lem_80 {Θ R : Type} [Fintype Θ] [Fintype R] {Y : towerBound → Θ × R} (hY : MatrixLinearNs1134 Y) :
    MatrixLinearNs1134 fun o => (Y o).1 :=
  convex_measure_eq_lem_6298 (E := fun o => (Y o).1) (E' := fun o => (Y o).2) hY

end ConvexMeasureNs1612

theorem convex_measure_prop_of_log_zmod_lem_18 {g : ℕ → ℝ → ℝ≥0} (h_le_hyp_8424 : ∀ m μ, a m μ ≤ g m μ) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : IsTendstoEqPred20 sc) (CoreArithmeticNs896 : w.ConvexMeasureNs1206 sc Q a) (CoreArithmeticNs2996 : w.ConvexMeasureNs1206 sc Q g)
    {Q' : ℕ} [NeZero Q'] (hQ' : (Q : ℝ) * sc.T ^ 10 ≤ Q') (h_log_le_hyp_1100 : Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ)) (h_step_hyp_23146 : w.ConvexMeasureNs1206 sc Q' a) {ζ : ZmodLogZmodStruct w sc q a}
    (hζ : AbsZmodStruct2 ζ) {B : towerBound → ZMod Q} {X : towerBound → ZMod q} (hBX : MatrixLinearNs1134 fun o => (B o, X o)) :
    dist (ζ.Y X ⊞₂ CoreArithmeticNs2996.Y B) (CoreArithmeticNs896.Y (fun o => B o + ((X o).val : ZMod Q)) ⊞₂ CoreArithmeticNs2996.Y B) ≤ tendstoDef sc 1 := by
  classical
  have h_eq_hyp_7790 : (8 : ℝ) ^ 24 ≤ sc.T :=
    ((pow_le_pow_left₀ (by norm_num) (by norm_num : (8 : ℝ) ≤ 10) 24).trans
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 24 ≤ 5000))).trans hT.1
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_eq_hyp_7790
  have val_fld_2864 : 0 < sc.T := by linarith only [val_fld_5822]
  obtain ⟨W, h_le_hyp_8298, h_integrable_hyp_114⟩ := sum_eq_zero_of_submodule_card_lem (ZMod Q') hBX.1
  have h_mem_hyp_3916 : MatrixLinearNs1134 fun o => (W o, (B o, X o)) := convex_measure_iff_lem_102.2 ⟨h_le_hyp_8298, hBX, h_integrable_hyp_114⟩
  have IsMvpolyPolyMatrixExistsPred80 : ∀ Y : towerBound → ZMod Q' × (ZMod Q × ZMod q), MatrixLinearNs1134 Y →
      MatrixLinearNs1134 fun o => (Y o).1 + (((Y o).2.2).val : ZMod Q') + (((Y o).2.1).val : ZMod Q') := by
    intro Y hY
    have h := ConvexMeasureNs1612.convex_measure_eq_lem_3670 (fun r : ZMod Q × ZMod q => ((r.2.val : ZMod Q') + (r.1.val : ZMod Q'))) hY
    simpa only [add_assoc] using h
  have uH : ∀ Y : towerBound → ZMod Q' × (ZMod Q × ZMod q), MatrixLinearNs1134 Y →
      MatrixLinearNs1134 fun o => (Y o).1 + (((Y o).2.2).val : ZMod Q') := fun Y hY =>
    ConvexMeasureNs1612.convex_measure_eq_lem_3670 (fun r : ZMod Q × ZMod q => (r.2.val : ZMod Q')) hY
  have h_step_hyp_28746 : ∀ Y : towerBound → ZMod Q' × (ZMod Q × ZMod q), MatrixLinearNs1134 Y →
      MatrixLinearNs1134 fun o => (Y o).2.1 + (((Y o).2.2).val : ZMod Q) := fun Y hY =>
    ConvexMeasureNs1612.convex_measure_eq_lem_3670 (fun x : ZMod q => (x.val : ZMod Q)) (ConvexMeasureNs1612.zmod_mem_lem_36 hY)
  have h_mem_hyp_1778 : ∀ Y : towerBound → ZMod Q' × (ZMod Q × ZMod q), MatrixLinearNs1134 Y → MatrixLinearNs1134 fun o => (Y o).2.1 := fun Y hY =>
    ConvexMeasureNs1612.zmod_eq_lem_80 (ConvexMeasureNs1612.zmod_mem_lem_36 hY)
  have h_step_hyp_19230 : ∀ Y : towerBound → ZMod Q' × (ZMod Q × ZMod q), MatrixLinearNs1134 Y → MatrixLinearNs1134 fun o => (Y o).2.2 := fun Y hY =>
    ConvexMeasureNs1612.zmod_mem_lem_36 (ConvexMeasureNs1612.zmod_mem_lem_36 hY)
  let PolynomialRingsNs1186 : ConvexMeasureNs1988 w (ZMod Q' × (ZMod Q × ZMod q)) := h_step_hyp_23146.toArtinGaloisNs814.toConvexMeasureNs1988.tensorLiouvilleDef_10
    (fun y => y.1 + ((y.2.2).val : ZMod Q') + ((y.2.1).val : ZMod Q')) IsMvpolyPolyMatrixExistsPred80
  let H1 : ConvexMeasureNs1988 w (ZMod Q' × (ZMod Q × ZMod q)) := h_step_hyp_23146.toArtinGaloisNs814.toConvexMeasureNs1988.tensorLiouvilleDef_10
    (fun y => y.1 + ((y.2.2).val : ZMod Q')) uH
  let h_eq_hyp_7100 : ConvexMeasureNs1988 w (ZMod Q' × (ZMod Q × ZMod q)) := CoreArithmeticNs896.toArtinGaloisNs814.toConvexMeasureNs1988.tensorLiouvilleDef_10
    (fun y => y.2.1 + ((y.2.2).val : ZMod Q)) h_step_hyp_28746
  let CoreArithmeticNs3954 : ConvexMeasureNs1988 w (ZMod Q' × (ZMod Q × ZMod q)) := CoreArithmeticNs2996.toArtinGaloisNs814.toConvexMeasureNs1988.tensorLiouvilleDef_10 (fun y => y.2.1) h_mem_hyp_1778
  let MatrixLinearSysNs : ConvexMeasureNs1988 w (ZMod Q' × (ZMod Q × ZMod q)) := ζ.toConvexMeasureNs1988.tensorLiouvilleDef_10 (fun y => y.2.2) h_step_hyp_19230
  have h_step_hyp_15028 : ∀ (ρ : ℝ≥0) (y : ConvexMeasureNs1988 w (ZMod Q' × (ZMod Q × ZMod q)))
      (Y : towerBound → ZMod Q' × (ZMod Q × ZMod q)),
      MatrixLinearNs1134 Y → ConvexMeasureConeNs2 (fun o => (Y o).2) (y.Y Y) → (ideal_exists_lem ρ Prod.fst Prod.snd y).Y Y = y.Y Y := by
    intro ρ y Y hY hfix
    have hp : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => (Y o).1) (fun o => (Y o).2)) := hY
    exact convex_measure_eq_of_inj_lem_46 ρ (fun u v h => Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)) y Y hY
      (convex_measure_iff_lem_102.1 hp).2.2 (convex_measure_eq_lem_4236 _) hfix convex_measure_eq_zero_lem_180 (y.mean Y hY) (convex_measure_eq_lem_2438 _).symm
  have h_step_hyp_28178 : ∀ Y : towerBound → ZMod Q' × (ZMod Q × ZMod q), MatrixLinearNs1134 Y → ConvexMeasureConeNs2 (fun o => (Y o).2) (h_eq_hyp_7100.Y Y) :=
    fun Y hY => ConvexMeasureConeNs2.mono (CoreArithmeticNs896.fix _ (h_step_hyp_28746 Y hY)) (convex_measure_exists_lem_434 _ (fun r : ZMod Q × ZMod q => r.1 + (r.2.val : ZMod Q)))
  have h_step_hyp_32234 : ∀ Y : towerBound → ZMod Q' × (ZMod Q × ZMod q), MatrixLinearNs1134 Y → ConvexMeasureConeNs2 (fun o => (Y o).2) (CoreArithmeticNs3954.Y Y) :=
    fun Y hY => ConvexMeasureConeNs2.mono (CoreArithmeticNs2996.fix _ (h_mem_hyp_1778 Y hY)) (convex_measure_exists_lem_434 _ (fun r : ZMod Q × ZMod q => r.1))
  have h_step_hyp_36266 : ∀ Y : towerBound → ZMod Q' × (ZMod Q × ZMod q), MatrixLinearNs1134 Y → ConvexMeasureConeNs2 (fun o => (Y o).2) (MatrixLinearSysNs.Y Y) :=
    fun Y hY => ConvexMeasureConeNs2.mono (ζ.fix _ (h_step_hyp_19230 Y hY)) (convex_measure_exists_lem_434 _ (fun r : ZMod Q × ZMod q => r.2))
  have h_sum_hyp_338 : (2 : ℝ) ≤ √sc.T := (Real.le_sqrt (by norm_num) val_fld_2864.le).2 (by nlinarith only [h_eq_hyp_7790])
  have h_log_le_hyp_94 : Real.log Q' ≤ sc.T / 2 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    nlinarith only [h_log_le_hyp_1100, h1, h_sum_hyp_338, Real.mul_self_sqrt val_fld_2864.le]
  have h_le_hyp_12102 : (q : ℝ) * sc.T ^ 10 ≤ Q' :=
    hQ.trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ val_fld_5822)) hQ')
  have hA1 : MatrixLinearExpansionNs (convex_measure_prop_lem_130 1 Prod.fst PolynomialRingsNs1186) (convex_measure_prop_lem_130 1 Prod.fst h_eq_hyp_7100) (2 / sc.T) := by
    intro Y hY
    have h := ConvexMeasureNs866.zmod_le_of_log_lem_2 hQ hQ' h_log_le_hyp_1100 hT CoreArithmeticNs896 h_step_hyp_23146 (W := fun o => (Y o).1)
      (B := fun o => (Y o).2.1) (X := fun o => (Y o).2.2) hY
    show dist (PolynomialRingsNs1186.Y Y ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (Y o).1)
      (h_eq_hyp_7100.Y Y ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (Y o).1) ≤ 2 / sc.T
    rw [one_smul]
    exact h
  have hN1 : MatrixLinearExpansionNs (ideal_exists_lem 1 Prod.fst Prod.snd PolynomialRingsNs1186) h_eq_hyp_7100 (2 / sc.T) := by
    intro Y hY
    have h := MatrixLinearExpansionNs.card_prop_lem_8 1 (MatrixLinearExpansionNs.convex_measure_prop_lem_130 1 Prod.snd hA1) Y hY
    rw [← h_step_hyp_15028 1 h_eq_hyp_7100 Y hY (h_step_hyp_28178 Y hY)]
    exact h
  have hN2 : MatrixLinearExpansionNs (ideal_exists_lem 1 Prod.fst Prod.snd CoreArithmeticNs3954) CoreArithmeticNs3954 (2 / sc.T) := by
    intro Y hY
    rw [h_step_hyp_15028 1 CoreArithmeticNs3954 Y hY (h_step_hyp_32234 Y hY), dist_self]
    positivity
  have val_fld_2980 : MatrixLinearExpansionNs (convex_measure_prop_lem_130 1 Prod.fst H1) (convex_measure_prop_lem_130 1 Prod.fst MatrixLinearSysNs) (1 / sc.T) := by
    intro Y hY
    have hp : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => (Y o).1) (fun o => (Y o).2)) := hY
    have h_eq_hyp_8822 : MatrixLinearNs1134 fun o => ((Y o).1, (Y o).2.2) :=
      convex_measure_iff_lem_102.2 ⟨ConvexMeasureNs1612.zmod_eq_lem_80 hY, h_step_hyp_19230 Y hY, Indep.mono (convex_measure_iff_lem_102.1 hp).2.2 (core_arithmetic_eq_lem_17244 _)
        (convex_measure_exists_lem_434 _ (fun r : ZMod Q × ZMod q => r.2))⟩
    have h := ζ.cell Q' h_le_hyp_12102 h_log_le_hyp_94 h_step_hyp_23146 (fun o => (Y o).1) (fun o => (Y o).2.2) h_eq_hyp_8822
    have h_coeff_eq_hyp_48 : mvpolyPolyDef_12 (fun o => (Y o).1) (core_arithmetic_iff_lem_206 fun o => (Y o).2.2) = fun o => (Y o).1 + (((Y o).2.2).val : ZMod Q') := by
      funext o
      simp [mvpolyPolyDef_12, core_arithmetic_iff_lem_206]
    rw [h_coeff_eq_hyp_48] at h
    show dist (H1.Y Y ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (Y o).1)
      (MatrixLinearSysNs.Y Y ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (Y o).1) ≤ 1 / sc.T
    rw [one_smul]
    exact h
  have prop_fld_854 : MatrixLinearExpansionNs (ideal_exists_lem 1 Prod.fst Prod.snd H1) MatrixLinearSysNs (2 / sc.T) := by
    intro Y hY
    have h := MatrixLinearExpansionNs.card_prop_lem_8 1 (MatrixLinearExpansionNs.convex_measure_prop_lem_130 1 Prod.snd val_fld_2980) Y hY
    rw [← h_step_hyp_15028 1 MatrixLinearSysNs Y hY (h_step_hyp_36266 Y hY)]
    exact h.trans (div_le_div_of_nonneg_right (by norm_num) val_fld_2864.le)
  have val_fld_5996 : MatrixLinearExpansionNs (add PolynomialRingsNs1186 CoreArithmeticNs3954) (add H1 CoreArithmeticNs3954) (100 / sc.T) := fun Y hY =>
    ConvexMeasureNs866.zmod_le_lem_92 h_le_hyp_8424 hQ' hT h_step_hyp_23146 CoreArithmeticNs2996 (W := fun o => (Y o).1) (B := fun o => (Y o).2.1)
      (X := fun o => (Y o).2.2) hY
  have hM1 := ConvexMeasureNs866.convex_measure_le_lem_4348 (y₁ := PolynomialRingsNs1186) (y₂ := CoreArithmeticNs3954) (h_step_hyp_13088 := h_eq_hyp_7100) (y₂' := CoreArithmeticNs3954)
    (ε := 2 / sc.T) (s := sc.T ^ (-(3 / 4 : ℝ))) (by positivity) (by positivity) hN1 hN2 h_mem_hyp_3916
    (ConvexMeasureNs866.convex_measure_prop_of_log_zmod_lem h_le_hyp_8424 hQ h_step_hyp_55370 hT CoreArithmeticNs896 CoreArithmeticNs2996 hQ' h_log_le_hyp_1100 h_step_hyp_23146 hζ h_mem_hyp_3916)
  have hM2 := ConvexMeasureNs866.convex_measure_le_lem_4348 (y₁ := H1) (y₂ := CoreArithmeticNs3954) (h_step_hyp_13088 := MatrixLinearSysNs) (y₂' := CoreArithmeticNs3954)
    (ε := 2 / sc.T) (s := sc.T ^ (-(3 / 4 : ℝ))) (by positivity) (by positivity) prop_fld_854 hN2 h_mem_hyp_3916
    (ConvexMeasureNs866.zmod_le_of_log_lem h_le_hyp_12102 h_log_le_hyp_1100 hT CoreArithmeticNs2996 h_step_hyp_23146 hζ h_mem_hyp_3916)
  have hS := MatrixLinearExpansionNs.ideal_exists_lem 2 Prod.fst Prod.snd val_fld_5996 _ h_mem_hyp_3916
  have h_step_hyp_3900 : norm_integral_eq_of_measurable_lem (h_eq_hyp_7100.Y fun o => (W o, (B o, X o))) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) :=
    ConvexMeasureNs866.convex_measure_le_of_zmod_lem_172 hT CoreArithmeticNs896 (h_step_hyp_28746 _ h_mem_hyp_3916)
  have h_le_hyp_672 : norm_integral_eq_of_measurable_lem (CoreArithmeticNs3954.Y fun o => (W o, (B o, X o))) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) :=
    ConvexMeasureNs866.convex_measure_le_of_zmod_lem_172 hT CoreArithmeticNs2996 (h_mem_hyp_1778 _ h_mem_hyp_3916)
  have h_step_hyp_61738 : norm_integral_eq_of_measurable_lem (MatrixLinearSysNs.Y fun o => (W o, (B o, X o))) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) :=
    ConvexMeasureNs866.convex_measure_le_of_zmod_lem_156 hT CoreArithmeticNs896 hζ (h_step_hyp_19230 _ h_mem_hyp_3916)
  have hdn : ∀ x y : w.A.M.F, dist x y ^ 2 ≤ 2 * (norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem y ^ 2) := by
    intro x y
    have h1 := dist_triangle x 0 y
    have h2 : dist (0 : w.A.M.F) y = norm_integral_eq_of_measurable_lem y := dist_comm _ _
    have h0 : dist x 0 = norm_integral_eq_of_measurable_lem x := rfl
    have hx : 0 ≤ norm_integral_eq_of_measurable_lem x := dist_nonneg
    have hy : 0 ≤ norm_integral_eq_of_measurable_lem y := dist_nonneg
    have hd : 0 ≤ dist x y := dist_nonneg
    nlinarith [sq_nonneg (norm_integral_eq_of_measurable_lem x - norm_integral_eq_of_measurable_lem y)]
  set N : ℝ := sc.T ^ (1 / 1000 : ℝ) with h_step_hyp_57466
  set u : ℝ := sc.T ^ (-(1 / 24 : ℝ)) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos val_fld_2864 _
  have h_step_hyp_37632 : ∀ k : ℕ, u ^ k = sc.T ^ (-(1 / 24 : ℝ) * k) := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
  have h_step_hyp_56408 : u ^ 24 = sc.T⁻¹ := by rw [h_step_hyp_37632]; norm_num; exact Real.rpow_neg_one _
  have h_step_hyp_14590 : u ^ 18 = sc.T ^ (-(3 / 4 : ℝ)) := by rw [h_step_hyp_37632]; norm_num
  have h_le_hyp_14442 : u ^ 8 = tendstoDef sc 1 := by rw [h_step_hyp_37632, tendstoDef, pow_one]; norm_num
  have hN1 : 1 ≤ N := Real.one_le_rpow val_fld_5822 (by norm_num)
  have h_le_hyp_1094 : N * u ≤ 1 := by
    rw [h_step_hyp_57466, hu, ← Real.rpow_add val_fld_2864]
    exact Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (by norm_num)
  have h_le_hyp_5798 : u ≤ 1 / 8 := by
    by_contra h
    push_neg at h
    have h1 := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (24 : ℕ) ≠ 0)
    rw [h_step_hyp_56408] at h1
    have h2 : sc.T⁻¹ ≤ ((8 : ℝ) ^ 24)⁻¹ := inv_anti₀ (by positivity) h_eq_hyp_7790
    have h3 : ((1 : ℝ) / 8) ^ 24 = ((8 : ℝ) ^ 24)⁻¹ := by norm_num
    linarith only [h1, h2, h3]
  have hε : 2 / sc.T = 2 * u ^ 24 := by rw [h_step_hyp_56408, div_eq_mul_inv]
  have h_le_hyp_2298 : u ^ 5 ≤ 1 / 24 := (pow_le_pow_left₀ hu0.le h_le_hyp_5798 5).trans (by norm_num)
  have h_le_hyp_3558 : u ^ 30 ≤ 1 / 16 := (pow_le_pow_left₀ hu0.le h_le_hyp_5798 30).trans (by norm_num)
  have h_le_hyp_14968 : u ^ 16 ≤ 1 / 200 := (pow_le_pow_left₀ hu0.le h_le_hyp_5798 16).trans (by norm_num)
  have h_le_hyp_13850 : u ^ 18 ≤ N := le_trans (pow_le_one₀ hu0.le (h_le_hyp_5798.trans (by norm_num))) hN1
  have key : ∀ d D : ℝ, 0 ≤ d → D ^ 2 ≤ 8 * N →
      d ^ 2 ≤ sc.T ^ (-(3 / 4 : ℝ)) + 4 * (2 / sc.T) * √(D ^ 2 + sc.T ^ (-(3 / 4 : ℝ))) + 4 * (2 / sc.T) ^ 2 →
      d ≤ 2 * u ^ 9 := by
    intro d D hd hD h
    rw [← h_step_hyp_14590, hε] at h
    have hsq : √(D ^ 2 + u ^ 18) ≤ 3 * N := by
      calc √(D ^ 2 + u ^ 18) ≤ √((3 * N) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hD, h_le_hyp_13850, hN1])
        _ = 3 * N := Real.sqrt_sq (by positivity)
    have e1 : 4 * (2 * u ^ 24) * √(D ^ 2 + u ^ 18) ≤ u ^ 18 := by
      calc 4 * (2 * u ^ 24) * √(D ^ 2 + u ^ 18) ≤ 4 * (2 * u ^ 24) * (3 * N) := by gcongr
        _ = 24 * u ^ 5 * u ^ 18 * (N * u) := by ring
        _ ≤ 24 * (1 / 24) * u ^ 18 * 1 := by gcongr
        _ = u ^ 18 := by ring
    have e2 : 4 * (2 * u ^ 24) ^ 2 ≤ u ^ 18 := by
      calc 4 * (2 * u ^ 24) ^ 2 = 16 * u ^ 30 * u ^ 18 := by ring
        _ ≤ 16 * (1 / 16) * u ^ 18 := by gcongr
        _ = u ^ 18 := by ring
    have h3 : d ^ 2 ≤ (2 * u ^ 9) ^ 2 := by nlinarith only [h, e1, e2, pow_pos hu0 18]
    exact (pow_le_pow_iff_left₀ hd (by positivity) two_ne_zero).1 h3
  have hD1 : dist (h_eq_hyp_7100.Y fun o => (W o, (B o, X o))) (CoreArithmeticNs3954.Y fun o => (W o, (B o, X o))) ^ 2 ≤ 8 * N := by
    have := hdn (h_eq_hyp_7100.Y fun o => (W o, (B o, X o))) (CoreArithmeticNs3954.Y fun o => (W o, (B o, X o)))
    linarith only [this, h_step_hyp_3900, h_le_hyp_672]
  have val_fld_5152 : dist (MatrixLinearSysNs.Y fun o => (W o, (B o, X o))) (CoreArithmeticNs3954.Y fun o => (W o, (B o, X o))) ^ 2 ≤ 8 * N := by
    have := hdn (MatrixLinearSysNs.Y fun o => (W o, (B o, X o))) (CoreArithmeticNs3954.Y fun o => (W o, (B o, X o)))
    linarith only [this, h_step_hyp_61738, h_le_hyp_672]
  have linear_recurrence_eq_lem_486 := key _ _ dist_nonneg hD1 hM1
  have linear_recurrence_eq_lem_500 := key _ _ dist_nonneg val_fld_5152 hM2
  change dist ((add MatrixLinearSysNs CoreArithmeticNs3954).Y fun o => (W o, (B o, X o))) ((add h_eq_hyp_7100 CoreArithmeticNs3954).Y fun o => (W o, (B o, X o))) ≤ tendstoDef sc 1
  rw [← h_le_hyp_14442]
  have hS' : dist ((ideal_exists_lem 2 Prod.fst Prod.snd (add H1 CoreArithmeticNs3954)).Y fun o => (W o, (B o, X o)))
      ((ideal_exists_lem 2 Prod.fst Prod.snd (add PolynomialRingsNs1186 CoreArithmeticNs3954)).Y fun o => (W o, (B o, X o))) ≤ 100 * u ^ 24 := by
    rw [dist_comm, h_step_hyp_56408, ← div_eq_mul_inv]
    exact hS
  have matrix_linear_eq_lem_1882 := linear_recurrence_eq_lem_500
  rw [dist_comm] at matrix_linear_eq_lem_1882
  calc _ ≤ _ := dist_triangle4 _ ((ideal_exists_lem 2 Prod.fst Prod.snd (add H1 CoreArithmeticNs3954)).Y fun o => (W o, (B o, X o)))
        ((ideal_exists_lem 2 Prod.fst Prod.snd (add PolynomialRingsNs1186 CoreArithmeticNs3954)).Y fun o => (W o, (B o, X o))) _
    _ ≤ 2 * u ^ 9 + 100 * u ^ 24 + 2 * u ^ 9 := by gcongr
    _ = u ^ 8 * (4 * u + 100 * u ^ 16) := by ring
    _ ≤ u ^ 8 * 1 := by
        gcongr
        nlinarith only [h_le_hyp_5798, h_le_hyp_14968]
    _ = u ^ 8 := by ring

end ArtinDedekindLSeries.ConvexMeasureNs1482
