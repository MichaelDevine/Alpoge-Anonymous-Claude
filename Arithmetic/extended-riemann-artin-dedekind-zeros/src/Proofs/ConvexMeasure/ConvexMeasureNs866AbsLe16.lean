module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
import Proofs.ConvexMeasure.ConvexMeasureNs866LogLeZmod
import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs866

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

namespace ConvexMeasureNs1298

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem abs_le_lem_16 (x y : w.A.M.F) : dist x y ^ 2 = norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem y ^ 2 - 2 * tensorLiouvilleDef_126 x y := by
  unfold tensorLiouvilleDef_126
  ring

theorem core_arithmetic_le_lem_5948 (sc : CoreArithmeticNs3364) (hT : IsTendstoEqPred20 sc) {r c : ℝ} (hr : 1 / 1000 ≤ r) (hc : c ≤ 10 ^ 5) :
    c ≤ sc.T ^ r := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  have h_step_hyp_48100 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
    have e1 : ((10 : ℝ) ^ 5000) = ((10 : ℝ) ^ 5) ^ 1000 := by rw [← pow_mul]
    have e2 : (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ := by norm_num
    rw [e1, e2, Real.pow_rpow_inv_natCast (by positivity) (by norm_num)]
  calc c ≤ 10 ^ 5 := hc
    _ = ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) := h_step_hyp_48100.symm
    _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) hT.1 (by norm_num)
    _ ≤ sc.T ^ r := Real.rpow_le_rpow_of_exponent_le val_fld_5822 hr

theorem convex_measure_le_lem_4054 (sc : CoreArithmeticNs3364) (hT : IsTendstoEqPred20 sc) {c : ℝ} (hc : c ≤ 10 ^ 5) :
    c * sc.T ^ (-(999 / 1000 : ℝ)) ≤ sc.T ^ (-(3 / 4 : ℝ)) := by
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  have hsplit : sc.T ^ (-(3 / 4 : ℝ)) = sc.T ^ (-(999 / 1000 : ℝ)) * sc.T ^ (249 / 1000 : ℝ) := by
    rw [← Real.rpow_add val_fld_2864]
    norm_num
  rw [hsplit, mul_comm c]
  exact mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_5948 sc hT (by norm_num) hc) (Real.rpow_nonneg val_fld_2864.le _)

theorem convex_measure_le_lem_524 (sc : CoreArithmeticNs3364) (hT : IsTendstoEqPred20 sc) : sc.e * sc.T ≤ sc.T ^ (-(999 / 1000 : ℝ)) := by
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  calc sc.e * sc.T ≤ sc.T ^ (-20 : ℝ) * sc.T := mul_le_mul_of_nonneg_right hT.2.2 val_fld_2864.le
    _ = sc.T ^ (-19 : ℝ) := by
      rw [← Real.rpow_add_one val_fld_2864.ne']
      norm_num
    _ ≤ sc.T ^ (-(999 / 1000 : ℝ)) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)

theorem convex_measure_eq_lem_4906 (sc : CoreArithmeticNs3364) (hT : IsTendstoEqPred20 sc) :
    sc.T ^ (1 / 1000 : ℝ) / sc.T = sc.T ^ (-(999 / 1000 : ℝ)) := by
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add val_fld_2864]
  norm_num

theorem convex_measure_le_lem_296 (sc : CoreArithmeticNs3364) (hT : IsTendstoEqPred20 sc) : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 2 := by
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  have h2 : (2 : ℝ) ≤ sc.T ^ (999 / 1000 : ℝ) := core_arithmetic_le_lem_5948 sc hT (by norm_num) (by norm_num)
  have hsplit : sc.T = sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (999 / 1000 : ℝ) := by
    rw [← Real.rpow_add val_fld_2864]
    norm_num
  have hp : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg val_fld_2864.le _
  nlinarith

variable {q Q Q' : ℕ} [NeZero q] [NeZero Q] [NeZero Q']

theorem convex_measure_prop_lem_866 {W : towerBound → ZMod Q'} {B : towerBound → ZMod Q} {X : towerBound → ZMod q}
    (h : MatrixLinearNs1134 fun o => (W o, (B o, X o))) :
    MatrixLinearNs1134 W ∧ MatrixLinearNs1134 B ∧ MatrixLinearNs1134 X ∧ MatrixLinearNs1134 (fun o => (B o, X o)) ∧ Indep W (fun o => (B o, X o)) ∧
      Indep X B := by
  have hBX : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B X) := MatrixLinearNs1134.snd (E := W) (E' := mvpoly_poly_eq_lem_28 B X) h
  exact ⟨MatrixLinearNs1134.computable_eq_lem_10 (E := W) (E' := mvpoly_poly_eq_lem_28 B X) h, MatrixLinearNs1134.computable_eq_lem_10 hBX, MatrixLinearNs1134.snd hBX, hBX,
    MatrixLinearNs1134.mvpoly_poly_val_le_lem (E := W) (E' := mvpoly_poly_eq_lem_28 B X) h, (MatrixLinearNs1134.mvpoly_poly_val_le_lem hBX).symm⟩

theorem convex_measure_eq_of_zmod_lem_592 {W : towerBound → ZMod Q'} {B : towerBound → ZMod Q} {X : towerBound → ZMod q}
    (h : MatrixLinearNs1134 fun o => (W o, (B o, X o))) (k : ZMod Q × ZMod q → ZMod Q') :
    MatrixLinearNs1134 (fun o => W o + k (B o, X o)) ∧ Indep (fun o => W o + k (B o, X o)) B := by
  obtain ⟨hW, -, -, -, hi, -⟩ := convex_measure_prop_lem_866 h
  have hs := Indep.wittSubspaceDef_454 hW hi fun z => Equiv.addRight (k z)
  exact ⟨hs.1, hs.2.mono (fun _ _ h => h) fun _ _ h => congrArg Prod.fst h⟩

end ConvexMeasureNs1298

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q Q Q' : ℕ} [NeZero q] [NeZero Q] [NeZero Q'] {a g : ℕ → ℝ → ℝ≥0}

theorem convex_measure_prop_of_log_zmod_lem (h_le_hyp_8424 : ∀ m μ, a m μ ≤ g m μ) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : IsTendstoEqPred20 sc) (CoreArithmeticNs896 : w.ConvexMeasureNs1206 sc Q a) (CoreArithmeticNs2996 : w.ConvexMeasureNs1206 sc Q g)
    (hQ' : (Q : ℝ) * sc.T ^ 10 ≤ Q') (h_log_le_hyp_1100 : Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ)) (h_step_hyp_31160 : w.ConvexMeasureNs1206 sc Q' a)
    {ζ : ZmodLogZmodStruct w sc q a} (hζ : AbsZmodStruct2 ζ) {W : towerBound → ZMod Q'} {B : towerBound → ZMod Q} {X : towerBound → ZMod q}
    (h_step_hyp_17938 : MatrixLinearNs1134 fun o => (W o, (B o, X o))) :
    dist (h_step_hyp_31160.Y (fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q'))) (CoreArithmeticNs2996.Y B) ^ 2 ≤
      dist (CoreArithmeticNs896.Y (fun o => B o + ((X o).val : ZMod Q))) (CoreArithmeticNs2996.Y B) ^ 2 + sc.T ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨-, hB, hX, hBX, -, hXB⟩ := ConvexMeasureNs1298.convex_measure_prop_lem_866 h_step_hyp_17938
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  obtain ⟨hV, h_step_hyp_14024⟩ := ConvexMeasureNs1298.convex_measure_eq_of_zmod_lem_592 h_step_hyp_17938
    fun z : ZMod Q × ZMod q => ((z.2.val : ZMod Q') + (z.1.val : ZMod Q'))
  dsimp only at hV h_step_hyp_14024
  simp only [← add_assoc] at hV h_step_hyp_14024
  have hS : MatrixLinearNs1134 fun o => B o + ((X o).val : ZMod Q) :=
    (Indep.wittSubspaceDef_454 hB (MatrixLinearNs1134.mvpoly_poly_val_le_lem hBX) fun x : ZMod q => Equiv.addRight ((x.val : ZMod Q))).1
  set V := fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q') with h_step_hyp_56340
  set S := fun o => B o + ((X o).val : ZMod Q) with h_step_hyp_43226
  set F := IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B with hF
  have h0 : tensorLiouvilleDef_126 (h_step_hyp_31160.Y V) (CoreArithmeticNs2996.Y B) = 0 :=
    convex_measure_eq_zero_lem_192 h_step_hyp_14024 (convex_measure_mem_lem_406 w.A.prod (h_step_hyp_31160.mean V hV)) (h_step_hyp_31160.fix V hV) (CoreArithmeticNs2996.fix B hB)
  have hn1 := abs_le.mp (CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_of_zmod_lem w h_step_hyp_31160 hV)
  have hn2 := abs_le.mp (CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_of_zmod_lem w CoreArithmeticNs896 hS)
  have diff_on_diff_exists_lem_8 : Real.log Q ≤ sc.T / 2 := h_step_hyp_55370.trans (ConvexMeasureNs1298.convex_measure_le_lem_296 sc hT)
  have h_coeff_eq_hyp_48 : mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X) = S := by
    funext o
    simp [mvpolyPolyDef_12, core_arithmetic_iff_lem_206, h_step_hyp_43226]
  have hc := ζ.cell Q hQ diff_on_diff_exists_lem_8 CoreArithmeticNs896 B X hBX
  rw [h_coeff_eq_hyp_48] at hc
  have h_step_hyp_23252 : ConvexMeasureConeNs14 (ζ.Y X) := convex_measure_mem_lem_406 w.A.prod (ζ.mean X hX)
  have mvpoly_poly_tot_deg_le_lem_206 := (convex_measure_eq_lem_7626 (Z := X) (Z' := B) hXB h_step_hyp_23252 (x' := 0) (fun p _ => by simp)
    (by rwa [convex_measure_eq_lem_2852]) (ζ.fix X hX) (closed_abs_eq_lem_2 X).1.zero (convex_measure_eq_lem_6708 hB.1) (CoreArithmeticNs2996.fix B hB)).2.1
  rw [convex_measure_eq_lem_2438, convex_measure_eq_zero_lem_128, zero_add] at mvpoly_poly_tot_deg_le_lem_206
  have hsup := convex_measure_le_lem_3684 (CoreArithmeticNs2996.Y B) (CoreArithmeticNs896.Y S) F
  have hlip := convex_measure_le_lem_66 (CoreArithmeticNs2996.Y B) (CoreArithmeticNs896.Y S ⊞₂ F) (ζ.Y X ⊞₂ F)
  have hg0 := convex_measure_eq_zero_lem_728 (CoreArithmeticNs2996.Y B)
  have h_le_hyp_9642 := ConvexMeasureNs866.convex_measure_le_of_zmod_lem_172 hT CoreArithmeticNs2996 hB
  have hg : norm_integral_eq_of_measurable_lem (CoreArithmeticNs2996.Y B) ≤ 3 * sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := ConvexMeasureNs1298.core_arithmetic_le_lem_5948 sc hT le_rfl (by norm_num)
    nlinarith [sq_nonneg (norm_integral_eq_of_measurable_lem (CoreArithmeticNs2996.Y B) - 1)]
  have hd : norm_integral_eq_of_measurable_lem (CoreArithmeticNs2996.Y B) * dist (CoreArithmeticNs896.Y S ⊞₂ F) (ζ.Y X ⊞₂ F) ≤ 3 * (sc.T ^ (1 / 1000 : ℝ) / sc.T) := by
    calc norm_integral_eq_of_measurable_lem (CoreArithmeticNs2996.Y B) * dist (CoreArithmeticNs896.Y S ⊞₂ F) (ζ.Y X ⊞₂ F) ≤ norm_integral_eq_of_measurable_lem (CoreArithmeticNs2996.Y B) * (1 / sc.T) :=
          mul_le_mul_of_nonneg_left hc hg0
      _ ≤ 3 * sc.T ^ (1 / 1000 : ℝ) * (1 / sc.T) :=
          mul_le_mul_of_nonneg_right hg (by positivity)
      _ = 3 * (sc.T ^ (1 / 1000 : ℝ) / sc.T) := by ring
  have c1 := convex_measure_eq_lem_500 (CoreArithmeticNs2996.Y B) (ζ.Y X ⊞₂ F)
  have c2 := convex_measure_eq_lem_500 (CoreArithmeticNs2996.Y B) F
  have matrix_linear_eq_lem_12938 := convex_measure_eq_lem_500 (CoreArithmeticNs896.Y S) (CoreArithmeticNs2996.Y B)
  have he := ConvexMeasureNs1298.convex_measure_le_lem_524 sc hT
  have hr := ConvexMeasureNs1298.convex_measure_eq_lem_4906 sc hT
  have hm := ConvexMeasureNs1298.convex_measure_le_lem_4054 sc hT (c := 206) (by norm_num)
  rw [ConvexMeasureNs1298.abs_le_lem_16, ConvexMeasureNs1298.abs_le_lem_16, h0]
  nlinarith

theorem zmod_le_of_log_lem (hQ' : (q : ℝ) * sc.T ^ 10 ≤ Q') (h_log_le_hyp_1100 : Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : IsTendstoEqPred20 sc) (CoreArithmeticNs2996 : w.ConvexMeasureNs1206 sc Q g) (h_step_hyp_31160 : w.ConvexMeasureNs1206 sc Q' a) {ζ : ZmodLogZmodStruct w sc q a}
    (hζ : AbsZmodStruct2 ζ) {W : towerBound → ZMod Q'} {B : towerBound → ZMod Q} {X : towerBound → ZMod q}
    (h_step_hyp_17938 : MatrixLinearNs1134 fun o => (W o, (B o, X o))) :
    dist (h_step_hyp_31160.Y (fun o => W o + ((X o).val : ZMod Q'))) (CoreArithmeticNs2996.Y B) ^ 2 ≤
      dist (ζ.Y X) (CoreArithmeticNs2996.Y B) ^ 2 + sc.T ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨-, hB, hX, -, -, hXB⟩ := ConvexMeasureNs1298.convex_measure_prop_lem_866 h_step_hyp_17938
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by positivity : (0 : ℝ) < 10 ^ 5000) hT.1
  obtain ⟨hV, h_step_hyp_14024⟩ := ConvexMeasureNs1298.convex_measure_eq_of_zmod_lem_592 h_step_hyp_17938 fun z : ZMod Q × ZMod q => ((z.2.val : ZMod Q'))
  dsimp only at hV h_step_hyp_14024
  set V := fun o => W o + ((X o).val : ZMod Q') with h_step_hyp_56340
  have h0 : tensorLiouvilleDef_126 (h_step_hyp_31160.Y V) (CoreArithmeticNs2996.Y B) = 0 :=
    convex_measure_eq_zero_lem_192 h_step_hyp_14024 (convex_measure_mem_lem_406 w.A.prod (h_step_hyp_31160.mean V hV)) (h_step_hyp_31160.fix V hV) (CoreArithmeticNs2996.fix B hB)
  have h1 : tensorLiouvilleDef_126 (ζ.Y X) (CoreArithmeticNs2996.Y B) = 0 :=
    convex_measure_eq_zero_lem_192 hXB (convex_measure_mem_lem_406 w.A.prod (ζ.mean X hX)) (ζ.fix X hX) (CoreArithmeticNs2996.fix B hB)
  have hn1 := abs_le.mp (CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_of_zmod_lem w h_step_hyp_31160 hV)
  have hn2 := abs_le.mp (hζ.finrank_abs_zmod_eq_lem X hX)
  have matrix_linear_le_lem_796 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := ConvexMeasureNs1298.core_arithmetic_le_lem_5948 sc hT le_rfl (by norm_num)
  have hinv : 1 / sc.T ≤ sc.T ^ (1 / 1000 : ℝ) / sc.T := div_le_div_of_nonneg_right matrix_linear_le_lem_796 val_fld_2864.le
  have he := ConvexMeasureNs1298.convex_measure_le_lem_524 sc hT
  have hr := ConvexMeasureNs1298.convex_measure_eq_lem_4906 sc hT
  have hm := ConvexMeasureNs1298.convex_measure_le_lem_4054 sc hT (c := 101) (by norm_num)
  rw [ConvexMeasureNs1298.abs_le_lem_16, ConvexMeasureNs1298.abs_le_lem_16, h0, h1]
  nlinarith

end ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs866
