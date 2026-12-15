module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasure74
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodLeLog
public import Proofs.ConvexMeasure.ConvexMeasureConeNs20ConeConvexMeasureLe
public import Proofs.ConvexMeasure.ArtinGaloisNs764ConvexMeasureEq
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic2Part2
import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
import Proofs.ConvexMeasure.ConvexMeasureNs878ConvexMeasureBijPart2
import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsVarConvexMeasureExistsPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs518

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

theorem convex_measure_le_lem_1774 {T v N : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (abs_sum_le_lem_246 : 0 ≤ v) (val_fld_4070 : 0 ≤ N)
    (hN : N ^ 2 ≤ T ^ (1 / 1000 : ℝ) + 1 / T)
    (core_arithmetic_eq_lem_15176 : v ^ 2 ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) * (v + T ^ (-((1 / 3 : ℝ) ^ 2))) +
      N * T ^ (-((1 / 3 : ℝ) ^ 2))) :
    v ≤ T ^ (-(1 / 20 : ℝ)) := by
  have h_le_hyp_10212 : (19 : ℝ) ^ (100 : ℕ) ≤ T :=
    ((show (19 : ℝ) ^ (100 : ℕ) ≤ 10 ^ (200 : ℕ) by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hT
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  clear hT
  have val_fld_2864 : (0 : ℝ) < T := lt_of_lt_of_le one_pos val_fld_5822
  have h_eq_hyp_1574 : (19 : ℝ) ≤ T ^ (1 / 100 : ℝ) := by
    have h : ((19 : ℝ) ^ (100 : ℕ)) ^ (1 / 100 : ℝ) ≤ T ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h_le_hyp_10212 (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  clear h_le_hyp_10212
  have h_step_hyp_22132 : T ^ (1 / 100 : ℝ) * T ^ (-((1 / 3 : ℝ) ^ 2)) ≤ T ^ (-(1 / 20 : ℝ)) := by
    rw [← Real.rpow_add val_fld_2864]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_step_hyp_39282 : T ^ (1 / 100 : ℝ) * (T ^ (1 / 1000 : ℝ) * T ^ (-((1 / 3 : ℝ) ^ 2))) ≤
      (T ^ (-(1 / 20 : ℝ))) ^ 2 := by
    rw [show (T ^ (-(1 / 20 : ℝ))) ^ 2 = T ^ (-(1 / 10 : ℝ)) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]; norm_num]
    rw [← Real.rpow_add val_fld_2864, ← Real.rpow_add val_fld_2864]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  set e := T ^ (-((1 / 3 : ℝ) ^ 2)) with he
  set t := T ^ (-(1 / 20 : ℝ)) with ht
  set P := T ^ (1 / 1000 : ℝ) with hP
  set κ := T ^ (1 / 100 : ℝ) with hκ
  have he0 : 0 ≤ e := by positivity
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by positivity
  have hP1 : 1 ≤ P := Real.one_le_rpow val_fld_5822 (by norm_num)
  have he1 : e ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (by norm_num)
  have h_step_hyp_53286 : 1 / T ≤ 1 := by rw [div_le_one val_fld_2864]; exact val_fld_5822
  have h_eq_zero_hyp_4 : N ≤ P + 1 := by nlinarith
  have h_le_hyp_4236 : 0 ≤ P * e := by positivity
  have h_le_hyp_12750 : 19 * e ≤ t := le_trans (mul_le_mul_of_nonneg_right h_eq_hyp_1574 he0) h_step_hyp_22132
  have core_arithmetic_eq_lem_23628 : 19 * (P * e) ≤ t ^ 2 := le_trans (mul_le_mul_of_nonneg_right h_eq_hyp_1574 h_le_hyp_4236) h_step_hyp_39282
  have hNe : N * e ≤ (P + 1) * e := mul_le_mul_of_nonneg_right h_eq_zero_hyp_4 he0
  have hee : e * e ≤ P * e := mul_le_mul_of_nonneg_right (he1.trans hP1) he0
  have h_le_hyp_11306 : e ≤ P * e := le_mul_of_one_le_left he0 hP1
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : e * v ≤ t / 19 * v := mul_le_mul_of_nonneg_right (by linarith) abs_sum_le_lem_246
  have hv' : v ^ 2 ≤ t / 19 * v + 3 * t ^ 2 / 19 := by nlinarith
  by_contra hlt
  push_neg at hlt
  have hpos : 0 < (v - t) * (v + 18 * t / 19) := mul_pos (by linarith) (by linarith)
  nlinarith

theorem log_exists_lem_52 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q']
    [NeZero Q] [NeZero Q₂] {b : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}, IsTendstoEqPred20 sc → θ ≤ 1 → (∀ m μ, b m μ ≤ θ) → q' ∣ q →
    (q' : ℝ) * sc.T ^ c ≤ q → (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
    (Q : ℝ) * sc.T ^ 10 ≤ Q₂ → Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w.ConvexMeasureNs1206 sc Q b) → Nonempty (w.ConvexMeasureNs1206 sc Q₂ b) → (∃ ζ' : ZmodLogZmodStruct w sc q' b, AbsZmodStruct2 ζ') →
    ∀ {h_step_hyp_9794 : ZmodLogZmodStruct w sc q b}, AbsZmodStruct2 h_step_hyp_9794 → ∀ X : towerBound → ZMod q, MatrixLinearNs1134 X →
      norm_integral_eq_of_measurable_lem ((card_prop_lem_8 θ h_step_hyp_9794.toConvexMeasureNs1988).Y X) ≤ sc.T ^ (-(1 / 20 : ℝ)) := by
  refine ⟨4, ?_⟩
  intro w sc q q' Q Q₂ _ _ _ _ b θ hT hθ h_step_hyp_57340 _hdvd hq' hQ h_step_hyp_55370 hQ₂ h_log_le_hyp_482 ⟨J⟩ ⟨J₂⟩ ⟨ζ', hζ'⟩ h_step_hyp_9794 h_mem_hyp_2364 X hX
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have he0 : 0 ≤ tendstoDef sc 2 := Real.rpow_nonneg (by linarith) _
  obtain ⟨X', h_step_hyp_52712⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs764.convex_measure_eq_lem_214 (Θ := ZMod q') X hX
  have h_step_hyp_29742 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X X') := h_step_hyp_52712
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z : towerBound → ZMod q, Z = fun o => X o - (((X' o).val : ℕ) : ZMod q) := ⟨_, rfl⟩
  have h_step_hyp_8460 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z X') := by
    convert MatrixLinearNs1134.matrix_linear_eq_lem_2346 h_step_hyp_29742 (fun d : ZMod q' => -(((d.val : ℕ)) : ZMod q)) using 2
    rw [IsConvexMeasureExistsPred82]
    funext o
    simp [sub_eq_add_neg]
  have h_step_hyp_21332 : MatrixLinearNs1134 Z := h_step_hyp_8460.computable_eq_lem_10
  have h_step_hyp_15522 : MatrixLinearNs1134 X' := h_step_hyp_8460.snd
  have h_step_hyp_43800 : PlacedTensorLiouville.MatrixLinearNs370.Indep Z X' := h_step_hyp_8460.mvpoly_poly_val_le_lem
  have h_step_hyp_9800 : PlacedTensorLiouville.MatrixLinearNs370.Indep X X' := h_step_hyp_29742.mvpoly_poly_val_le_lem
  have hXZ : (fun o => Z o + (((X' o).val : ℕ) : ZMod q)) = X := by
    funext o
    simp [IsConvexMeasureExistsPred82]
  have h_coeff_eq_hyp_48 : mvpolyPolyDef_12 Z ((fun d : ZMod q' => ((d.val : ℕ) : ℤ)) ∘ X') = X := by
    funext o
    simp [mvpolyPolyDef_12, IsConvexMeasureExistsPred82]
  have h_step_hyp_25678 : (q' : ℝ) ≤ q :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ val_fld_5822)).trans hq'
  have h_step_hyp_4534 : (q : ℝ) ≤ Q := (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ val_fld_5822)).trans hQ
  have h_ne_zero_hyp_1986 : (0 : ℝ) < q' := Nat.cast_pos.2 (NeZero.pos q')
  have hH : H X' ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [h_step_hyp_15522.H, ZMod.card]
    exact (Real.log_le_log h_ne_zero_hyp_1986 (h_step_hyp_25678.trans h_step_hyp_4534)).trans h_step_hyp_55370
  have hκ : ∀ d : ZMod q', |(((fun d : ZMod q' => ((d.val : ℕ) : ℤ)) d : ℤ) : ℝ)| * sc.T ^ 4 ≤ q := by
    intro d
    have hd : (d.val : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt d).le
    simp only [Int.cast_natCast, Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_right hd (by positivity)).trans hq'
  have hfX : ConvexMeasureConeNs2 X (h_step_hyp_9794.Y X) := h_step_hyp_9794.fix X hX
  have h_lin_indep_hyp_18 : ConvexMeasureConeNs2 Z (h_step_hyp_9794.Y Z) := h_step_hyp_9794.fix Z h_step_hyp_21332
  have h_step_hyp_1738 : ConvexMeasureConeNs2 X' (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') := (closed_abs_eq_lem_2 X').1.smul θ _ (convex_measure_eq_lem_6708 h_step_hyp_15522.1)
  have hfst : ∀ {Γ Δ : Type} (E : towerBound → Γ) (E' : towerBound → Δ), IsConvexMeasureEqPred184 E (mvpoly_poly_eq_lem_28 E E') :=
    fun E E' ω ω' h => congrArg Prod.fst h
  have hsnd : ∀ {Γ Δ : Type} (E : towerBound → Γ) (E' : towerBound → Δ), IsConvexMeasureEqPred184 E' (mvpoly_poly_eq_lem_28 E E') :=
    fun E E' ω ω' h => congrArg Prod.snd h
  have h_step_hyp_56738 : ConvexMeasureNs956 (h_step_hyp_9794.Y X ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') :=
    ConvexMeasureConeNs2.convex_measure_eq_lem_7594 ((closed_abs_eq_lem_2 (mvpoly_poly_eq_lem_28 X X')).1.box _ (hfX.mono (hfst X X')) _ (h_step_hyp_1738.mono (hsnd X X'))) h_step_hyp_29742.1
  have h_step_hyp_57542 : ConvexMeasureNs956 (h_step_hyp_9794.Y Z ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') :=
    ConvexMeasureConeNs2.convex_measure_eq_lem_7594 ((closed_abs_eq_lem_2 (mvpoly_poly_eq_lem_28 Z X')).1.box _ (h_lin_indep_hyp_18.mono (hfst Z X')) _ (h_step_hyp_1738.mono (hsnd Z X'))) h_step_hyp_8460.1
  have h1 := convex_measure_prop_of_log_zmod_lem_14 (ζ := h_step_hyp_9794) (θ := θ) h_step_hyp_57340 hθ hQ h_step_hyp_55370 hT J hQ₂ h_log_le_hyp_482 J₂ h_mem_hyp_2364 h_step_hyp_15522.1 h_step_hyp_15522 hH h_step_hyp_21332 h_step_hyp_43800
    (fun d : ZMod q' => ((d.val : ℕ) : ℤ)) hκ
  rw [h_coeff_eq_hyp_48] at h1
  have h_subset_hyp_160 : core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (h_step_hyp_9794.Y X ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') =
      core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (h_step_hyp_9794.Y X) := by
    rw [convex_measure_eq_lem_5090, convex_measure_eq_lem_570 h_step_hyp_15522 h_step_hyp_9800.symm hfX le_rfl, tsub_self, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_eq_lem_5090, CoreArithmeticNs3666.convex_measure_eq_lem_2852]
  have h_eq_hyp_2230 : core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (h_step_hyp_9794.Y Z ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') =
      core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (h_step_hyp_9794.Y Z) := by
    rw [convex_measure_eq_lem_5090, convex_measure_eq_lem_570 h_step_hyp_15522 h_step_hyp_43800.symm h_lin_indep_hyp_18 le_rfl, tsub_self, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_eq_lem_5090, CoreArithmeticNs3666.convex_measure_eq_lem_2852]
  have core_arithmetic_eq_lem_3242 : dist (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (h_step_hyp_9794.Y X)) (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (h_step_hyp_9794.Y Z)) ≤ tendstoDef sc 2 := by
    have h := convex_measure_le_lem_2350 h_step_hyp_56738 h_step_hyp_57542 θ
    rw [h_subset_hyp_160, h_eq_hyp_2230] at h
    exact h.trans h1
  have hfu : ConvexMeasureConeNs2 Z (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (h_step_hyp_9794.Y Z)) := convex_measure_le_lem_1146 h_step_hyp_21332.1 h_lin_indep_hyp_18 θ
  have hcell := zmod_le_of_log_lem_4 (ζ := h_step_hyp_9794) (ζ' := ζ') hq' hQ h_step_hyp_55370 hT J h_mem_hyp_2364 hζ' h_step_hyp_8460
  rw [hXZ] at hcell
  have hind : tensorLiouvilleDef_126 (ζ'.Y X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (h_step_hyp_9794.Y Z)) =
      tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (h_step_hyp_9794.Y Z)) :=
    CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_4000 h_step_hyp_43800.symm (convex_measure_mem_lem_406 w.A.prod (ζ'.mean X' h_step_hyp_15522)) (ζ'.fix X' h_step_hyp_15522)
      (convex_measure_eq_lem_6708 h_step_hyp_21332.1) hfu
  have prod_prop_lem := convex_measure_le_lem_3684 (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (h_step_hyp_9794.Y Z)) (h_step_hyp_9794.Y X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z)
  rw [convex_measure_eq_lem_500 _ (h_step_hyp_9794.Y X), convex_measure_eq_lem_500 _ (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z), convex_measure_eq_lem_500 _ (h_step_hyp_9794.Y X ⊞₂ _)] at prod_prop_lem
  have norm_le_lem_540 := convex_measure_le_lem_486 (h_step_hyp_9794.Y X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) (ζ'.Y X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z)
    (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (h_step_hyp_9794.Y Z)) 0
  rw [convex_measure_eq_zero_lem_128, convex_measure_eq_zero_lem_128] at norm_le_lem_540
  have h_le_hyp_14736 : 0 ≤ dist (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (h_step_hyp_9794.Y Z)) 0 := dist_nonneg
  have matrix_linear_eq_zero_lem_508 := mul_le_mul_of_nonneg_right hcell h_le_hyp_14736
  have h2 : tensorLiouvilleDef_126 (h_step_hyp_9794.Y X) (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (h_step_hyp_9794.Y Z)) ≤
      tendstoDef sc 2 * dist (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (h_step_hyp_9794.Y Z)) 0 := by
    linarith
  obtain ⟨B, hB⟩ := CombinatoricsGraphVarNs.matrix_linear_eq_lem_10900 hX
  have hfw : ConvexMeasureConeNs2 X (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (h_step_hyp_9794.Y X)) := convex_measure_le_lem_1146 hX.1 hfX θ
  have h_step_hyp_38742 : ConvexMeasureNs956 (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (h_step_hyp_9794.Y X)) := ConvexMeasureConeNs2.convex_measure_eq_lem_7594 hfw hX.1
  have hpc := convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 X).1 (closed_abs_eq_lem_2 X).2 (h_step_hyp_9794.Y X ⊞₂ θ • B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210)
  have core_arithmetic_exists_lem_718 : tensorLiouvilleDef_126 (h_step_hyp_9794.Y X ⊞₂ θ • B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (h_step_hyp_9794.Y X)) =
      norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (h_step_hyp_9794.Y X)) ^ 2 := by
    rw [abs_le_lem_1736 hB hfX θ]
    exact hpc.2.1
  have complex_analytic_eq_lem_858 : B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210 ⊞₂ B.top w.A.toConvexMeasureNs210 = 0 := by
    rw [convex_measure_eq_lem_5090]
    exact WittSubspaceNs122.matrix_linear_eq_lem_3368 B
  have hp : ConvexMeasureNs1122 (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) (B.top w.A.toConvexMeasureNs210) (h_step_hyp_9794.Y X) := by
    have h := ConvexMeasureNs878.convex_measure_eq_zero_lem_62 (W := w.A.toConvexMeasureNs210) (ConvexMeasureNs878.convex_measure_eq_lem_4428 hB hfX)
    show _ + _ = 0
    exact (add_comm _ _).trans h
  have hsplit := (ConvexMeasureNs1122.convex_measure_eq_lem_7110 complex_analytic_eq_lem_858 hp 0 θ).2
  rw [zero_add, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, CoreArithmeticNs3666.convex_measure_eq_lem_2852] at hsplit
  have h_le_hyp_14574 : 0 ≤ tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (h_step_hyp_9794.Y X)) :=
    convex_measure_le_lem_1746 convex_measure_eq_lem_1964 convex_measure_eq_lem_2336 hX h_step_hyp_38742
  have h3 : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (h_step_hyp_9794.Y X)) ^ 2 ≤ tensorLiouvilleDef_126 (h_step_hyp_9794.Y X) (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (h_step_hyp_9794.Y X)) := by
    have hb := convex_measure_le_lem_3684 (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (h_step_hyp_9794.Y X)) (h_step_hyp_9794.Y X ⊞₂ θ • B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210)
      (θ • B.top w.A.toConvexMeasureNs210)
    rw [hsplit, convex_measure_eq_lem_500 _ (h_step_hyp_9794.Y X ⊞₂ θ • B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210), core_arithmetic_exists_lem_718, convex_measure_eq_lem_500 _ (θ • B.top w.A.toConvexMeasureNs210),
      convex_measure_eq_lem_1146, WittSubspaceNs122.Is.top (W := w.A.toConvexMeasureNs210) hB, convex_measure_eq_lem_500 _ (h_step_hyp_9794.Y X)] at hb
    nlinarith [mul_nonneg θ.coe_nonneg h_le_hyp_14574]
  have hq3 := convex_measure_le_lem_486 (h_step_hyp_9794.Y X) 0 (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (h_step_hyp_9794.Y X)) (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (h_step_hyp_9794.Y Z))
  rw [convex_measure_eq_zero_lem_578, convex_measure_eq_zero_lem_578] at hq3
  have h_eq_hyp_6180 : dist (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (h_step_hyp_9794.Y Z)) 0 ≤
      dist (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (h_step_hyp_9794.Y X)) (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (h_step_hyp_9794.Y Z)) +
        dist (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (h_step_hyp_9794.Y X)) 0 := by
    linarith [dist_triangle (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (h_step_hyp_9794.Y Z)) (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (h_step_hyp_9794.Y X)) 0,
      dist_comm (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (h_step_hyp_9794.Y Z)) (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (h_step_hyp_9794.Y X))]
  have val_fld_4070 : 0 ≤ dist (h_step_hyp_9794.Y X) 0 := dist_nonneg
  have hw0 : 0 ≤ dist (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (h_step_hyp_9794.Y X)) 0 := dist_nonneg
  have prop_fld_212 := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_3242 val_fld_4070
  have h_le_hyp_3382 := mul_le_mul_of_nonneg_left (add_le_add_left core_arithmetic_eq_lem_3242 (dist (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (h_step_hyp_9794.Y X)) 0)) he0
  have h_dvd_hyp_100 := mul_le_mul_of_nonneg_left h_eq_hyp_6180 he0
  have core_arithmetic_eq_lem_15176 : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (h_step_hyp_9794.Y X)) ^ 2 ≤
      tendstoDef sc 2 * (norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (h_step_hyp_9794.Y X)) + tendstoDef sc 2) + norm_integral_eq_of_measurable_lem (h_step_hyp_9794.Y X) * tendstoDef sc 2 := by
    show dist _ 0 ^ 2 ≤ tendstoDef sc 2 * (dist _ 0 + tendstoDef sc 2) + dist (h_step_hyp_9794.Y X) 0 * tendstoDef sc 2
    change norm_integral_eq_of_measurable_lem _ ^ 2 ≤ _ at h3
    change dist _ 0 ^ 2 ≤ _ at h3
    linarith
  obtain ⟨Y₀, h_mem_hyp_3916⟩ := ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs764.convex_measure_eq_lem_214 (Θ := ZMod Q) X hX
  have hg := (ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureConeNs20.log_le_of_zmod_lem_12 J (MatrixLinearNs1134.snd (h_mem_hyp_3916 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y₀)))).trans hT.2.1
  have hN : norm_integral_eq_of_measurable_lem (h_step_hyp_9794.Y X) ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) + 1 / sc.T := by
    have := (abs_le.1 (h_mem_hyp_2364.finrank_abs_zmod_eq_lem X hX)).2
    linarith
  exact convex_measure_le_lem_1774 hT.1 (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) hN core_arithmetic_eq_lem_15176

end ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs518
