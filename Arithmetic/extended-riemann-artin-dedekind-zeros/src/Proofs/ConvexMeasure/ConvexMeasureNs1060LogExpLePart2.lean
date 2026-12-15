module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred24
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ConvexMeasureNs508ZmodEq38
public import Proofs.ConvexMeasure.ConvexMeasureNs508Log
public import Proofs.ConvexMeasure.ConvexMeasureNs508ConvexMeasureNs326
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart16
public import Proofs.ConvexMeasure.ConvexMeasureNs1308DerivNormLePart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart26
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1060

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

theorem log_exp_le_lem_188 {S₁ : ℝ} (h : 10 ^ 9 ≤ S₁) : 3 ≤ Real.log S₁ := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have : Real.exp 1 ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he 3
  rw [h3]; linarith

theorem log_le_lem_1078 : Real.log 31622 ≤ 10.4 := by
  have h1 : Real.log 31622 ≤ Real.log (2 ^ 15) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  push_cast at h1; linarith [Real.log_two_lt_d9]

theorem core_arithmetic_le_lem_5544 {c z S₁ h_step_hyp_30626 θ : ℝ} (hcz : 1 ≤ c * z) (h_le_hyp_8990 : c * z ≤ S₁)
    (hS₁ : 10 ^ 9 ≤ S₁) (hδ : 1 / S₁ ≤ h_step_hyp_30626) (h_ne_zero_hyp_2022 : 0 ≤ θ) (hθ : θ ≤ 1) :
    100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / h_step_hyp_30626)) + 10 ≤
        1000 * √(c * z) * Real.log S₁ ∧
      100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / h_step_hyp_30626)) + 10 ≤ S₁ / 2 := by
  have hS0 : 0 < S₁ := by linarith
  have prop_fld_1244 : 0 < h_step_hyp_30626 := lt_of_lt_of_le (by positivity) hδ
  have val_fld_4420 : 3 ≤ Real.log S₁ := log_exp_le_lem_188 hS₁
  set L := Real.log S₁ with hL
  set t := √(c * z) with ht
  have core_arithmetic_eq_lem_1284 : 1 ≤ t := by
    rw [ht, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hcz
  have matrix_linear_exists_lem_1318 : 0 < t := by linarith
  have hs0 : √(2 * (c * z)) = √2 * t := by rw [ht, Real.sqrt_mul (by norm_num)]
  have h_step_hyp_56404 : √2 ≤ 1.5 := by
    calc √2 ≤ √(1.5 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 1.5 := Real.sqrt_sq (by norm_num)
  have h_lt_hyp_1694 : 0 < √2 := by positivity
  have h_log_eq_hyp_6 : Real.log √2 ≤ 0.35 := by
    rw [Real.log_sqrt (by norm_num)]; have := Real.log_two_lt_d9; linarith
  have hu : √S₁ ^ 2 = S₁ := Real.sq_sqrt hS0.le
  have htu : t ≤ √S₁ := Real.sqrt_le_sqrt h_le_hyp_8990
  have h_log_hyp_156 : Real.log t ≤ L / 2 := by
    calc Real.log t ≤ Real.log √S₁ := Real.log_le_log matrix_linear_exists_lem_1318 htu
      _ = L / 2 := by rw [Real.log_sqrt hS0.le]
  have hinv : 1 / h_step_hyp_30626 ≤ S₁ := by
    rw [div_le_iff₀ prop_fld_1244]; rw [div_le_iff₀ hS0] at hδ; linarith
  have hB : 1 + Real.log (√(2 * (c * z)) / h_step_hyp_30626) ≤ 1.35 + 1.5 * L := by
    have h1 : √(2 * (c * z)) / h_step_hyp_30626 ≤ √2 * t * S₁ := by
      rw [hs0, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    have h2 : Real.log (√(2 * (c * z)) / h_step_hyp_30626) ≤ Real.log (√2 * t * S₁) :=
      Real.log_le_log (by rw [hs0]; positivity) h1
    rw [Real.log_mul (by positivity) hS0.ne', Real.log_mul h_lt_hyp_1694.ne' matrix_linear_exists_lem_1318.ne'] at h2
    linarith
  have hK : 100 * (θ + 2) * √(2 * (c * z)) ≤ 450 * t := by
    rw [hs0]
    have : (θ + 2) * √2 ≤ 3 * 1.5 := mul_le_mul (by linarith) h_step_hyp_56404 h_lt_hyp_1694.le (by norm_num)
    nlinarith
  have hK0 : 0 ≤ 100 * (θ + 2) * √(2 * (c * z)) := by positivity
  have h_eq_hyp_1326 : 100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / h_step_hyp_30626)) + 10 ≤
      617.5 * t + 675 * t * L := by
    have e1 := mul_le_mul_of_nonneg_left hB hK0
    have e2 := mul_le_mul_of_nonneg_right hK (by linarith : (0 : ℝ) ≤ 1.35 + 1.5 * L)
    nlinarith
  refine ⟨?_, ?_⟩
  · have : 0 ≤ t * (L - 3) := mul_nonneg matrix_linear_exists_lem_1318.le (by linarith)
    nlinarith
  · set u := √S₁ with hu'
    have hu0 : 31622 ≤ u := by
      rw [hu']
      calc (31622 : ℝ) = √(31622 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ √S₁ := Real.sqrt_le_sqrt (by linarith)
    have h_step_hyp_10218 : L = 2 * Real.log u := by
      rw [hL, hu', Real.log_sqrt hS0.le]; ring
    have h_log_hyp_118 : Real.log u ≤ 9.4 + u / 31622 := by
      have h1 : Real.log u = Real.log 31622 + Real.log (u / 31622) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
      have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < u / 31622)
      have h3 := log_le_lem_1078
      linarith
    have h_le_hyp_4022 : 0 ≤ L := by linarith
    have e1 : 617.5 * t + 675 * t * L ≤ 617.5 * u + 675 * u * L := by
      have := mul_le_mul_of_nonneg_right htu h_le_hyp_4022
      nlinarith
    have e2 : 675 * u * L ≤ 1350 * u * (9.4 + u / 31622) := by
      rw [h_step_hyp_10218]; have := mul_le_mul_of_nonneg_left h_log_hyp_118 (by linarith : (0 : ℝ) ≤ 1350 * u); nlinarith
    have matrix_linear_eq_lem_9940 : 0 ≤ u * (0.4573 * u - 13307.5) := mul_nonneg (by linarith) (by linarith)
    have matrix_linear_eq_lem_662 : S₁ = u ^ 2 := hu.symm
    nlinarith


variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem log_prop_of_prod_lem_4 {S S₁ δ : ℝ} (hr : ConvexMeasureStruct30 S S₁ δ) (θ : ℝ≥0) (h_le_hyp_10488 : (θ : ℝ) ≤ 1) {s : ℝ} (hs : 1 ≤ s)
    (hs₁ : s ≤ S₁) (hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ s ^ 2) {y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))}
    {R D o : ℝ} (hR : R ≤ S₁) (hR' : R + 200 * s * (1 + Real.log (s / δ)) + 10 ≤ S₁)
    (hD : D ≤ S / 10 ^ 9) (h : WittSubspaceNs42 y R D o) :
    WittSubspaceNs42 (ConvexMeasureNs1482.IsZmodZmodPropPred24 θ q' y) (R + 200 * s * (1 + Real.log (s / δ)) + 10)
      (D + 20 * S₁ ^ 6 * Real.log S) (o + 30 * δ) := by
  have hθ : (θ : ℝ) ≤ S₁ := by linarith [hr.prop_fld_2148]
  have hro : ConvexMeasureNs508.ConvexMeasureNs326 S S₁ δ := ⟨hr.prop_fld_2148, hr.prop_fld_560,
    le_trans (one_div_le_one_div_of_le (by linarith [hr.prop_fld_2148]) (by linarith [hr.prop_fld_2148])) hr.prop_fld_1112, hr.prop_fld_2226, hr.coeff_nat_deg_sum_iff_lem⟩
  intro V hV
  obtain ⟨h1, h_step_hyp_1134, hS, prop_fld_1244, hinv, val_fld_1682, -⟩ := hro.core_arithmetic_exists_lem_20
  have hδ := hr.prop_fld_1112
  have hδ1 := hr.prop_fld_2226
  have diff_on_diff_exists_lem_8 := hro.log_le_lem_222
  have h4 := hro.log_le_lem_588
  have hS₁ := hr.prop_fld_2148
  have h_coeff_eq_hyp_48 := convex_measure_eq_lem_5558 (ConvexMeasureNs508.zmod_eq_lem_38 (q := q) q') V hV
  have hV1 : MatrixLinearNs1134 fun o => (V o).1 := convex_measure_eq_lem_5558 matrix_linear_eq_lem_9628 V hV
  have hV2 : MatrixLinearNs1134 fun o => (V o).2 := convex_measure_eq_lem_5558 matrix_linear_eq_lem_9380 V hV
  have polynomial_rings_eq_lem_774 := ConvexMeasureNs508.prod_le_lem_100 q
  have h_step_hyp_41626 := ConvexMeasureNs508.prod_le_lem_100 q'
  have hlq : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) =
      Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) := Real.log_mul (by positivity) (by positivity)
  have h_le_hyp_9356 : 0 ≤ Real.log (∏ α, (q α : ℝ)) := Real.log_nonneg polynomial_rings_eq_lem_774
  have h_log_eq_hyp_10 : 0 ≤ Real.log (∏ α, (q' α : ℝ)) := Real.log_nonneg h_step_hyp_41626
  have val_fld_588 : Loc fun o => (V o).1 := hV.1.comp Prod.fst
  have hZ2 : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  have h_cont_hyp_184 : H (fun o => (V o).1) ≤ s ^ 2 := by
    rw [MatrixLinearNs1134.H hV1, ConvexMeasureNs508.card_prod_zmod_eq_lem]
    linarith
  have h_le_hyp_1604 : H (fun o => (V o).2) ≤ s ^ 2 := by
    rw [MatrixLinearNs1134.H hV2, ConvexMeasureNs508.card_prod_zmod_eq_lem]
    linarith
  have val_fld_5230 : Real.log (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))) ≤ s ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul, ConvexMeasureNs508.card_prod_zmod_eq_lem, ConvexMeasureNs508.card_prod_zmod_eq_lem]
    exact hH
  have h_step_hyp_22640 : 0 ≤ Real.log (s / δ) := Real.log_nonneg (by rw [le_div_iff₀ prop_fld_1244]; linarith)
  have h_ne_zero_hyp_2022 : (0 : ℝ) ≤ θ := NNReal.coe_nonneg θ
  have h_le_hyp_14838 : 0 ≤ (θ : ℝ) * s := mul_nonneg h_ne_zero_hyp_2022 (by linarith)
  have h_le_hyp_3470 : 0 ≤ (θ : ℝ) * s * Real.log (s / δ) := mul_nonneg h_le_hyp_14838 h_step_hyp_22640
  have h_step_hyp_41104 : 0 ≤ s * Real.log (s / δ) := mul_nonneg (by linarith) h_step_hyp_22640
  have h_step_hyp_50992 : 0 ≤ (θ : ℝ) * δ := mul_nonneg h_ne_zero_hyp_2022 prop_fld_1244.le
  have h_le_hyp_8800 : (θ : ℝ) * s ≤ s := by nlinarith
  have h_log_le_hyp_926 : (θ : ℝ) * s * Real.log (s / δ) ≤ s * Real.log (s / δ) := mul_le_mul_of_nonneg_right h_le_hyp_8800 h_step_hyp_22640
  have h_le_hyp_5328 : (θ : ℝ) * δ ≤ δ := by nlinarith
  have h2 : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
  have hη : 1 / (8 * S₁) ≤ δ / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := hδ
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have h_le_hyp_6070 : δ / 8 ≤ 1 := by linarith
  have h_mem_hyp_4296 : 1 / S ≤ δ / 8 := le_trans (one_div_le_one_div_of_le (by positivity) h_step_hyp_1134) hη
  have core_arithmetic_eq_lem_23628 : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have h_step_hyp_6958 : ((2 : ℝ≥0) : ℝ) ≤ S₁ := by rw [h2]; linarith
  have hA1 := ConvexMeasureNs508.log_prop_lem_16 hro (h _ h_coeff_eq_hyp_48) hR (by linarith) θ hθ hZ2 hs hs₁ h_le_hyp_1604 h_mem_hyp_4296 h_le_hyp_6070
  have hA2 := ConvexMeasureNs508.log_prop_lem_16 hro hA1 (by linarith) (by linarith) 2 h_step_hyp_6958 val_fld_588 hs hs₁ h_cont_hyp_184 h_mem_hyp_4296 h_le_hyp_6070
  rw [h2] at hA2
  have val_fld_2980 := ConvexMeasureNs508.log_prop_lem_16 hro hA2 (by linarith) (by linarith) 2 h_step_hyp_6958 hZ2 hs hs₁ h_le_hyp_1604 h_mem_hyp_4296 h_le_hyp_6070
  rw [h2] at val_fld_2980
  have hfix := (convex_measure_prop_lem_130 2 Prod.snd (convex_measure_prop_lem_130 2 Prod.fst (IsZmodZmodPropPred26 θ q' y))).fix V hV
  have val_fld_5760 := ConvexMeasureNs508.log_prop_of_card_lem hro hη h_le_hyp_6070 hV hfix 2 h_step_hyp_6958 hs hs₁ val_fld_5230 val_fld_2980 (by rw [h2]; linarith) (by linarith)
  rw [h2] at val_fld_5760
  have val_fld_918 := ConvexMeasureNs508.log_prop_lem_16 hro val_fld_5760 (by linarith) (by linarith) θ hθ val_fld_588 hs hs₁ h_cont_hyp_184 h_mem_hyp_4296 h_le_hyp_6070
  have h_eq_hyp_4604 := (convex_measure_prop_lem_130 θ Prod.fst (ideal_exists_lem 2 Prod.fst Prod.snd (IsZmodZmodPropPred26 θ q' y))).fix V hV
  have h_le_hyp_15290 := ConvexMeasureNs508.log_prop_of_card_lem hro hη h_le_hyp_6070 hV h_eq_hyp_4604 θ hθ hs hs₁ val_fld_5230 val_fld_918 (by linarith) (by linarith)
  exact CombinatoricsGraphNs232.ConvexMeasureNs14.mono _ h_le_hyp_15290 (by linarith) (by linarith) (by linarith)

theorem convex_measure_eq_of_zmod_lem_302 {κ : Type} [Fintype κ] [DecidableEq κ] {m : κ → ℕ} [∀ k, NeZero (m k)]
    {X : towerBound → ∀ k, ZMod (m k)} (hX : MatrixLinearNs1134 X) : CombinatoricsGraphNs454 fun k o => X o k := by
  refine ⟨fun k => (AnalyticZeroFree.convex_measure_prop_of_zmod_lem_206 (X := fun k o => X o k) hX k).1, fun c => ?_⟩
  have h1 : card_abs_prod_le_lem (fun ω => ∀ k, X ω k = c k) = 1 / Fintype.card (∀ k, ZMod (m k)) := by
    rw [← hX.2 c]
    congr 1
    funext ω
    exact propext funext_iff.symm
  have h2 : ∀ k, card_abs_prod_le_lem (fun ω => X ω k = c k) = 1 / (m k : ℝ) := by
    intro k
    rw [(AnalyticZeroFree.convex_measure_prop_of_zmod_lem_206 (X := fun k o => X o k) hX k).2 (c k), ZMod.card]
  rw [h1, Finset.prod_congr rfl fun k _ => h2 k, Fintype.card_pi]
  simp [ZMod.card]

theorem zmod_eq_lem_548 (A : ∀ α, ConvexMeasureNs1988 w (ZMod (q α))) (B : ∀ α, ConvexMeasureNs1988 w (ZMod (q' α))) :
    MatrixLinearExpansionNs (tensorLiouvilleDef_10 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (MatrixLinearNs370.convex_measure_eq_lem_4216 _)
        (ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 A) (ConvexMeasureNs1988.coreArithmeticDef_34 B)))
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun s => Sum.rec (motive := fun s => ConvexMeasureNs1988 w (ZMod (Sum.elim q q' s))) A B s) 0 := by
  intro X hX
  have h_step_hyp_7792 : ∀ s, MatrixLinearNs1134 fun o => X o s := fun s => AnalyticZeroFree.convex_measure_prop_of_zmod_lem_206 (X := fun s o => X o s) hX s
  obtain ⟨𝒦, h_step_hyp_13302, hmem, -⟩ := convex_measure_mem_lem_294 (W := w.A.toConvexMeasureNs210) (convex_measure_eq_of_zmod_lem_302 hX)
    (x := fun s => (Sum.rec (motive := fun s => ConvexMeasureNs1988 w (ZMod (Sum.elim q q' s))) A B s).Y fun o => X o s)
    (fun s => ⟨convex_measure_eq_lem_3976 ((Sum.rec (motive := fun s => ConvexMeasureNs1988 w (ZMod (Sum.elim q q' s))) A B s).mean _ (h_step_hyp_7792 s)),
      (Sum.rec (motive := fun s => ConvexMeasureNs1988 w (ZMod (Sum.elim q q' s))) A B s).fix _ (h_step_hyp_7792 s)⟩)
  have huniv : (Finset.univ : Finset (σ ⊕ σ)) =
      Finset.univ.map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr := by
    ext x
    cases x <;> simp
  have key : (ConvexMeasureNs1988.coreArithmeticDef_34 fun s => Sum.rec (motive := fun s => ConvexMeasureNs1988 w (ZMod (Sum.elim q q' s))) A B s).Y X =
      (tensorLiouvilleDef_10 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (MatrixLinearNs370.convex_measure_eq_lem_4216 _)
        (ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 A) (ConvexMeasureNs1988.coreArithmeticDef_34 B))).Y X := by
    change core_arithmetic_prop_lem_1546 Finset.univ (fun s => (Sum.rec (motive := fun s => ConvexMeasureNs1988 w (ZMod (Sum.elim q q' s))) A B s).Y
        fun o => X o s) =
      core_arithmetic_prop_lem_1546 Finset.univ (fun α => (A α).Y fun o => X o (Sum.inl α)) ⊞₂
        core_arithmetic_prop_lem_1546 Finset.univ (fun α => (B α).Y fun o => X o (Sum.inr α))
    rw [huniv, CoreArithmeticNs3666.CoreArithmeticNs488.core_arithmetic_eq_of_disjoint_lem_6 h_step_hyp_13302 (Finset.disjoint_map_inl_map_inr _ _) (fun i _ => hmem i),
      CoreArithmeticNs3666.CoreArithmeticNs488.core_arithmetic_eq_lem_5520 h_step_hyp_13302 _ (fun i _ => hmem (Function.Embedding.inl i)),
      CoreArithmeticNs3666.CoreArithmeticNs488.core_arithmetic_eq_lem_5520 h_step_hyp_13302 _ (fun i _ => hmem (Function.Embedding.inr i))]
    rfl
  rw [← key, dist_self]

end ArtinDedekindLSeries.ConvexMeasureNs1060
