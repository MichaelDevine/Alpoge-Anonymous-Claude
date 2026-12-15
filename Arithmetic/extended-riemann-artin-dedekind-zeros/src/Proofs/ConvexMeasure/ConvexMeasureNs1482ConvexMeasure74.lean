module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLogPart2
public import Proofs.ConvexMeasure.ArtinGaloisNs1792ConvexMeasureLe
public import Proofs.ConvexMeasure.ArtinGaloisNs1792ConvexMeasureEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.ConvexMeasure.MatrixLinearNs370FramesSurjectivePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

theorem convex_measure_prop_lem_74 {Γ Δ' : Type} [Fintype Γ] [Fintype Δ'] {act : Γ → Δ' → Γ} {ξ : ConvexMeasureNs1988 w Γ} {y y' : ConvexMeasureNs1988 w Δ'}
    {δ : ℝ} (h : Le act ξ y δ) (hy : ∀ V, y.Y V = y'.Y V) : Le act ξ y' δ :=
  ⟨h.1, fun A V h_step_hyp_1986 => by rw [← hy V]; exact h.2 A V h_step_hyp_1986⟩

theorem log_le_of_zmod_lem_16 {Q' : ℕ} [NeZero Q'] (J : w.ConvexMeasureNs1206 sc Q' a) (hX : ∃ X : towerBound → ZMod Q', MatrixLinearNs1134 X) :
    sumIntegralDef sc.n a a ≤ sc.n * Real.log sc.Y := by
  obtain ⟨X, hX⟩ := hX
  obtain ⟨P, h_step_hyp_36616, _⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists sc.ω (J.names X hX) sc.abs_le_lem_196
  have h7 := sc.ω.prop_fld_2172 P h_step_hyp_36616
  have hlo : sc.lo ≤ (P : ℝ) := (sc.computable_exists_lem_38 P h_step_hyp_36616).1
  have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P h_step_hyp_36616).2
  have h_le_hyp_11368 : 1 ≤ sc.Y := by
    have : (7 : ℝ) ≤ P := by exact_mod_cast h7
    linarith
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
    ⟨(J.supp m μ h).1, by linarith [(J.supp m μ h).2]⟩
  exact log_le_of_measurable_lem_4 J.convex_measure_eq_lem_2594.1 J.le_one h_le_hyp_11368 hs

theorem zmod_eq_lem_820 {Δ : Type} [Fintype Δ] (κ : Δ → ℤ) :
    CoreArithmeticNs118 fun v : ZMod q × Δ => v.1 + ((κ v.2 : ℤ) : ZMod q) := by
  intro c
  have e : {v : ZMod q × Δ // v.1 + ((κ v.2 : ℤ) : ZMod q) = c} ≃ Δ :=
    { toFun := fun v => v.1.2
      invFun := fun d => ⟨(c - ((κ d : ℤ) : ZMod q), d), by simp⟩
      left_inv := fun v => by
        obtain ⟨⟨x, d⟩, core_arithmetic_eq_lem_15176⟩ := v
        ext <;> simp [← core_arithmetic_eq_lem_15176]
      right_inv := fun d => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, mul_comm]

theorem convex_measure_eq_zero_lem_270 {T : ℝ} (hT : 0 < T) (r : ℝ) : (T ^ r) ^ 2 = T ^ (2 * r) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]
  ring_nf

theorem convex_measure_le_lem_2314 {X' : Type*} [MetricSpace X'] [CoreArithmeticNs3666 X'] [CoreArithmeticNs176 X'] {x F : X'} {θ : ℝ≥0}
    (h_le_hyp_10488 : θ ≤ 1) (hip : tensorLiouvilleDef_126 x F = 0) {N T : ℝ} (hT : 0 < T) (hx : norm_integral_eq_of_measurable_lem x ^ 2 ≤ N) (hF : norm_integral_eq_of_measurable_lem F ^ 2 ≤ N)
    (hN : 2 * N ≤ T) : norm_integral_eq_of_measurable_lem (x ⊞₂ θ • F) ≤ T ^ (1 / 2 : ℝ) := by
  have h_ne_zero_hyp_2022 : (0 : ℝ) ≤ θ := θ.2
  have h_lt_hyp_768 : (θ : ℝ) ≤ 1 := by exact_mod_cast h_le_hyp_10488
  have h_step_hyp_16452 : (θ : ℝ) ^ 2 ≤ 1 := by nlinarith
  have h_step_hyp_52620 := mul_le_mul h_step_hyp_16452 hF (sq_nonneg _) zero_le_one
  have hs0 : 0 ≤ T ^ (1 / 2 : ℝ) := Real.rpow_nonneg hT.le _
  have det_eq_lem_132 : (T ^ (1 / 2 : ℝ)) ^ 2 = T := by rw [convex_measure_eq_zero_lem_270 hT]; norm_num
  have hsq : norm_integral_eq_of_measurable_lem (x ⊞₂ θ • F) ^ 2 ≤ (T ^ (1 / 2 : ℝ)) ^ 2 := by
    rw [det_eq_lem_132, convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, hip, mul_zero, mul_zero, add_zero, mul_pow]
    nlinarith
  exact (pow_le_pow_iff_left₀ (convex_measure_eq_zero_lem_728 _) hs0 two_ne_zero).1 hsq

theorem convex_measure_le_lem_2936 (hT : IsTendstoEqPred20 sc) :
    2 / sc.T + 2 * tendstoDef sc 1 + 80 * (tendstoDef sc 1 * sc.T ^ (1 / 2000 : ℝ)) ≤ tendstoDef sc 2 ^ 2 := by
  have val_fld_2864 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have val_fld_5822 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) val_fld_2864
  have h_lt_hyp_1728 : 0 < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have he1 : tendstoDef sc 1 = sc.T ^ (-(1 / 3) : ℝ) := by simp only [tendstoDef]; norm_num
  have matrix_linear_eq_lem_6442 : tendstoDef sc 2 = sc.T ^ (-(1 / 9) : ℝ) := by simp only [tendstoDef]; norm_num
  have hE : tendstoDef sc 1 * sc.T ^ (1 / 2000 : ℝ) = sc.T ^ (-(1 / 3) + 1 / 2000 : ℝ) := by
    rw [he1, ← Real.rpow_add h_lt_hyp_1728]
  have h_le_hyp_12162 : 1 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.one_le_rpow val_fld_5822 (by norm_num)
  have h_le_hyp_544 : 1 / sc.T ≤ tendstoDef sc 1 * sc.T ^ (1 / 2000 : ℝ) := by
    rw [hE, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_le_hyp_5614 : tendstoDef sc 1 ≤ tendstoDef sc 1 * sc.T ^ (1 / 2000 : ℝ) :=
    le_mul_of_one_le_right (by rw [he1]; exact Real.rpow_nonneg h_lt_hyp_1728.le _) h_le_hyp_12162
  have h_sum_mem_hyp_106 : (84 : ℝ) ≤ sc.T ^ (1991 / 18000 : ℝ) := by
    have hb : (84 : ℝ) ^ 10 ≤ sc.T := by
      have h1 : (84 : ℝ) ^ 10 ≤ 10 ^ 20 := by norm_num
      have h2 : (10 : ℝ) ^ 20 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      exact h1.trans (h2.trans val_fld_2864)
    have hr := Real.rpow_le_rpow (by positivity) hb (by norm_num : (0 : ℝ) ≤ 1 / 10)
    have h_eq_hyp_4648 : ((84 : ℝ) ^ 10) ^ ((1 : ℝ) / 10) = 84 := by
      rw [show ((1 : ℝ) / 10) = ((10 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    rw [h_eq_hyp_4648] at hr
    exact hr.trans (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num))
  have hsplit : tendstoDef sc 2 ^ 2 = sc.T ^ (1991 / 18000 : ℝ) * (tendstoDef sc 1 * sc.T ^ (1 / 2000 : ℝ)) := by
    rw [hE, ← Real.rpow_add h_lt_hyp_1728, matrix_linear_eq_lem_6442, convex_measure_eq_zero_lem_270 h_lt_hyp_1728]; norm_num
  have hEpos : 0 ≤ tendstoDef sc 1 * sc.T ^ (1 / 2000 : ℝ) := by rw [hE]; exact Real.rpow_nonneg h_lt_hyp_1728.le _
  rw [hsplit]
  have h_step_hyp_50432 : 2 / sc.T = 2 * (1 / sc.T) := by ring
  linarith only [h_step_hyp_50432, h_le_hyp_544, h_le_hyp_5614, mul_le_mul_of_nonneg_right h_sum_mem_hyp_106 hEpos]

theorem convex_measure_prop_of_log_zmod_lem_14 {θ : ℝ≥0} (h_le_hyp_5112 : ∀ m μ, a m μ ≤ θ) (h_le_hyp_10488 : θ ≤ 1) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : IsTendstoEqPred20 sc) (_J : w.ConvexMeasureNs1206 sc Q a)
    {Q₂ : ℕ} [NeZero Q₂] (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (h_log_le_hyp_482 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ)) (h_step_hyp_13320 : w.ConvexMeasureNs1206 sc Q₂ a) {ζ : ZmodLogZmodStruct w sc q a} (hζ : AbsZmodStruct2 ζ)
    {Δ : Type} [Fintype Δ] {β : towerBound → Δ} (hβ : Loc β) (h_step_hyp_34230 : MatrixLinearNs1134 β) (hH : H β ≤ sc.T ^ (1 / 1000 : ℝ)) {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X)
    (h_step_hyp_16986 : Indep X β) (κ : Δ → ℤ) (hκ : ∀ d, |(κ d : ℝ)| * sc.T ^ 4 ≤ q) :
    dist (ζ.Y (mvpolyPolyDef_12 X (κ ∘ β)) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 β) (ζ.Y X ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 β) ≤
      tendstoDef sc 2 := by
  have val_fld_2864 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have val_fld_5822 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) val_fld_2864
  have h_lt_hyp_1728 : 0 < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have h_ne_zero_hyp_2010 : 1 ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h_step_hyp_4534 : (q : ℝ) ≤ Q := le_trans (le_mul_of_one_le_right polynomial_rings_eq_lem_1442 h_ne_zero_hyp_2010) hQ
  have h_abs_hyp_142 : ∀ d, |(κ d : ℝ)| * sc.T ^ 4 ≤ Q := fun d => (hκ d).trans h_step_hyp_4534
  have h_eventually_hyp_76 := Indep.wittSubspaceDef_454 hX h_step_hyp_16986 fun d => Equiv.addRight ((κ d : ℤ) : ZMod q)
  have h_step_hyp_15522 : MatrixLinearNs1134 (mvpolyPolyDef_12 X (κ ∘ β)) := h_eventually_hyp_76.1
  have h_step_hyp_54730 : Indep (mvpolyPolyDef_12 X (κ ∘ β)) β := h_eventually_hyp_76.2
  set F := IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 β with h_step_hyp_33128
  set u := ζ.Y X with h_step_hyp_42056
  set u' := ζ.Y (mvpolyPolyDef_12 X (κ ∘ β)) with h_step_hyp_59188
  let y : ConvexMeasureNs1988 w (ZMod q × Δ) :=
    add (tensorLiouvilleDef_10 Prod.fst matrix_linear_eq_lem_9628 ζ.toConvexMeasureNs1988) (convex_measure_prop_lem_130 θ Prod.snd (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w (ZMod q × Δ)))
  have h_eq_hyp_3080 : ∀ V : towerBound → ZMod q × Δ,
      y.Y V = ζ.Y (fun o => (V o).1) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).2) := by
    intro V
    show ζ.Y (fun o => (V o).1) ⊞₂ ((0 : w.A.M.F) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).2)) = _
    rw [convex_measure_eq_lem_5090 (0 : w.A.M.F), convex_measure_eq_lem_2852]
  have L1 : Le (fun (b : ZMod Q) (v : ZMod q × Δ) => zmodZmodDef_162 Q q b v.1) _J.toArtinGaloisNs814.toConvexMeasureNs1988 y (tendstoDef sc 1) :=
    convex_measure_prop_lem_6 (convex_measure_eq_lem_6596 (convex_measure_prop_of_log_lem_58 (fun m μ => le_refl (a m μ)) _J _J hQ₂ h_log_le_hyp_482 h_step_hyp_13320 hζ hQ h_step_hyp_55370 hT)
      (matrix_linear_eq_lem_9628 (Γ := ZMod q) (Φ := Δ))) _
  have h_step_hyp_994 : Le (fun (b : ZMod Q) (v : ZMod q × Δ) => b + ((κ v.2 : ℤ) : ZMod Q)) _J.toArtinGaloisNs814.toConvexMeasureNs1988
      (convex_measure_prop_lem_130 θ Prod.snd (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w (ZMod q × Δ))) (tendstoDef sc 1) := by
    refine ⟨fun v => (Equiv.addRight _).bijective, fun A V h_step_hyp_1986 => ?_⟩
    obtain ⟨hA, hV, h_mem_hyp_1428⟩ := (convex_measure_iff_lem_102 (E := A) (E' := V)).1 h_step_hyp_1986
    obtain ⟨hV1, hV2, -⟩ := (convex_measure_iff_lem_102 (E := fun o => (V o).1) (E' := fun o => (V o).2)).1 hV
    have h_step_hyp_15566 : Indep A (fun o => (V o).2) := h_mem_hyp_1428.mono (fun _ _ h => h) (fun _ _ h => by simp only [h])
    have h_step_hyp_49376 : H (fun o => (V o).2) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      rw [MatrixLinearNs1134.H hV2]; rw [MatrixLinearNs1134.H h_step_hyp_34230] at hH; exact hH
    have h := ArtinGaloisNs1792.convex_measure_le_of_log_abs_lem hT h_step_hyp_55370 _J h_le_hyp_5112 hA hV2.1 h_step_hyp_15566 h_step_hyp_49376 κ h_abs_hyp_142
    show dist (_J.Y A ⊞₂ ((0 : w.A.M.F) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).2)))
      (_J.Y (fun o => A o + ((κ (V o).2 : ℤ) : ZMod Q)) ⊞₂
        ((0 : w.A.M.F) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).2))) ≤ tendstoDef sc 1
    rw [convex_measure_eq_lem_5090 (0 : w.A.M.F), convex_measure_eq_lem_2852, dist_comm]
    exact h
  have L2 : Le (fun (b : ZMod Q) (v : ZMod q × Δ) => b + ((κ v.2 : ℤ) : ZMod Q)) _J.toArtinGaloisNs814.toConvexMeasureNs1988 y
      (tendstoDef sc 1) :=
    convex_measure_prop_lem_74 (convex_measure_prop_lem_6 h_step_hyp_994 (tensorLiouvilleDef_10 Prod.fst matrix_linear_eq_lem_9628 ζ.toConvexMeasureNs1988))
      (fun V => convex_measure_eq_lem_5090 _ _)
  have PolynomialRingsNs2010 := combinatorics_graph_eq_lem_1052 L1 L2
  let χ : ZMod q × Δ → ZMod q := fun v => v.1 + ((κ v.2 : ℤ) : ZMod q)
  have L : Le (fun (b : ZMod Q) (v : ZMod q × Δ) => b + (((χ v).val : ℕ) : ZMod Q)) _J.toArtinGaloisNs814.toConvexMeasureNs1988 y
      (4 * tendstoDef sc 1) := by
    refine ⟨fun v => (Equiv.addRight _).bijective, fun A V h_step_hyp_1986 => ?_⟩
    obtain ⟨hA, hV, h_mem_hyp_1428⟩ := (convex_measure_iff_lem_102 (E := A) (E' := V)).1 h_step_hyp_1986
    obtain ⟨hV1, hV2, h_le_hyp_3788⟩ := (convex_measure_iff_lem_102 (E := fun o => (V o).1) (E' := fun o => (V o).2)).1 hV
    have h1 := PolynomialRingsNs2010.2 A V h_step_hyp_1986
    have h2 := ArtinGaloisNs1792.convex_measure_eq_of_log_abs_lem hT h_step_hyp_55370 hQ _J hA hV1 hV2.1 h_mem_hyp_1428 h_le_hyp_3788 κ hκ
    calc dist (_J.Y A ⊞₂ y.Y V) (_J.Y (fun o => A o + (((χ (V o)).val : ℕ) : ZMod Q)) ⊞₂ y.Y V)
        ≤ dist (_J.Y A ⊞₂ y.Y V)
            (_J.Y (fun o => A o + (((V o).1.val : ℕ) : ZMod Q) + ((κ (V o).2 : ℤ) : ZMod Q)) ⊞₂ y.Y V) +
          dist (_J.Y (fun o => A o + (((V o).1.val : ℕ) : ZMod Q) + ((κ (V o).2 : ℤ) : ZMod Q)) ⊞₂ y.Y V)
            (_J.Y (fun o => A o + (((χ (V o)).val : ℕ) : ZMod Q)) ⊞₂ y.Y V) := dist_triangle _ _ _
      _ ≤ (tendstoDef sc 1 + tendstoDef sc 1) + (2 * tendstoDef sc 1 + 0) := by
          refine add_le_add h1 (le_trans (convex_measure_eq_lem_7224 _ _ _ _) ?_)
          rw [dist_self]
          exact add_le_add h2 le_rfl
      _ = 4 * tendstoDef sc 1 := by ring
  have hG : sumIntegralDef sc.n a a ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (log_le_of_zmod_lem_16 _J ⟨_, (MatrixLinearNs370.sum_eq_zero_of_submodule_card_lem (ZMod Q) hX.1).choose_spec.1⟩).trans hT.2.1
  set CoreArithmeticNs1070 : ℝ := sc.T ^ (1 / 2000 : ℝ) with h_step_hyp_50332
  have h_le_hyp_12162 : 1 ≤ CoreArithmeticNs1070 := Real.one_le_rpow val_fld_5822 (by norm_num)
  have h_le_hyp_10760 : CoreArithmeticNs1070 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_step_hyp_14288 : CoreArithmeticNs1070 ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [h_step_hyp_50332, ← Real.rpow_natCast, ← Real.rpow_mul h_lt_hyp_1728.le]; norm_num
  have hga : sumIntegralDef sc.n a a ≤ CoreArithmeticNs1070 ^ 2 := h_step_hyp_14288 ▸ hG
  have h_le_hyp_6386 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X β) := convex_measure_iff_lem_102.2 ⟨hX, h_step_hyp_34230, h_step_hyp_16986⟩
  have h_step_hyp_18182 : ∀ V : towerBound → ZMod q × Δ, MatrixLinearNs1134 V → norm_integral_eq_of_measurable_lem (y.Y V) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro V hV
    obtain ⟨hV1, hV2, h_le_hyp_3788⟩ := (convex_measure_iff_lem_102 (E := fun o => (V o).1) (E' := fun o => (V o).2)).1 hV
    rw [h_eq_hyp_3080]
    have h_step_hyp_49200 : tensorLiouvilleDef_126 (ζ.Y fun o => (V o).1) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (V o).2) = 0 :=
      (convex_measure_eq_zero_lem_106 (W := w.A.toConvexMeasureNs210) h_le_hyp_3788 (ζ.fix _ hV1)).2
    have h_ne_zero_hyp_980 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (V o).2) ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
      rw [convex_measure_eq_lem_5852 hV2.1, MatrixLinearNs1134.H hV2]; rw [MatrixLinearNs1134.H h_step_hyp_34230] at hH; exact hH
    have hnx := abs_le.1 (hζ.finrank_abs_zmod_eq_lem _ hV1)
    have h_le_hyp_14072 : 1 / sc.T ≤ 1 := by rw [div_le_one h_lt_hyp_1728]; exact val_fld_5822
    have primeSpectrumIdealPrimeDef : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    have det_eq_lem_132 : (sc.T ^ (1 / 2 : ℝ)) ^ 2 = sc.T := by rw [convex_measure_eq_zero_lem_270 h_lt_hyp_1728]; norm_num
    have hs0 : 0 ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_nonneg h_lt_hyp_1728.le _
    have h_le_hyp_1528 : (9 : ℝ) ≤ sc.T :=
      le_trans (le_trans (by norm_num : (9 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))) val_fld_2864
    have h_le_hyp_13608 : 3 ≤ sc.T ^ (1 / 2 : ℝ) := by nlinarith only [det_eq_lem_132, h_le_hyp_1528, hs0]
    refine convex_measure_le_lem_2314 h_le_hyp_10488 h_step_hyp_49200 h_lt_hyp_1728 (N := sc.T ^ (1 / 1000 : ℝ) + 1)
      (by linarith only [hnx.2, hG, h_le_hyp_14072]) (by linarith only [h_ne_zero_hyp_980]) ?_
    nlinarith only [primeSpectrumIdealPrimeDef, det_eq_lem_132, h_le_hyp_13608, hs0]
  have hip := convex_measure_prop_of_zmod_lem_196 hT h_le_hyp_12162 h_le_hyp_10760 hga hga χ (zmod_eq_lem_820 κ) _J y h_step_hyp_18182 L hQ h_step_hyp_55370 _J hζ h_le_hyp_6386
  rw [h_eq_hyp_3080] at hip
  change sumIntegralDef sc.n a a - tendstoDef sc 1 - 10 * (4 * tendstoDef sc 1) * CoreArithmeticNs1070 ≤ tensorLiouvilleDef_126 (u ⊞₂ θ • F) u' at hip
  have h_eq_hyp_2426 := abs_le.1 (hζ.finrank_abs_zmod_eq_lem X hX)
  have h_step_hyp_30832 := abs_le.1 (hζ.finrank_abs_zmod_eq_lem _ h_step_hyp_15522)
  have h0 : tensorLiouvilleDef_126 u F = 0 := (convex_measure_eq_zero_lem_106 (W := w.A.toConvexMeasureNs210) h_step_hyp_16986 (ζ.fix X hX)).2
  have h_deriv_hyp_28 : tensorLiouvilleDef_126 u' F = 0 := (convex_measure_eq_zero_lem_106 (W := w.A.toConvexMeasureNs210) h_step_hyp_54730 (ζ.fix _ h_step_hyp_15522)).2
  set f := θ • F with h_step_hyp_24744
  have core_arithmetic_eq_zero_lem_46 : tensorLiouvilleDef_126 u f = 0 := by rw [h_step_hyp_24744, convex_measure_eq_lem_5064, h0, mul_zero]
  have h_ne_zero_hyp_494 : tensorLiouvilleDef_126 u' f = 0 := by rw [h_step_hyp_24744, convex_measure_eq_lem_5064, h_deriv_hyp_28, mul_zero]
  have hn1 : norm_integral_eq_of_measurable_lem (u ⊞₂ f) ^ 2 = norm_integral_eq_of_measurable_lem u ^ 2 + norm_integral_eq_of_measurable_lem f ^ 2 := by rw [convex_measure_le_lem_3988, core_arithmetic_eq_zero_lem_46]; ring
  have hn2 : norm_integral_eq_of_measurable_lem (u' ⊞₂ f) ^ 2 = norm_integral_eq_of_measurable_lem u' ^ 2 + norm_integral_eq_of_measurable_lem f ^ 2 := by rw [convex_measure_le_lem_3988, h_ne_zero_hyp_494]; ring
  have hsup : tensorLiouvilleDef_126 (u ⊞₂ f) u' + tensorLiouvilleDef_126 (u ⊞₂ f) f ≤ tensorLiouvilleDef_126 (u ⊞₂ f) (u' ⊞₂ f) := convex_measure_le_lem_3684 _ _ _
  have hff : norm_integral_eq_of_measurable_lem f ^ 2 ≤ tensorLiouvilleDef_126 (u ⊞₂ f) f := by
    have h := convex_measure_le_lem_3684 f u f
    rw [convex_measure_eq_lem_500 f u, core_arithmetic_eq_zero_lem_46, convex_measure_eq_zero_lem_266, zero_add] at h
    rwa [convex_measure_eq_lem_500]
  have has_deriv_eq_lem_62 : dist (u' ⊞₂ f) (u ⊞₂ f) ^ 2 ≤ 2 / sc.T + 2 * tendstoDef sc 1 + 80 * (tendstoDef sc 1 * CoreArithmeticNs1070) := by
    rw [abs_le_lem_16, hn1, hn2, convex_measure_eq_lem_500 (u' ⊞₂ f)]
    have h_step_hyp_50432 : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
    linarith only [hsup, hff, hip, h_eq_hyp_2426.2, h_step_hyp_30832.2, h_step_hyp_50432]
  have h_le_hyp_8888 : 0 ≤ tendstoDef sc 2 := Real.rpow_nonneg h_lt_hyp_1728.le _
  exact (pow_le_pow_iff_left₀ dist_nonneg h_le_hyp_8888 two_ne_zero).1 (has_deriv_eq_lem_62.trans (h_step_hyp_50332 ▸ convex_measure_le_lem_2936 hT))

end ArtinDedekindLSeries.ConvexMeasureNs1482
