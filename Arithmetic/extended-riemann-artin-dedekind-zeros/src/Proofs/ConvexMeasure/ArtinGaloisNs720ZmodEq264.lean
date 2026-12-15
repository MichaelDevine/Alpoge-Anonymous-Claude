module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ArtinGaloisMem
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinGaloisNs720ConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482.ArtinGaloisNs720

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs1482

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem zmod_eq_lem_264 {q AbelianHeightsNs490 q' : ℕ} [NeZero q] [NeZero AbelianHeightsNs490] [NeZero q'] (h_step_hyp_12884 : q' ≤ AbelianHeightsNs490) (a : ZMod q)
    (x : ZMod q') (d : ZMod AbelianHeightsNs490) (hxd : x.val ≤ d.val) :
    a - (((d - ((x.val : ℕ) : ZMod AbelianHeightsNs490)).val : ℕ) : ZMod q) = a + ((x.val : ℕ) : ZMod q) - ((d.val : ℕ) : ZMod q) := by
  have h_val_lt_hyp_24 : x.val < AbelianHeightsNs490 := lt_of_lt_of_le (ZMod.val_lt x) h_step_hyp_12884
  have core_arithmetic_eq_lem_15176 : (((x.val : ℕ) : ZMod AbelianHeightsNs490)).val = x.val := ZMod.val_natCast_of_lt h_val_lt_hyp_24
  have hle : (((x.val : ℕ) : ZMod AbelianHeightsNs490)).val ≤ d.val := by rw [core_arithmetic_eq_lem_15176]; exact hxd
  rw [ZMod.val_sub hle, core_arithmetic_eq_lem_15176, Nat.cast_sub hxd]
  ring

private theorem convex_measure_le_of_zmod_lem_30 {AbelianHeightsNs490 : ℕ} [NeZero AbelianHeightsNs490] (b : ℕ) {E : towerBound → ZMod AbelianHeightsNs490} (hE : MatrixLinearNs1134 E) :
    card_abs_prod_le_lem (fun o => (E o).val < b) ≤ (b : ℝ) / AbelianHeightsNs490 := by
  rw [convex_measure_eq_lem_1192 hE (fun d : ZMod AbelianHeightsNs490 => d.val < b)]
  unfold ComplexAnalyticNs196.card_abs_prod_le_lem
  rw [ZMod.card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hinj : Set.InjOn (fun d : ZMod AbelianHeightsNs490 => d.val) (Finset.univ.filter fun d : ZMod AbelianHeightsNs490 => d.val < b) :=
    fun x _ y _ h => ZMod.val_injective AbelianHeightsNs490 h
  have h := Finset.card_le_card_of_injOn (fun d : ZMod AbelianHeightsNs490 => d.val) (t := Finset.range b)
    (fun d hd => by simpa using (Finset.mem_filter.1 hd).2) hinj
  have h' : (Finset.univ.filter fun d : ZMod AbelianHeightsNs490 => d.val < b).card ≤ b := by simpa using h
  have h'' := (Nat.cast_le (α := ℝ)).2 h'
  convert h'' using 3
  ext d
  simp

private theorem convex_measure_le_lem_3272 {sc : CoreArithmeticNs3364} (hT : IsTendstoEqPred20 sc) {G n x : ℝ} (hn : 0 ≤ n)
    (hx : x ^ 2 ≤ G + n * (1 / sc.T)) : x ≤ √G + convexMeasureDef_656 sc / 2 * √n := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have hc0 : 0 ≤ convexMeasureDef_656 sc := by
    unfold convexMeasureDef_656 tendstoDef
    exact Real.rpow_nonneg val_fld_2864.le _
  have matrix_linear_eq_lem_12938 : convexMeasureDef_656 sc ^ 2 = sc.T ^ (-(2 / 27 : ℝ)) := by
    unfold convexMeasureDef_656 tendstoDef
    rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  have h_sum_mem_hyp_106 : (84 : ℝ) ≤ sc.T ^ (1 / 5 : ℝ) := by
    have h5 : (84 : ℝ) ^ (5 : ℕ) ≤ sc.T :=
      le_trans (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10)
        (by norm_num : (10 : ℕ) ≤ 5000))) hT.1
    have h := Real.rpow_le_rpow (by positivity) h5 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((5 : ℕ) : ℝ) * (1 / 5) = 1 by norm_num, Real.rpow_one] at h
  have hb : sc.T ^ (1 / 5 : ℝ) ≤ sc.T ^ (25 / 27 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have hsplit : sc.T ^ (-(2 / 27 : ℝ)) = sc.T ^ (-1 : ℝ) * sc.T ^ (25 / 27 : ℝ) := by
    rw [← Real.rpow_add val_fld_2864]; norm_num
  have hinv : 1 / sc.T = sc.T ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
  have h_lt_hyp_388 : 0 ≤ sc.T ^ (-1 : ℝ) := Real.rpow_nonneg val_fld_2864.le _
  have h_card_hyp_30 : 1 / sc.T ≤ (convexMeasureDef_656 sc / 2) ^ 2 := by
    rw [div_pow, matrix_linear_eq_lem_12938, hsplit, hinv]
    have h := mul_le_mul_of_nonneg_left (h_sum_mem_hyp_106.trans hb) h_lt_hyp_388
    linarith
  set c := convexMeasureDef_656 sc / 2 with hc
  have h_le_hyp_10988 : 0 ≤ c := by rw [hc]; positivity
  have hsn := Real.sq_sqrt hn
  have h_sqrt_eq_hyp_4 := Real.sqrt_nonneg n
  have h_sqrt_eq_hyp_8 := Real.sqrt_nonneg G
  have h_le_hyp_14222 : G ≤ √G ^ 2 := by
    rcases le_or_gt 0 G with h_ne_zero_hyp_1506 | h_ne_zero_hyp_1506
    · rw [Real.sq_sqrt h_ne_zero_hyp_1506]
    · rw [Real.sqrt_eq_zero_of_nonpos h_ne_zero_hyp_1506.le]; nlinarith
  have h1 : n * (1 / sc.T) ≤ n * c ^ 2 := mul_le_mul_of_nonneg_left h_card_hyp_30 hn
  have h2 : 0 ≤ √G * (c * √n) := mul_nonneg h_sqrt_eq_hyp_8 (mul_nonneg h_le_hyp_10988 h_sqrt_eq_hyp_4)
  have matrix_linear_eq_lem_5150 : (√G + c * √n) ^ 2 = √G ^ 2 + 2 * (√G * (c * √n)) + c ^ 2 * √n ^ 2 := by ring
  have h_eq_hyp_322 : x ^ 2 ≤ (√G + c * √n) ^ 2 := by
    rw [matrix_linear_eq_lem_5150, hsn]
    nlinarith
  exact abs_le_of_sq_le_sq' h_eq_hyp_322 (by positivity) |>.2

private theorem card_sum_le_of_zmod_lem_6 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {AbelianHeightsNs490 : σ → ℕ} [∀ α, NeZero (AbelianHeightsNs490 α)]
    {p' : σ → ℕ → ℝ → ℝ≥0} {ζ : ∀ α, ZmodLogZmodStruct w sc (AbelianHeightsNs490 α) (p' α)} (hζ : ∀ α, AbsZmodStruct2 (ζ α))
    {E : towerBound → ∀ α, ZMod (AbelianHeightsNs490 α)} (hE : MatrixLinearNs1134 E) :
    norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).Y E) ^ 2 ≤
      ∑ α, sumIntegralDef sc.n (p' α) (p' α) + Fintype.card σ * (1 / sc.T) := by
  have hDs := (convex_measure_iff_lem_316 (E := fun α o => E o α)).1 hE
  have mZ : ∀ α, (ζ α).Y (fun o => E o α) ∈ absDef_476 w.A (fun o => E o α) :=
    fun α => ⟨(ζ α).toConvexMeasureNs1988.fix _ (hDs.1 α), (ζ α).toConvexMeasureNs1988.mean _ (hDs.1 α)⟩
  have hZ2 : norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).Y E) ^ 2 = ∑ α, norm_integral_eq_of_measurable_lem ((ζ α).Y fun o => E o α) ^ 2 := by
    rw [← convex_measure_eq_zero_lem_266]
    simp only [← convex_measure_eq_zero_lem_266]
    exact ConvexMeasureNs1524.sum_eq_lem_1202 hDs.2 mZ mZ
  have h_step_hyp_26140 : ∀ α, norm_integral_eq_of_measurable_lem ((ζ α).Y fun o => E o α) ^ 2 ≤ sumIntegralDef sc.n (p' α) (p' α) + 1 / sc.T := fun α => by
    have h := (hζ α).finrank_abs_zmod_eq_lem _ (hDs.1 α)
    rw [abs_le] at h
    linarith [h.2]
  rw [hZ2]
  refine (Finset.sum_le_sum fun α _ => h_step_hyp_26140 α).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem convex_measure_prop_of_card_zmod_lem_54 (hT : IsTendstoEqPred20 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {CoreArithmeticNs1070 : ℝ} (h_le_hyp_4398 : 1 ≤ CoreArithmeticNs1070)
    (h_le_hyp_10760 : CoreArithmeticNs1070 ≤ sc.T ^ (1 / 1000 : ℝ)) {q D q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (D α)]
    [∀ α, NeZero (q' α)] {p' : σ → ℕ → ℝ → ℝ≥0} {δ' S Λ e₀ : ℝ}
    (h_step_hyp_37728 : ∀ α, sumIntegralDef sc.n (p' α) (p' α) ≤ CoreArithmeticNs1070 ^ 2)
    (h_step_hyp_12884 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ D α) (h_step_hyp_14018 : ∀ α, (D α : ℝ) * sc.T ^ 4 ≤ q α)
    (v : ConvexMeasureNs1988 w (∀ α, ZMod (q α)))
    (h_eq_hyp_8526 : ∀ X : towerBound → ∀ α, ZMod (q α), MatrixLinearNs1134 X → norm_integral_eq_of_measurable_lem (v.Y X) ≤ sc.T ^ (1 / 2 : ℝ))
    {h_step_hyp_50404 : ∀ α, ZmodLogZmodStruct w sc (D α) (p' α)} (h_step_hyp_28172 : ∀ α, AbsZmodStruct2 (h_step_hyp_50404 α))
    (hle : Le IsZmodZmodEqPred20 v (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_50404 α).toConvexMeasureNs1988) (δ' * √(Fintype.card σ))) (absDef_164 : TensorLiouvilleNs16 v S Λ e₀)
    {X : towerBound → ∀ α, ZMod (q' α)} (hX : MatrixLinearNs1134 X) :
    norm_integral_eq_of_measurable_lem ((core_arithmetic_prop_of_inj_lem 1 q' v).Y X) ≤ √(∑ α, sumIntegralDef sc.n (p' α) (p' α)) +
      ((δ' + convexMeasureDef_656 sc / 2) * √(Fintype.card σ) + e₀ + Λ * artinGaloisDef_72 (Fintype.card σ * (sc.T ^ 4)⁻¹) S) := by
  classical
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have val_fld_1524 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ val_fld_5822
  have h_le_hyp_10520 : ∀ α, q' α ≤ D α := fun α => by
    have h1 := h_step_hyp_12884 α
    have h3 : (q' α : ℝ) ≤ q' α * sc.T ^ 4 := le_mul_of_one_le_right (Nat.cast_nonneg _) val_fld_1524
    exact_mod_cast h3.trans h1
  obtain ⟨CoreArithmeticNs1746, h_step_hyp_36800, hDX⟩ := sum_eq_zero_of_submodule_card_lem (∀ α, ZMod (D α)) hX.1
  obtain ⟨A₁, hA₁, h_step_hyp_23744⟩ := sum_eq_zero_of_submodule_card_lem (∀ α, ZMod (q α)) (Loc.mvpoly_poly_eq_lem_28 hX.1 h_step_hyp_36800.1)
  have h_step_hyp_31534 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X A₁) :=
    convex_measure_iff_lem_102.2 ⟨hX, hA₁, (Indep.mono h_step_hyp_23744 (core_arithmetic_eq_lem_17244 A₁) (convex_measure_eq_lem_7102 X CoreArithmeticNs1746)).symm⟩
  have h_step_hyp_21920 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A₁ (mvpoly_poly_eq_lem_28 X CoreArithmeticNs1746)) := convex_measure_iff_lem_102.2 ⟨hA₁, convex_measure_iff_lem_102.2 ⟨hX, h_step_hyp_36800, hDX.symm⟩, h_step_hyp_23744⟩
  set IsPrimeValExistsPred4 : towerBound → ∀ α, ZMod (q α) := fun o => IsZmodZmodEqPred20 (A₁ o) (X o) with h_step_hyp_53174
  have h_eq_hyp_2030 := Indep.wittSubspaceDef_454 hA₁ h_step_hyp_23744
    (fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (D α)) => Equiv.addRight fun α => (((p.1 α).val : ℕ) : ZMod (q α)))
  have hAa : MatrixLinearNs1134 IsPrimeValExistsPred4 := h_eq_hyp_2030.1
  have h_step_hyp_62412 : Indep IsPrimeValExistsPred4 CoreArithmeticNs1746 := Indep.mono h_eq_hyp_2030.2 (core_arithmetic_eq_lem_17244 _) (inj_eq_lem_156 X CoreArithmeticNs1746)
  have h_step_hyp_63138 : MatrixLinearNs1134 (fun o => (IsPrimeValExistsPred4 o, CoreArithmeticNs1746 o)) := convex_measure_iff_lem_102.2 ⟨hAa, h_step_hyp_36800, h_step_hyp_62412⟩
  set F' : w.A.M.F := (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 A₁ with hF'
  set u : w.A.M.F := (core_arithmetic_prop_of_inj_lem 1 q' v).Y X with h_step_hyp_27284
  have core_arithmetic_eq_lem_15176 : u = absDef_484 X (v.Y IsPrimeValExistsPred4 ⊞₂ F') := by
    show (push (IsZmodZmodPropPred32 1 q' v)).Y X = _
    rw [matrix_linear_eq_lem_12342 _ X A₁ h_step_hyp_31534]
    rfl
  have h_step_hyp_32366 : ConvexMeasureConeNs14 u := convex_measure_eq_lem_3976 ((core_arithmetic_prop_of_inj_lem 1 q' v).mean X hX)
  have huF : ConvexMeasureConeNs2 X u := (core_arithmetic_prop_of_inj_lem 1 q' v).fix X hX
  have hcone := closed_abs_eq_lem_2 (X := w.A.M.F) X
  have hsq : tensorLiouvilleDef_126 (v.Y IsPrimeValExistsPred4 ⊞₂ F') u = norm_integral_eq_of_measurable_lem u ^ 2 := by
    rw [core_arithmetic_eq_lem_15176]
    exact (core_arithmetic_le_lem_2206 (ConvexMeasureConeNs22.convex_measure_eq_of_closed_lem hcone.1 hcone.2) hcone.1.smul _).1
  set h_step_hyp_42206 : w.A.M.F := (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_50404 α).toConvexMeasureNs1988).Y CoreArithmeticNs1746 with h_step_hyp_6556
  have h_step_hyp_23252 : ConvexMeasureConeNs14 h_step_hyp_42206 := convex_measure_eq_lem_3976 ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_50404 α).toConvexMeasureNs1988).mean CoreArithmeticNs1746 h_step_hyp_36800)
  have h_ne_zero_hyp_210 : ConvexMeasureConeNs2 CoreArithmeticNs1746 h_step_hyp_42206 := (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_50404 α).toConvexMeasureNs1988).fix CoreArithmeticNs1746 h_step_hyp_36800
  have h_step_hyp_49200 : tensorLiouvilleDef_126 u h_step_hyp_42206 = 0 := convex_measure_eq_zero_lem_192 hDX.symm h_step_hyp_32366 huF h_ne_zero_hyp_210
  have h_eq_hyp_5526 : norm_integral_eq_of_measurable_lem u ^ 2 ≤ tensorLiouvilleDef_126 u ((v.Y IsPrimeValExistsPred4 ⊞₂ F') ⊞₂ h_step_hyp_42206) := by
    have h := convex_measure_le_lem_3684 u (v.Y IsPrimeValExistsPred4 ⊞₂ F') h_step_hyp_42206
    rw [h_step_hyp_49200, convex_measure_eq_lem_500, hsq] at h
    linarith
  have h_step_hyp_20588 : Indep CoreArithmeticNs1746 (mvpoly_poly_eq_lem_28 A₁ X) :=
    ((Indep.convex_measure_eq_lem_18 h_step_hyp_23744 hDX.symm).1).symm
  have h_step_hyp_5830 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 A₁ X) (v.Y IsPrimeValExistsPred4) :=
    (v.fix IsPrimeValExistsPred4 hAa).mono (convex_measure_exists_lem_434 (mvpoly_poly_eq_lem_28 A₁ X) fun p => IsZmodZmodEqPred20 p.1 p.2)
  have h_step_hyp_56072 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 A₁ X) F' :=
    ConvexMeasureNs1908.convex_measure_eq_lem_7566 ((convex_measure_eq_lem_6708 hA₁.1).mono (convex_measure_eq_lem_7102 A₁ X)) 1
  have h_norm_abs_le_hyp : (v.Y IsPrimeValExistsPred4 ⊞₂ F') ⊞₂ h_step_hyp_42206 = (v.Y IsPrimeValExistsPred4 ⊞₂ h_step_hyp_42206) ⊞₂ F' := by
    have h := (convex_measure_eq_lem_3186 h_step_hyp_20588 h_step_hyp_23252 h_ne_zero_hyp_210 h_step_hyp_5830 h_step_hyp_56072).2
    rw [convex_measure_eq_lem_5090, h, convex_measure_eq_lem_5090 h_step_hyp_42206]
  set act' : (∀ α, ZMod (q α)) → (∀ α, ZMod (D α)) → ∀ α, ZMod (q α) :=
    fun a d α => a α - (((d α).val : ℕ) : ZMod (q α)) with h_step_hyp_40870
  have hle' : Le act' v (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_50404 α).toConvexMeasureNs1988) (δ' * √(Fintype.card σ)) :=
    convex_measure_prop_lem_1534 hle (fun a d => by funext α; simp [act', IsZmodZmodEqPred20]) (fun a d => by funext α; simp [act', IsZmodZmodEqPred20])
  set X₁ : towerBound → ∀ α, ZMod (q α) := fun o => act' (IsPrimeValExistsPred4 o) (CoreArithmeticNs1746 o) with h_step_hyp_9714
  have core_arithmetic_eq_lem_3242 : dist (v.Y IsPrimeValExistsPred4 ⊞₂ h_step_hyp_42206) (v.Y X₁ ⊞₂ h_step_hyp_42206) ≤ δ' * √(Fintype.card σ) := hle'.2 IsPrimeValExistsPred4 CoreArithmeticNs1746 h_step_hyp_63138
  have h_step_hyp_34198 : MatrixLinearNs1134 X₁ := by
    have h := (Indep.wittSubspaceDef_454 hA₁ h_step_hyp_23744 (fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (D α)) =>
      Equiv.addRight fun α => (((p.1 α).val : ℕ) : ZMod (q α)) - (((p.2 α).val : ℕ) : ZMod (q α)))).1
    have he : X₁ = fun o => (Equiv.addRight fun α => (((X o α).val : ℕ) : ZMod (q α)) -
        (((CoreArithmeticNs1746 o α).val : ℕ) : ZMod (q α))) (A₁ o) := by
      funext o α
      simp only [X₁, act', IsPrimeValExistsPred4, IsZmodZmodEqPred20, Equiv.coe_addRight, Pi.add_apply]
      ring
    rw [he]
    exact h
  set h_zmod_hyp_28 : towerBound → ∀ α, ZMod (D α) := fun o α => CoreArithmeticNs1746 o α - (((X o α).val : ℕ) : ZMod (D α)) with h_step_hyp_53776
  have h_step_hyp_18394 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 h_zmod_hyp_28 X) :=
    MatrixLinearNs1134.wittSubspaceDef_454 (convex_measure_iff_lem_102.2 ⟨h_step_hyp_36800, hX, hDX⟩) (fun x : ∀ α, ZMod (q' α) =>
      Equiv.subRight fun α => (((x α).val : ℕ) : ZMod (D α)))
  have h_step_hyp_45816 : Indep X h_zmod_hyp_28 := (convex_measure_iff_lem_102.1 h_step_hyp_18394).2.2.symm
  have h_step_hyp_51554 : Indep A₁ (mvpoly_poly_eq_lem_28 X h_zmod_hyp_28) :=
    Indep.mono h_step_hyp_23744 (core_arithmetic_eq_lem_17244 A₁) (convex_measure_exists_lem_434 (mvpoly_poly_eq_lem_28 X CoreArithmeticNs1746) fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (D α)) =>
      (p.1, fun α => p.2 α - (((p.1 α).val : ℕ) : ZMod (D α))))
  have h_step_hyp_44230 : Indep X (mvpoly_poly_eq_lem_28 A₁ h_zmod_hyp_28) := (Indep.convex_measure_eq_lem_18 h_step_hyp_51554 h_step_hyp_45816).2
  set X₂ : towerBound → ∀ α, ZMod (q α) := fun o => act' (A₁ o) (h_zmod_hyp_28 o) with h_step_hyp_22962
  have h_step_hyp_54862 : MatrixLinearNs1134 X₂ :=
    (Indep.wittSubspaceDef_454 hA₁ h_step_hyp_51554 (fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (D α)) =>
      Equiv.subRight fun α => (((p.2 α).val : ℕ) : ZMod (q α)))).1
  have h_step_hyp_12852 : ∀ α, MatrixLinearNs1134 fun o => CoreArithmeticNs1746 o α := ((convex_measure_iff_lem_316 (E := fun α o => CoreArithmeticNs1746 o α)).1 h_step_hyp_36800).1
  have hsub : {o | X₁ o ≠ X₂ o} ⊆ ⋃ α, {o | (CoreArithmeticNs1746 o α).val < q' α} := by
    intro o ho
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hno
    apply ho
    funext α
    have hxd : (X o α).val ≤ (CoreArithmeticNs1746 o α).val := ((ZMod.val_lt (X o α)).le).trans (hno α)
    simp only [X₁, X₂, act', IsPrimeValExistsPred4, h_zmod_hyp_28, IsZmodZmodEqPred20]
    rw [zmod_eq_lem_264 (h_le_hyp_10520 α) (A₁ o α) (X o α) (CoreArithmeticNs1746 o α) hxd]
  have hτ : ∀ α, (q' α : ℝ) / D α ≤ (sc.T ^ 4)⁻¹ := fun α => by
    have hD0 : (0 : ℝ) < D α := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    rw [div_le_iff₀ hD0, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    exact h_step_hyp_12884 α
  have hpr : card_abs_prod_le_lem (fun o => X₁ o ≠ X₂ o) ≤ Fintype.card σ * (sc.T ^ 4)⁻¹ := by
    calc card_abs_prod_le_lem (fun o => X₁ o ≠ X₂ o) ≤ CoreArithmeticInjNs2.real (⋃ α, {o | (CoreArithmeticNs1746 o α).val < q' α}) :=
          measureReal_mono hsub
      _ ≤ ∑ α, CoreArithmeticInjNs2.real {o | (CoreArithmeticNs1746 o α).val < q' α} := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _α : σ, (sc.T ^ 4)⁻¹ := Finset.sum_le_sum fun α _ =>
          (convex_measure_le_of_zmod_lem_30 (q' α) (h_step_hyp_12852 α)).trans (hτ α)
      _ = Fintype.card σ * (sc.T ^ 4)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hτ1 : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by
    have h4 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ 4 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact hσ.trans h4
  have h_step_hyp_48954 := absDef_164 X₁ X₂ h_step_hyp_34198 h_step_hyp_54862 _ (by positivity) hτ1 hpr
  have h_step_hyp_61726 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 A₁ h_zmod_hyp_28) (v.Y X₂) :=
    (v.fix X₂ h_step_hyp_54862).mono (convex_measure_exists_lem_434 (mvpoly_poly_eq_lem_28 A₁ h_zmod_hyp_28) fun p => act' p.1 p.2)
  have h_step_hyp_61042 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 A₁ h_zmod_hyp_28) F' :=
    ConvexMeasureNs1908.convex_measure_eq_lem_7566 ((convex_measure_eq_lem_6708 hA₁.1).mono (convex_measure_eq_lem_7102 A₁ h_zmod_hyp_28)) 1
  have h_step_hyp_29274 : tensorLiouvilleDef_126 u (v.Y X₂ ⊞₂ F') = 0 := convex_measure_eq_zero_lem_192 h_step_hyp_44230 h_step_hyp_32366 huF (ConvexMeasureNs1908.convex_measure_eq_lem_178 h_step_hyp_61726 h_step_hyp_61042)
  have h_sum_le_hyp_20 : dist ((v.Y IsPrimeValExistsPred4 ⊞₂ h_step_hyp_42206) ⊞₂ F') ((v.Y X₁ ⊞₂ h_step_hyp_42206) ⊞₂ F') ≤ δ' * √(Fintype.card σ) := by
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact core_arithmetic_eq_lem_3242
  have h_step_hyp_38314 : dist ((v.Y X₁ ⊞₂ h_step_hyp_42206) ⊞₂ F') ((v.Y X₂ ⊞₂ h_step_hyp_42206) ⊞₂ F') ≤
      e₀ + Λ * artinGaloisDef_72 (Fintype.card σ * (sc.T ^ 4)⁻¹) S := by
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h_step_hyp_48954
  have h_mvpoly_poly_hyp_58 : dist ((v.Y X₂ ⊞₂ h_step_hyp_42206) ⊞₂ F') (v.Y X₂ ⊞₂ F') ≤ norm_integral_eq_of_measurable_lem h_step_hyp_42206 := by
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero, dist_comm, convex_measure_le_lem_3588]
  have hdist : dist ((v.Y IsPrimeValExistsPred4 ⊞₂ h_step_hyp_42206) ⊞₂ F') (v.Y X₂ ⊞₂ F') ≤ δ' * √(Fintype.card σ) +
      (e₀ + Λ * artinGaloisDef_72 (Fintype.card σ * (sc.T ^ 4)⁻¹) S) + norm_integral_eq_of_measurable_lem h_step_hyp_42206 :=
    (dist_triangle _ _ _).trans (add_le_add ((dist_triangle _ _ _).trans (add_le_add h_sum_le_hyp_20 h_step_hyp_38314)) h_mvpoly_poly_hyp_58)
  have hlip := convex_measure_le_lem_66 u ((v.Y IsPrimeValExistsPred4 ⊞₂ h_step_hyp_42206) ⊞₂ F') (v.Y X₂ ⊞₂ F')
  rw [h_step_hyp_29274, sub_zero] at hlip
  rw [h_norm_abs_le_hyp] at h_eq_hyp_5526
  have h_norm_hyp_56 : norm_integral_eq_of_measurable_lem h_step_hyp_42206 ≤ √(∑ α, sumIntegralDef sc.n (p' α) (p' α)) + convexMeasureDef_656 sc / 2 * √(Fintype.card σ) := by
    exact convex_measure_le_lem_3272 hT (Nat.cast_nonneg _) (card_sum_le_of_zmod_lem_6 h_step_hyp_28172 h_step_hyp_36800)
  set R := δ' * √(Fintype.card σ) + (e₀ + Λ * artinGaloisDef_72 (Fintype.card σ * (sc.T ^ 4)⁻¹) S) + norm_integral_eq_of_measurable_lem h_step_hyp_42206 with hR
  have h_step_hyp_14068 : 0 ≤ R := dist_nonneg.trans hdist
  have hu0 := convex_measure_eq_zero_lem_728 u
  have h_eq_hyp_1326 : norm_integral_eq_of_measurable_lem u ≤ R := by
    have h2 : norm_integral_eq_of_measurable_lem u ^ 2 ≤ norm_integral_eq_of_measurable_lem u * R :=
      h_eq_hyp_5526.trans (hlip.trans (mul_le_mul_of_nonneg_left hdist hu0))
    nlinarith
  have hfin : R ≤ √(∑ α, sumIntegralDef sc.n (p' α) (p' α)) +
      ((δ' + convexMeasureDef_656 sc / 2) * √(Fintype.card σ) + e₀ + Λ * artinGaloisDef_72 (Fintype.card σ * (sc.T ^ 4)⁻¹) S) := by
    rw [hR]
    nlinarith [h_norm_hyp_56]
  exact h_eq_hyp_1326.trans hfin

end ArtinDedekindLSeries.ConvexMeasureNs1482.ArtinGaloisNs720
