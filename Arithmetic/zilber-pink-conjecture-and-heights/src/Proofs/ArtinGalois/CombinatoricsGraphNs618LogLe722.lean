module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Data2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart87
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableEq132
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart47
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart45
public import Proofs.ConvexMeasure.FieldIntegrableEq136
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureLt
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq
public import Proofs.CoreArithmetic.FieldMatrixDetLe
public import Proofs.CoreArithmetic.CoreArithmeticNs2318MetricConvexMeasureEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs650

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace Data2

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] {N : ℕ} [NeZero N]
  {AlgebraicNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {p : CoreArithmeticNs226 L}
  (D : Data2 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C p)

theorem log_le_lem_722 {T x : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ≤ T ^ 62) :
    Real.log (1 + x) ≤ T ^ 2 := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have h1 : 1 + x ≤ T ^ 63 := by
    have : (1 : ℝ) ≤ T ^ 62 := one_le_pow₀ val_fld_5822
    have h2 : T ^ 63 = T * T ^ 62 := by ring
    nlinarith
  have h3 : Real.log (1 + x) ≤ Real.log (T ^ 63) := Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h3
  have h4 : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos val_fld_2864
  push_cast at h3
  nlinarith

theorem artin_galois_prop_of_matrix_det_lem (x : OnePoint (PrimeZmodPrimeStruct p.1.P)) (g₀ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hg₀ : g₀.det = 1)
    (hgx : g₀.map p.1.ι = matrixDef_26 x) {Γ : Type} (Z : towerBound → Γ) (IsConvexMeasureExistsPred82 : Loc Z) (m : ℝ) (y : w.W.M.F)
    (hy : ConvexMeasureNs836 y (IsArtinGaloisEqPred842 sc g)) (hdy : dist y (D.lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ 3)
    (h_eq_hyp_1620 : D.cur.k * (D.lo * D.MatrixLinearNs2022.MatrixLinearNs298 * m) - 2 * D.cur.err ≤
      D.cur.D.matrixLinearDef_38.matrixDef_630 (toF g₀) y (IsArtinGaloisEqPred842 sc g))
    (hOr : (w.res p).CoreArithmeticNs28 D.cur.D.matrixLinearDef_38 x (2 * IsArtinGaloisEqPred842 sc g) ≤ g.β ^ 2 * sc.T ^ 40)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * m - D.o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 x (t • D.CoreArithmeticNs2796 Z) D.polynomialRingsDef_44 := by
  classical
  have hc1 : 1 ≤ c := le_trans (by norm_num) D.prop_fld_1388
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_le_hyp_2972 : 1 ≤ g.β := by
    obtain ⟨-, -, h_step_hyp_55652, -⟩ := D.exp_eventually_lem_18.1.2
    exact le_trans (one_le_pow₀ (by linarith)) h_step_hyp_55652
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_measurable_hyp_14 : g.β ≤ D.MatrixLinearNs2022.MatrixLinearNs298 := D.MatrixLinearNs2022.prop_fld_398
  have h_le_hyp_13260 : 0 < D.MatrixLinearNs2022.MatrixLinearNs298 := by linarith
  have h_le_hyp_3136 : 1 ≤ D.lo := h_le_hyp_2972.trans D.convex_measure_le_lem_1784
  have h_le_hyp_15048 : 0 < D.lo := by linarith
  have hw : dist (D.lo.toNNReal • D.CoreArithmeticNs2796 Z) ((w.res p).primeDef_126 y) ≤ 3 := by
    have hF : D.CoreArithmeticNs2796 Z = (w.res p).primeDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.W Z) := (convex_measure_eq_lem_3152 w.toConvexMeasureReductionNs p IsConvexMeasureExistsPred82).symm
    rw [hF, ← CoreArithmeticNs2216.convex_measure_eq_lem_6320]
    exact ((w.res p).core_arithmetic_le_of_prime_lem_46 _ _).trans (by rw [dist_comm]; exact hdy)
  have coreArithmeticDef_2740 := CoreArithmeticNs2216.core_arithmetic_le_of_matrix_det_lem_8 (Z := w.res p) D.cur.D.matrixLinearDef_38 D.cur.k D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal hg₀ hgx hy hw
    (le_refl (2 * IsArtinGaloisEqPred842 sc g)) hOr
  have h_eq_hyp_2362 : 6 * norm_integral_eq_of_measurable_lem ((w.res p).coreArithmeticDef_1930 D.cur.D.matrixLinearDef_38) ≤ 2 * D.cur.err := by
    rw [(w.res p).core_arithmetic_eq_lem_15766 D.cur.D.matrixLinearDef_38 (p := ((0 : L), (1 : L))) (by simp)]
    linarith [D.cur.card_abs_le_of_inj_lem]
  have hk : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by rw [D.cur.hk]; exact Nat.le_ceil _
  have hK : 0 < (D.cur.k : ℝ) * D.MatrixLinearNs2022.MatrixLinearNs298 := by
    have : 0 < sc.T ^ 60 := by positivity
    exact mul_pos (by linarith) h_le_hyp_13260
  have h_sum_hyp_8 : 4 * D.cur.err + g.β ^ 2 * sc.T ^ 40 ≤ D.o * ((D.cur.k : ℝ) * D.MatrixLinearNs2022.MatrixLinearNs298) := by
    have h_eq_hyp_5498 : (sc.T ^ 20)⁻¹ * sc.T ^ 60 = sc.T ^ 40 := by
      field_simp
    have h_ne_zero_hyp_1696 : 0 ≤ g.β := by linarith
    have h1 : 20 * g.β ^ 2 * sc.T ^ 40 ≤ D.o * ((D.cur.k : ℝ) * D.MatrixLinearNs2022.MatrixLinearNs298) := by
      calc 20 * g.β ^ 2 * sc.T ^ 40 = 20 * g.β * (sc.T ^ 20)⁻¹ * (sc.T ^ 60 * g.β) := by
            rw [← h_eq_hyp_5498]; ring
        _ ≤ 20 * g.β * (sc.T ^ 20)⁻¹ * ((D.cur.k : ℝ) * D.MatrixLinearNs2022.MatrixLinearNs298) := by gcongr
        _ = D.o * ((D.cur.k : ℝ) * D.MatrixLinearNs2022.MatrixLinearNs298) := by
            rw [show D.o = 20 * g.β * (sc.T ^ 20)⁻¹ by simp [Data2.o, zpow_neg]]
    have h2 : sc.T ^ 30 ≤ sc.T ^ 40 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
    have h3 := D.cur.core_arithmetic_le_lem_4212
    have h4 : 0 ≤ g.β ^ 2 := sq_nonneg _
    have h5 : g.β ^ 2 * sc.T ^ 30 ≤ g.β ^ 2 * sc.T ^ 40 := mul_le_mul_of_nonneg_left h2 h4
    have core_arithmetic_eq_lem_23628 : 0 ≤ g.β ^ 2 * sc.T ^ 40 := by positivity
    linarith
  have h_eq_hyp_5570 : ((D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal : ℝ≥0) : ℝ) = D.MatrixLinearNs2022.MatrixLinearNs298 := Real.coe_toNNReal _ h_le_hyp_13260.le
  have h_step_hyp_56588 : ((D.lo.toNNReal : ℝ≥0) : ℝ) = D.lo := Real.coe_toNNReal _ h_le_hyp_15048.le
  have h_eq_hyp_1326 : D.lo * m - D.o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 x (D.lo.toNNReal • D.CoreArithmeticNs2796 Z) D.polynomialRingsDef_44 := by
    refine le_trans ?_ coreArithmeticDef_2740
    rw [h_eq_hyp_5570, le_div_iff₀ hK, sub_mul]
    have e : D.lo * m * ((D.cur.k : ℝ) * D.MatrixLinearNs2022.MatrixLinearNs298) = D.cur.k * (D.lo * D.MatrixLinearNs2022.MatrixLinearNs298 * m) := by ring
    linarith
  set lo' : ℝ≥0 := D.lo.toNNReal with h_step_hyp_5558
  have h_lt_hyp_2062 : 0 < lo' := by rw [← NNReal.coe_pos, h_step_hyp_56588]; exact h_le_hyp_15048
  set s : ℝ≥0 := t / lo' with h_step_hyp_2560
  have hs1 : s ≤ 1 := by
    rw [h_step_hyp_2560, div_le_one h_lt_hyp_2062, ← NNReal.coe_le_coe, h_step_hyp_56588]; exact ht
  have hst : s * lo' = t := div_mul_cancel₀ _ h_lt_hyp_2062.ne'
  have hcc := ConvexMeasureNs2026.ConvexMeasureNs1422.matrix_linear_eq_lem_7412 D.polynomialRingsDef_44 x 0 (lo' • D.CoreArithmeticNs2796 Z) (s : ℝ) ⟨s.2, by exact_mod_cast hs1⟩
  rw [CoreArithmeticNs3666.CoreArithmeticNs2318.core_arithmetic_eq_lem_25250 _ hs1, smul_smul, hst] at hcc
  beta_reduce at hcc
  rw [ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_zero_lem_968] at hcc
  have hsr : (s : ℝ) * D.lo = t := by rw [← h_step_hyp_56588, ← NNReal.coe_mul, hst]
  have hs0 : (0 : ℝ) ≤ s := s.2
  have h_ne_zero_hyp_1010 : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
  have hE : 0 ≤ D.o := by simp only [Data2.o]; have := g.val_fld_5168; positivity
  have hm := mul_le_mul_of_nonneg_left h_eq_hyp_1326 hs0
  have e2 : (s : ℝ) * (D.lo * m - D.o) = t * m - s * D.o := by rw [← hsr]; ring
  rw [e2] at hm
  have matrix_linear_eq_lem_9940 : s * D.o ≤ D.o := mul_le_of_le_one_left hE h_ne_zero_hyp_1010
  have matrix_linear_eq_lem_662 : (1 - (s : ℝ)) * 0 + s * ConvexMeasureNs1422.convex_measure_le_lem_46 x (lo' • D.CoreArithmeticNs2796 Z) D.polynomialRingsDef_44 = s * ConvexMeasureNs1422.convex_measure_le_lem_46 x (lo' • D.CoreArithmeticNs2796 Z) D.polynomialRingsDef_44 := by ring
  rw [matrix_linear_eq_lem_662] at hcc
  linarith

theorem artin_galois_le_lem_948 (v : C) (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.mvpolyPolyProdDef_8 - D.o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 (D.IsConvexMeasureExistsPred2 v) (t • D.CoreArithmeticNs2796 fun o => (D.zmodDef_102 v o, D.MatrixLinearNs2022.T₀ o)) D.polynomialRingsDef_44 := by
  classical
  have hc1 : 1 ≤ c := le_trans (by norm_num) D.prop_fld_1388
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_le_hyp_2972 : 1 ≤ g.β := by
    obtain ⟨-, -, h_step_hyp_55652, -⟩ := D.exp_eventually_lem_18.1.2
    exact le_trans (one_le_pow₀ (by linarith)) h_step_hyp_55652
  have h_le_hyp_3136 : 1 ≤ D.lo := h_le_hyp_2972.trans D.convex_measure_le_lem_1784
  have h_exp_hyp_66 : D.lo ≤ g.β * sc.T ^ 2 := D.lo_le.trans D.sum_le_lem_802
  have h_eq_hyp_1366 : IsConvexMeasureEqPred184 (w.artinGaloisDef_1058 1 (D.MatrixLinearNs2022.U (.inr D.MatrixLinearNs2022.j))) D.MatrixLinearNs2022.T₁ := fun o o' h => by
    simp only [CombinatoricsGraphNs232.artinGaloisDef_1058]; rw [D.MatrixLinearNs2022.prop_fld_922 D.MatrixLinearNs2022.j o o' h]
  obtain ⟨h_step_hyp_48668, _, _, core_arithmetic_eq_lem_21894⟩ := ArtinGaloisNs248.artin_galois_le_of_log_exp_lem w p D.MatrixLinearNs2022.X D.MatrixLinearNs2022.T₀ D.MatrixLinearNs2022.T₁ D.MatrixLinearNs2022.deriv_norm_eventually_lem D.MatrixLinearNs2022.val_fld_5894.2
    D.MatrixLinearNs2022.val_fld_4334 D.MatrixLinearNs2022.card_le_fld_22 (w.artinGaloisDef_1058 1 (D.MatrixLinearNs2022.U (.inr D.MatrixLinearNs2022.j))) h_eq_hyp_1366
  have h_step_hyp_21332 : MatrixLinearNs1134 (fun o => (D.zmodDef_102 v o, D.MatrixLinearNs2022.T₀ o)) := (core_arithmetic_eq_lem_21894 (D.ul v)).1
  have hcard : (Fintype.card (convexMeasureDef_696 w.D N × h_step_hyp_47426) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card]
    push_cast
    have val_fld_4070 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have h_tot_deg_le_hyp_6 : (N : ℝ) ^ Fintype.card w.D ≤ Real.exp sc.T := by
      rw [← Real.exp_log (pow_pos val_fld_4070 _), Real.log_pow]
      exact Real.exp_le_exp.2 D.MatrixLinearNs2022.val_fld_5894.2
    rw [show 2 * sc.T = sc.T + sc.T by ring, Real.exp_add]
    exact mul_le_mul h_tot_deg_le_hyp_6 D.MatrixLinearNs2022.val_fld_4334 (by positivity) (Real.exp_pos _).le
  have diff_on_diff_exists_lem_8 := log_le_lem_722 hT (NumberField.house_nonneg _) (D.inf_place_exp_le_lem_6 v)
  have hκ : card_abs_prod_le_lem (fun o => (fun z : convexMeasureDef_696 w.D N × h_step_hyp_47426 => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) z.1) (D.zmodDef_102 v o, D.MatrixLinearNs2022.T₀ o) ≠
      D.MatrixLinearNs2022.V none o + D.ul v * D.MatrixLinearNs2022.V (some (.inr D.MatrixLinearNs2022.j)) o) ≤ (sc.T ^ 901)⁻¹ := ArtinGaloisNs2860.polynomial_rings_ne_zero_of_card_lem D v
  have hfA : ∀ γ ∈ Finset.univ.map (Function.Embedding.inl : σ₀ ↪ σ₀ ⊕ Unit),
      IsConvexMeasureEqPred184 (D.MatrixLinearNs2022.U γ) fun o => (D.zmodDef_102 v o, D.MatrixLinearNs2022.T₀ o) := by
    intro γ hγ
    simp only [Finset.mem_map, Function.Embedding.inl_apply] at hγ
    obtain ⟨a', -, rfl⟩ := hγ
    intro o o' h
    exact D.MatrixLinearNs2022.prop_fld_1116 a' o o' (congrArg Prod.snd h)
  obtain ⟨y, hyI, h_step_hyp_37684, hyc⟩ := D.cur.prop_fld_1622 (D.ul v) (D.off v) diff_on_diff_exists_lem_8 D.lo h_le_hyp_3136 h_exp_hyp_66 (convexMeasureDef_696 w.D N × h_step_hyp_47426) hcard
    _ h_step_hyp_21332 (fun z => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) z.1) hκ (Finset.univ.map Function.Embedding.inl) (by simp) hfA
  rw [ConvexMeasureNs1912.convex_measure_eq_lem_7406 D] at hyc
  have hg₀ : (coreArithmeticDef_198 (D.MatrixLinearNs2022.τ • D.ul v)).det = 1 := by simp [coreArithmeticDef_198, Matrix.det_fin_two_of]
  have hgx : (coreArithmeticDef_198 (D.MatrixLinearNs2022.τ • D.ul v)).map p.1.ι = matrixDef_26 (D.IsConvexMeasureExistsPred2 v) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [coreArithmeticDef_198, matrixDef_26, Data2.IsConvexMeasureExistsPred2]
  exact D.artin_galois_prop_of_matrix_det_lem (D.IsConvexMeasureExistsPred2 v) _ hg₀ hgx _ h_step_hyp_21332.1 D.mvpolyPolyProdDef_8 y hyI h_step_hyp_37684 hyc (D.ord v _) t ht

theorem matrix_linear_eq_zero_lem_292 (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.sumDef_244 - D.o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) (t • D.CoreArithmeticNs2796 D.MatrixLinearNs2022.X) D.polynomialRingsDef_44 := by
  classical
  have hc1 : 1 ≤ c := le_trans (by norm_num) D.prop_fld_1388
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_le_hyp_2972 : 1 ≤ g.β := by
    obtain ⟨-, -, h_step_hyp_55652, -⟩ := D.exp_eventually_lem_18.1.2
    exact le_trans (one_le_pow₀ (by linarith)) h_step_hyp_55652
  have h_le_hyp_3136 : 1 ≤ D.lo := h_le_hyp_2972.trans D.convex_measure_le_lem_1784
  have h_exp_hyp_66 : D.lo ≤ g.β * sc.T ^ 2 := D.lo_le.trans D.sum_le_lem_802
  obtain ⟨hX, -, -⟩ := convex_measure_iff_lem_102.1 D.MatrixLinearNs2022.deriv_norm_eventually_lem
  have hcard : (Fintype.card (convexMeasureDef_696 w.D N) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    have val_fld_4070 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have h_tot_deg_le_hyp_6 : (N : ℝ) ^ Fintype.card w.D ≤ Real.exp sc.T := by
      rw [← Real.exp_log (pow_pos val_fld_4070 _), Real.log_pow]
      exact Real.exp_le_exp.2 D.MatrixLinearNs2022.val_fld_5894.2
    exact h_tot_deg_le_hyp_6.trans (Real.exp_le_exp.2 (by linarith))
  have diff_on_diff_exists_lem_8 := log_le_lem_722 hT (NumberField.house_nonneg _) (D.inf_place_exp_le_lem_6 D.c₀)
  have hκ : card_abs_prod_le_lem (fun o => (fun z : convexMeasureDef_696 w.D N => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) z) (D.MatrixLinearNs2022.X o) ≠
      D.MatrixLinearNs2022.V none o + D.ul D.c₀ * D.MatrixLinearNs2022.V (some (.inr D.MatrixLinearNs2022.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
    rw [ConvexMeasureNs72.abs_eq_zero_lem_78 (fun o h => h (by simp [D.val_fld_3358, ArtinGaloisNs2146.V, CombinatoricsGraphNs232.artinGaloisDef_1058]))]
    positivity
  obtain ⟨y, hyI, h_step_hyp_37684, hyc⟩ := D.cur.prop_fld_1622 (D.ul D.c₀) (D.off D.c₀) diff_on_diff_exists_lem_8 D.lo h_le_hyp_3136 h_exp_hyp_66 (convexMeasureDef_696 w.D N) hcard
    D.MatrixLinearNs2022.X hX (fun z => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) z) hκ ∅ (by simp) (by simp)
  rw [ConvexMeasureNs1912.convex_measure_eq_lem_5456 D] at hyc
  have matrix_linear_exists_lem_288 : D.IsConvexMeasureExistsPred2 D.c₀ = ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) := by simp [Data2.IsConvexMeasureExistsPred2, D.val_fld_3358]
  have hg₀ : (coreArithmeticDef_198 (D.MatrixLinearNs2022.τ • D.ul D.c₀)).det = 1 := by simp [coreArithmeticDef_198, Matrix.det_fin_two_of]
  have hgx : (coreArithmeticDef_198 (D.MatrixLinearNs2022.τ • D.ul D.c₀)).map p.1.ι = matrixDef_26 ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) := by
    rw [← matrix_linear_exists_lem_288]; ext i j; fin_cases i <;> fin_cases j <;> simp [coreArithmeticDef_198, matrixDef_26, Data2.IsConvexMeasureExistsPred2]
  have hOr : (w.res p).CoreArithmeticNs28 D.cur.D.matrixLinearDef_38 (D.IsConvexMeasureExistsPred2 D.c₀) (2 * IsArtinGaloisEqPred842 sc g) ≤ g.β ^ 2 * sc.T ^ 40 := D.ord D.c₀ _
  rw [matrix_linear_exists_lem_288] at hOr
  exact D.artin_galois_prop_of_matrix_det_lem _ _ hg₀ hgx D.MatrixLinearNs2022.X hX.1 D.sumDef_244 y hyI h_step_hyp_37684 hyc hOr t ht

end Data2

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs650
