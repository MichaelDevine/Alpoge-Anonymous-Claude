module
public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGaloisExists
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart24
public import Proofs.MatrixLinear.FieldMatrixLinearInj
public import Proofs.ConvexMeasure.FieldIntegrableEq136
public import Proofs.ConvexMeasure.ArtinGaloisNs248IntegrableEq132
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ArtinDedekindLSeries.ArtinGaloisNs66
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734]
  {N : ℕ} [NeZero N] {AlgebraicNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]
  {MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers} {F : Finset (𝓞 L)} {cp : ArtinGaloisStruct10 w.toExt} {p : CoreArithmeticNs226 L}

private theorem log_le_lem_336 {T x : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ≤ T ^ 62) :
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

private theorem artin_galois_le_lem_178 {T β e : ℝ} (hT : 100 ≤ T) (he0 : 0 ≤ e) (he : e ≤ β ^ 2 * T ^ 30) :
    (1 + T) * ((5 + 3 * T) * e) ≤ β ^ 2 * T ^ 40 := by
  have val_fld_2864 : (0 : ℝ) ≤ T := by linarith
  have h1 : (1 + T) * (5 + 3 * T) ≤ T ^ 10 := by
    have h_dvd_hyp_98 : (100 : ℝ) ^ 8 ≤ T ^ 8 := pow_le_pow_left₀ (by norm_num) hT 8
    have : T ^ 10 = T ^ 8 * T ^ 2 := by ring
    nlinarith
  have hβ : 0 ≤ β ^ 2 * T ^ 30 := by positivity
  calc (1 + T) * ((5 + 3 * T) * e) = ((1 + T) * (5 + 3 * T)) * e := by ring
    _ ≤ T ^ 10 * (β ^ 2 * T ^ 30) := mul_le_mul h1 he he0 (by positivity)
    _ = β ^ 2 * T ^ 40 := by ring

private theorem artin_galois_prop_of_inj_card_lem_2 (CurveReduction : ArtinGaloisStruct100 MatrixLinearNs2022 F) (hc : 1000 ≤ c) (h_card_lt_hyp : w.ArtinGaloisNs1530 c sc g) (S : ConvexMeasureIncNs w.toConvexMeasureReductionNs cp p)
    {C : Type} [Fintype C] [Nonempty C] (hC : (Fintype.card C : ℝ) ≤ sc.T) (ul : C → 𝓞 L)
    (hul : Function.Injective fun v => p.1.ι (MatrixLinearNs2022.τ • ul v)) (h_ne_hyp_322 : ∀ v v', MatrixLinearNs2022.τ • ul v ≠ ((CurveReduction.cN v' : ℤ) : 𝓞 L))
    (h_step_hyp_20788 : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62)
    (h_eq_hyp_636 : ∀ v, card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (w.zmodDef_188 1 MatrixLinearNs2022.X (fun o => ul v * w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U (.inr MatrixLinearNs2022.j)) o)) o ≠
      w.artinGaloisDef_1058 1 MatrixLinearNs2022.X o + ul v * w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U (.inr MatrixLinearNs2022.j)) o) ≤ (sc.T ^ 901)⁻¹)
    {lo hi : ℝ} (h_le_hyp_10894 : g.β ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ g.β * sc.T ^ 2) (h_le_hyp_860 : MatrixLinearNs2022.ConvexMeasureNs1968 lo hi)
    (h_eq_hyp_4880 : hi / lo ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T)) :
    ∃ (T₀ h_step_hyp_18052 F₁ : w.W.M.F) (F₂ : C → w.W.M.F) (y : w.W.M.F) (x : C → w.W.M.F) (α₁ α₂ b : ℝ),
      S.res.primeDef_126 T₀ ⊞₂ S.res.primeDef_126 h_step_hyp_18052 = 0 ∧
      (∀ v, S.res.primeDef_126 F₁ ⊞₂ S.res.primeDef_126 (F₂ v) = S.res.primeDef_126 T₀) ∧
      ConvexMeasureNs836 y (IsArtinGaloisEqPred842 sc g) ∧ (∀ v, ConvexMeasureNs836 (x v) (IsArtinGaloisEqPred842 sc g)) ∧
      dist y (hi.toNNReal • F₁) ≤ 3 ∧ (∀ v, dist (x v) (lo.toNNReal • F₂ v) ≤ 3) ∧
      α₁ ≤ CurveReduction.D.matrixLinearDef_38.matrixDef_630 (matrixDef_26 OnePoint.infty) y (IsArtinGaloisEqPred842 sc g) - CurveReduction.D.matrixLinearDef_38.matrix_linear_le_lem_12 ∧
      (∀ v, α₂ ≤ CurveReduction.D.matrixLinearDef_38.matrixDef_630 (toF !![(1 : 𝓞 L), -(MatrixLinearNs2022.τ • ul v); 0, 1]) (x v) (IsArtinGaloisEqPred842 sc g)) ∧
      -b ≤ ∑ w', tensorLiouvilleDef_126 (CurveReduction.D.z w') h_step_hyp_18052 ∧
      hi * b - α₁ - hi / lo * α₂ + (1 + hi / lo) * 3 * (CurveReduction.err / 3) ≤ (5 + 3 * sc.T) * CurveReduction.err := by
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith only [hT]
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith only [hT]
  obtain ⟨-, -, h_step_hyp_55652, -⟩ := h_card_lt_hyp.1.2
  have h_le_hyp_2972 : 1 ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) h_step_hyp_55652
  have h_ne_zero_hyp_1696 : (0 : ℝ) < g.β := by linarith
  have h_le_hyp_3136 : 1 ≤ lo := le_trans h_le_hyp_2972 h_le_hyp_10894
  have h_le_hyp_15048 : 0 < lo := by linarith
  have h_sum_le_hyp_10 : 1 ≤ hi := le_trans h_le_hyp_3136 hlh
  have h_exp_hyp_66 : lo ≤ g.β * sc.T ^ 2 := le_trans hlh hhi
  have h_sum_hyp_8 := CurveReduction.convex_measure_le_lem_1566
  obtain ⟨hX, h_step_hyp_29582, -⟩ := convex_measure_iff_lem_102.1 MatrixLinearNs2022.deriv_norm_eventually_lem
  obtain ⟨-, h_step_hyp_18556, -⟩ := convex_measure_iff_lem_102.1 h_step_hyp_29582
  have h_eq_hyp_1366 : IsConvexMeasureEqPred184 (w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U (.inr MatrixLinearNs2022.j))) MatrixLinearNs2022.T₁ := fun o o' h => by
    simp only [CombinatoricsGraphNs232.artinGaloisDef_1058]; rw [MatrixLinearNs2022.prop_fld_922 MatrixLinearNs2022.j o o' h]
  obtain ⟨MatrixLinearNs2220, h_le_hyp_1628, h_le_hyp_9770, core_arithmetic_eq_lem_21894⟩ := artin_galois_exists_of_log_exp_lem w S MatrixLinearNs2022.X MatrixLinearNs2022.T₀ MatrixLinearNs2022.T₁ MatrixLinearNs2022.deriv_norm_eventually_lem MatrixLinearNs2022.val_fld_5894.2 MatrixLinearNs2022.val_fld_4334 MatrixLinearNs2022.card_le_fld_22
    (w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U (.inr MatrixLinearNs2022.j))) h_eq_hyp_1366
  have matrix_linear_eq_lem_5150 : Real.exp sc.T ≤ Real.exp (2 * sc.T) := Real.exp_le_exp.2 (by linarith)
  let f : h_step_hyp_44734 → 𝓞 L := fun t => if h : ∃ o, MatrixLinearNs2022.T₁ o = t then w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U (.inr MatrixLinearNs2022.j)) h.choose else 0
  have hf : ∀ o, f (MatrixLinearNs2022.T₁ o) = w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U (.inr MatrixLinearNs2022.j)) o := by
    intro o
    have h : ∃ o', MatrixLinearNs2022.T₁ o' = MatrixLinearNs2022.T₁ o := ⟨o, rfl⟩
    simp only [f, h, dite_true]
    exact h_eq_hyp_1366 _ _ h.choose_spec
  have hκ₁ : card_abs_prod_le_lem (fun o => f (MatrixLinearNs2022.T₁ o) ≠ MatrixLinearNs2022.V (some (.inr MatrixLinearNs2022.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
    rw [ConvexMeasureNs72.abs_eq_zero_lem_78 (fun o h => h (hf o))]
    positivity
  set A₁ : Finset (σ₀ ⊕ σ₁) := (Finset.univ.erase MatrixLinearNs2022.j).map Function.Embedding.inr with hA₁
  set A₂ : Finset (σ₀ ⊕ σ₁) := Finset.univ.map Function.Embedding.inl with hA₂
  have h_step_hyp_26102 : Sum.inr MatrixLinearNs2022.j ∉ A₁ := by simp [hA₁]
  have h_step_hyp_22228 : Sum.inr MatrixLinearNs2022.j ∉ A₂ := by simp [hA₂]
  have h_mem_hyp_366 : ∀ γ ∈ A₁, IsConvexMeasureEqPred184 (MatrixLinearNs2022.U γ) MatrixLinearNs2022.T₁ := by
    intro γ hγ
    simp only [hA₁, Finset.mem_map, Function.Embedding.inr_apply] at hγ
    obtain ⟨b', -, rfl⟩ := hγ
    exact MatrixLinearNs2022.prop_fld_922 b'
  obtain ⟨y, hyI, h_step_hyp_37684, hyc⟩ := CurveReduction.prop_fld_2176 hi h_sum_le_hyp_10 hhi h_step_hyp_44734 (MatrixLinearNs2022.card_le_fld_22.trans matrix_linear_eq_lem_5150) MatrixLinearNs2022.T₁ h_step_hyp_18556 f hκ₁ A₁ h_step_hyp_26102 h_mem_hyp_366
  let IsMvpolyPolyEqPred104 : C → towerBound → convexMeasureDef_696 w.D N × h_step_hyp_47426 := fun v o =>
    (w.zmodDef_188 1 MatrixLinearNs2022.X (fun o => ul v * w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U (.inr MatrixLinearNs2022.j)) o) o, MatrixLinearNs2022.T₀ o)
  have hcard : (Fintype.card (convexMeasureDef_696 w.D N × h_step_hyp_47426) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card]
    push_cast
    have val_fld_4070 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have h_tot_deg_le_hyp_6 : (N : ℝ) ^ Fintype.card w.D ≤ Real.exp sc.T := by
      rw [← Real.exp_log (pow_pos val_fld_4070 _), Real.log_pow]
      exact Real.exp_le_exp.2 MatrixLinearNs2022.val_fld_5894.2
    rw [show 2 * sc.T = sc.T + sc.T by ring, Real.exp_add]
    exact mul_le_mul h_tot_deg_le_hyp_6 MatrixLinearNs2022.val_fld_4334 (by positivity) (Real.exp_pos _).le
  have h_eq_hyp_1620 : ∀ v, ∃ convexMeasureDef_152 : w.W.M.F, ConvexMeasureNs836 convexMeasureDef_152 (IsArtinGaloisEqPred842 sc g) ∧
      dist convexMeasureDef_152 (lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.W (IsMvpolyPolyEqPred104 v)) ≤ 3 ∧
      CurveReduction.k * MatrixLinearNs2022.polynomialRingsDef_1168 lo A₂ - 2 * CurveReduction.err ≤
        CurveReduction.D.matrixLinearDef_38.matrixDef_630 (toF (coreArithmeticDef_198 (MatrixLinearNs2022.τ • ul v))) convexMeasureDef_152 (IsArtinGaloisEqPred842 sc g) := by
    intro v
    have h_step_hyp_21332 : MatrixLinearNs1134 (IsMvpolyPolyEqPred104 v) := ((core_arithmetic_eq_lem_21894 (ul v)).1)
    have diff_on_diff_exists_lem_8 : Real.log (1 + NumberField.house (ul v : L)) ≤ sc.T ^ 2 :=
      log_le_lem_336 hT (NumberField.house_nonneg _) (h_step_hyp_20788 v)
    have hκ₂ : card_abs_prod_le_lem (fun o => (fun z : convexMeasureDef_696 w.D N × h_step_hyp_47426 => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) z.1) (IsMvpolyPolyEqPred104 v o) ≠
        MatrixLinearNs2022.V none o + ul v * MatrixLinearNs2022.V (some (.inr MatrixLinearNs2022.j)) o) ≤ (sc.T ^ 901)⁻¹ := h_eq_hyp_636 v
    have h_mem_hyp_1258 : ∀ γ ∈ A₂, IsConvexMeasureEqPred184 (MatrixLinearNs2022.U γ) (IsMvpolyPolyEqPred104 v) := by
      intro γ hγ
      simp only [hA₂, Finset.mem_map, Function.Embedding.inl_apply] at hγ
      obtain ⟨a', -, rfl⟩ := hγ
      intro o o' h
      exact MatrixLinearNs2022.prop_fld_1116 a' o o' (congrArg Prod.snd h)
    exact CurveReduction.prop_fld_1622 (ul v) (fun v' => h_ne_hyp_322 v v') diff_on_diff_exists_lem_8 lo h_le_hyp_3136 h_exp_hyp_66 (convexMeasureDef_696 w.D N × h_step_hyp_47426) hcard (IsMvpolyPolyEqPred104 v) h_step_hyp_21332
      (fun z : convexMeasureDef_696 w.D N × h_step_hyp_47426 => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) z.1) hκ₂ A₂
      h_step_hyp_22228 h_mem_hyp_1258
  choose x hxI hxd hxc using h_eq_hyp_1620
  have hneg := CurveReduction.neg MatrixLinearNs2220 h_le_hyp_1628
  have h_sum_hyp_258 := ArtinGaloisNs248.convex_measure_prop_lem_352 MatrixLinearNs2022 (lt_of_lt_of_le h_ne_zero_hyp_1696 MatrixLinearNs2022.prop_fld_398) h_le_hyp_15048 hlh h_le_hyp_860
  have matrix_linear_eq_lem_5466 := CurveReduction.matrix_linear_le_lem_882
  have h_lt_hyp_894 : 0 ≤ hi / lo := div_nonneg (by linarith) h_le_hyp_15048.le
  have h_le_hyp_4874 : hi / lo ≤ sc.T := by
    have h1 : (1 : ℝ) - 1 / sc.T ≤ 1 := by
      have : 0 ≤ 1 / sc.T := by positivity
      linarith
    have h2 : (0 : ℝ) ≤ Fintype.card C := by positivity
    calc hi / lo ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T) := h_eq_hyp_4880
      _ ≤ (Fintype.card C : ℝ) * 1 := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ sc.T := by rw [mul_one]; exact hC
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ CurveReduction.k := by positivity
  have h_step_hyp_6868 : hi * (CurveReduction.err / (g.β * sc.T ^ 2)) ≤ CurveReduction.err := by
    have hpos : 0 < g.β * sc.T ^ 2 := by positivity
    rw [mul_div_assoc', div_le_iff₀ hpos]
    exact mul_le_mul_of_nonneg_right hhi h_sum_hyp_8 |>.trans_eq (by ring)
  refine ⟨MatrixLinearNs2220.top w.W, MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.W, IsMvpolyPolyIdealEqZeroPred12 w.W MatrixLinearNs2022.T₁, fun v => IsMvpolyPolyIdealEqZeroPred12 w.W (IsMvpolyPolyEqPred104 v), y, x,
    CurveReduction.k * MatrixLinearNs2022.polynomialRingsDef_1168 hi A₁ - 2 * CurveReduction.err - (CurveReduction.k * MatrixLinearNs2022.D₁ + CurveReduction.err), CurveReduction.k * MatrixLinearNs2022.polynomialRingsDef_1168 lo A₂ - 2 * CurveReduction.err,
    CurveReduction.k * sumDef_352 sc.n MatrixLinearNs2022.b + CurveReduction.err / (g.β * sc.T ^ 2), h_le_hyp_9770, fun v => (core_arithmetic_eq_lem_21894 (ul v)).2, hyI, hxI, ?_, hxd,
    ?_, ?_, ?_, ?_⟩
  · simpa using h_step_hyp_37684
  · linarith
  · intro v
    have := hxc v
    simpa [coreArithmeticDef_198] using this
  · linarith
  · have hk : CurveReduction.k * (hi * sumDef_352 sc.n MatrixLinearNs2022.b) ≤
        CurveReduction.k * (MatrixLinearNs2022.polynomialRingsDef_1168 hi A₁ - MatrixLinearNs2022.D₁ + hi / lo * MatrixLinearNs2022.polynomialRingsDef_1168 lo A₂) := mul_le_mul_of_nonneg_left h_sum_hyp_258 core_arithmetic_exists_lem_758
    have matrix_linear_eq_lem_9940 : (1 + hi / lo) * 3 * (CurveReduction.err / 3) = (1 + hi / lo) * CurveReduction.err := by ring
    rw [matrix_linear_eq_lem_9940]
    have h_step_hyp_12360 : hi / lo * CurveReduction.err ≤ sc.T * CurveReduction.err := mul_le_mul_of_nonneg_right h_le_hyp_4874 h_sum_hyp_8
    nlinarith [hk, h_step_hyp_6868, h_step_hyp_12360]

theorem artin_galois_prop_of_inj_card_lem (CurveReduction : ArtinGaloisStruct100 MatrixLinearNs2022 F) (hc : 1000 ≤ c) (h_card_lt_hyp : w.ArtinGaloisNs1530 c sc g) (S : ConvexMeasureIncNs w.toConvexMeasureReductionNs cp p)
    {C : Type} [Fintype C] [Nonempty C] (hC : (Fintype.card C : ℝ) ≤ sc.T) (ul : C → 𝓞 L)
    (hul : Function.Injective fun v => p.1.ι (MatrixLinearNs2022.τ • ul v)) (h_ne_hyp_322 : ∀ v v', MatrixLinearNs2022.τ • ul v ≠ ((CurveReduction.cN v' : ℤ) : 𝓞 L))
    (h_step_hyp_20788 : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62)
    (h_eq_hyp_636 : ∀ v, card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (w.zmodDef_188 1 MatrixLinearNs2022.X (fun o => ul v * w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U (.inr MatrixLinearNs2022.j)) o)) o ≠
      w.artinGaloisDef_1058 1 MatrixLinearNs2022.X o + ul v * w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U (.inr MatrixLinearNs2022.j)) o) ≤ (sc.T ^ 901)⁻¹)
    {lo hi : ℝ} (h_le_hyp_10894 : g.β ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ g.β * sc.T ^ 2) (h_le_hyp_860 : MatrixLinearNs2022.ConvexMeasureNs1968 lo hi)
    (h_eq_hyp_4880 : hi / lo ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T)) (v : C) (q : ℕ) :
    S.res.CoreArithmeticNs28 CurveReduction.D.matrixLinearDef_38 (p.1.ι (MatrixLinearNs2022.τ • ul v) : OnePoint (PrimeZmodPrimeStruct p.1.P)) q ≤ g.β ^ 2 * sc.T ^ 40 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith only [hT]
  obtain ⟨-, -, h_step_hyp_55652, -⟩ := h_card_lt_hyp.1.2
  have h_ne_zero_hyp_1696 : (0 : ℝ) < g.β := lt_of_lt_of_le (pow_pos val_fld_2864 _) h_step_hyp_55652
  have h_le_hyp_15048 : 0 < lo := lt_of_lt_of_le h_ne_zero_hyp_1696 h_le_hyp_10894
  obtain ⟨T₀, h_step_hyp_18052, F₁, F₂, y, x, α₁, α₂, b, h_step_hyp_26376, hF, hy, hx, h_step_hyp_37684, hxd, h₁, h₂, hb, hE⟩ :=
    artin_galois_prop_of_inj_card_lem_2 CurveReduction hc h_card_lt_hyp S hC ul hul h_ne_hyp_322 h_step_hyp_20788 h_eq_hyp_636 h_le_hyp_10894 hlh hhi h_le_hyp_860 h_eq_hyp_4880
  have h_step_hyp_56588 : 0 < lo.toNNReal := Real.toNNReal_pos.2 h_le_hyp_15048
  have h_step_hyp_30462 : lo.toNNReal ≤ hi.toNNReal := Real.toNNReal_le_toNNReal hlh
  have hθ : (0 : ℝ) < 1 / sc.T := by positivity
  have h_le_hyp_10488 : 1 / sc.T ≤ 1 := by rw [div_le_one val_fld_2864]; linarith
  have h_step_hyp_34268 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ (by linarith)
  have h_step_hyp_42744 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ h_le_hyp_15048.le
  have h_mem_hyp_3296 : ((hi.toNNReal : ℝ) / (lo.toNNReal : ℝ)) ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T) := by
    rw [h_step_hyp_34268, h_step_hyp_42744]; exact h_eq_hyp_4880
  have hr : norm_integral_eq_of_measurable_lem (CurveReduction.D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ≤ CurveReduction.err / 3 := by linarith [CurveReduction.card_abs_le_of_inj_lem]
  set q₁ := max q (2 * IsArtinGaloisEqPred842 sc g) with hq₁
  have hq : 2 * IsArtinGaloisEqPred842 sc g ≤ q₁ := le_max_right _ _
  have key := CoreArithmeticNs2216.matrix_linear_exists_lem_456 S.res CurveReduction.D h_step_hyp_56588 h_step_hyp_30462 hθ h_le_hyp_10488 (fun v => MatrixLinearNs2022.τ • ul v) hul h_mem_hyp_3296 F₂ h_step_hyp_26376 hF hq
    x hy hx h_step_hyp_37684 hxd h₁ h₂ hb hr v
  rw [h_step_hyp_34268, h_step_hyp_42744] at key
  have hmono := CoreArithmeticNs2216.mono_eq_of_zmod_lem_2 S.res CurveReduction.D.matrixLinearDef_38 (p.1.ι (MatrixLinearNs2022.τ • ul v) : OnePoint (PrimeZmodPrimeStruct p.1.P))
    (le_max_left q (2 * IsArtinGaloisEqPred842 sc g))
  have hmax : max (hi * b - α₁ - hi / lo * α₂ + (1 + hi / lo) * 3 * (CurveReduction.err / 3)) 0 ≤ (5 + 3 * sc.T) * CurveReduction.err :=
    max_le hE (by have := CurveReduction.convex_measure_le_lem_1566; positivity)
  have h_ideal_le_hyp_20 : 1 + 1 / (1 / sc.T) = 1 + sc.T := by rw [one_div_one_div]
  calc _ ≤ _ := hmono
    _ ≤ _ := key
    _ ≤ (1 + sc.T) * ((5 + 3 * sc.T) * CurveReduction.err) := by
      rw [h_ideal_le_hyp_20]; exact mul_le_mul_of_nonneg_left hmax (by linarith)
    _ ≤ g.β ^ 2 * sc.T ^ 40 := artin_galois_le_lem_178 hT CurveReduction.convex_measure_le_lem_1566 CurveReduction.core_arithmetic_le_lem_4212

theorem artin_galois_prop_of_inj_card_lem_4 (CurveReduction : ArtinGaloisStruct100 MatrixLinearNs2022 F) (hc : 1000 ≤ c) (h_card_lt_hyp : w.ArtinGaloisNs1530 c sc g) (S : ConvexMeasureIncNs w.toConvexMeasureReductionNs cp p)
    {C : Type} [Fintype C] [Nonempty C] (hC : (Fintype.card C : ℝ) ≤ sc.T) (ul : C → 𝓞 L)
    (hul : Function.Injective fun v => p.1.ι (MatrixLinearNs2022.τ • ul v)) (h_ne_hyp_322 : ∀ v v', MatrixLinearNs2022.τ • ul v ≠ ((CurveReduction.cN v' : ℤ) : 𝓞 L))
    (h_step_hyp_20788 : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62)
    (h_eq_hyp_636 : ∀ v, card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (w.zmodDef_188 1 MatrixLinearNs2022.X (fun o => ul v * w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U (.inr MatrixLinearNs2022.j)) o)) o ≠
      w.artinGaloisDef_1058 1 MatrixLinearNs2022.X o + ul v * w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U (.inr MatrixLinearNs2022.j)) o) ≤ (sc.T ^ 901)⁻¹)
    {lo hi : ℝ} (h_le_hyp_10894 : g.β ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ g.β * sc.T ^ 2) (h_le_hyp_860 : MatrixLinearNs2022.ConvexMeasureNs1968 lo hi)
    (h_eq_hyp_4880 : hi / lo ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T)) (q : ℕ) :
    ∑ v, S.res.CoreArithmeticNs28 CurveReduction.D.matrixLinearDef_38 (p.1.ι (MatrixLinearNs2022.τ • ul v) : OnePoint (PrimeZmodPrimeStruct p.1.P)) q ≤ g.β ^ 2 * sc.T ^ 40 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith only [hT]
  obtain ⟨-, -, h_step_hyp_55652, -⟩ := h_card_lt_hyp.1.2
  have h_ne_zero_hyp_1696 : (0 : ℝ) < g.β := lt_of_lt_of_le (pow_pos val_fld_2864 _) h_step_hyp_55652
  have h_le_hyp_15048 : 0 < lo := lt_of_lt_of_le h_ne_zero_hyp_1696 h_le_hyp_10894
  obtain ⟨T₀, h_step_hyp_18052, F₁, F₂, y, x, α₁, α₂, b, h_step_hyp_26376, hF, hy, hx, h_step_hyp_37684, hxd, h₁, h₂, hb, hE⟩ :=
    artin_galois_prop_of_inj_card_lem_2 CurveReduction hc h_card_lt_hyp S hC ul hul h_ne_hyp_322 h_step_hyp_20788 h_eq_hyp_636 h_le_hyp_10894 hlh hhi h_le_hyp_860 h_eq_hyp_4880
  have h_step_hyp_56588 : 0 < lo.toNNReal := Real.toNNReal_pos.2 h_le_hyp_15048
  have h_step_hyp_30462 : lo.toNNReal ≤ hi.toNNReal := Real.toNNReal_le_toNNReal hlh
  have hθ : (0 : ℝ) < 1 / sc.T := by positivity
  have h_le_hyp_10488 : 1 / sc.T ≤ 1 := by rw [div_le_one val_fld_2864]; linarith
  have h_step_hyp_34268 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ (by linarith)
  have h_step_hyp_42744 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ h_le_hyp_15048.le
  have h_mem_hyp_3296 : ((hi.toNNReal : ℝ) / (lo.toNNReal : ℝ)) ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T) := by
    rw [h_step_hyp_34268, h_step_hyp_42744]; exact h_eq_hyp_4880
  have hr : norm_integral_eq_of_measurable_lem (CurveReduction.D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ≤ CurveReduction.err / 3 := by linarith [CurveReduction.card_abs_le_of_inj_lem]
  set q₁ := max q (2 * IsArtinGaloisEqPred842 sc g) with hq₁
  have hq : 2 * IsArtinGaloisEqPred842 sc g ≤ q₁ := le_max_right _ _
  have key := CoreArithmeticNs2216.matrix_linear_prop_of_inj_card_lem S.res CurveReduction.D h_step_hyp_56588 h_step_hyp_30462 hθ h_le_hyp_10488 (fun v => MatrixLinearNs2022.τ • ul v) hul h_mem_hyp_3296 F₂ h_step_hyp_26376 hF
    hq x hy hx h_step_hyp_37684 hxd h₁ h₂ hb hr
  rw [h_step_hyp_34268, h_step_hyp_42744] at key
  have hmono : ∑ v, S.res.CoreArithmeticNs28 CurveReduction.D.matrixLinearDef_38 (p.1.ι (MatrixLinearNs2022.τ • ul v) : OnePoint (PrimeZmodPrimeStruct p.1.P)) q ≤
      ∑ v, S.res.CoreArithmeticNs28 CurveReduction.D.matrixLinearDef_38 (p.1.ι (MatrixLinearNs2022.τ • ul v) : OnePoint (PrimeZmodPrimeStruct p.1.P)) q₁ :=
    Finset.sum_le_sum fun v _ => CoreArithmeticNs2216.mono_eq_of_zmod_lem_2 S.res CurveReduction.D.matrixLinearDef_38 _ (le_max_left q (2 * IsArtinGaloisEqPred842 sc g))
  have hmax : max (hi * b - α₁ - hi / lo * α₂ + (1 + hi / lo) * 3 * (CurveReduction.err / 3)) 0 ≤ (5 + 3 * sc.T) * CurveReduction.err :=
    max_le hE (by have := CurveReduction.convex_measure_le_lem_1566; positivity)
  have h_ideal_le_hyp_20 : 1 / (1 / sc.T) = sc.T := one_div_one_div _
  have hnum := artin_galois_le_lem_178 hT CurveReduction.convex_measure_le_lem_1566 CurveReduction.core_arithmetic_le_lem_4212
  have hpos : 0 ≤ (5 + 3 * sc.T) * CurveReduction.err := by have := CurveReduction.convex_measure_le_lem_1566; positivity
  calc _ ≤ _ := hmono
    _ ≤ _ := key
    _ ≤ sc.T * ((5 + 3 * sc.T) * CurveReduction.err) := by
      rw [h_ideal_le_hyp_20]; exact mul_le_mul_of_nonneg_left hmax val_fld_2864.le
    _ ≤ (1 + sc.T) * ((5 + 3 * sc.T) * CurveReduction.err) := by nlinarith
    _ ≤ g.β ^ 2 * sc.T ^ 40 := hnum

end ArtinDedekindLSeries.ArtinGaloisNs66
