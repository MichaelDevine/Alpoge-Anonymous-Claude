module
public import Proofs.ConvexMeasure.ConvexMeasureNs506CombinatoricsGraphNsPart5
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506
open CoreArithmeticNs3666

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {s : Sc} {n C₀ : ℕ}
  (h : CombinatoricsGraphNs s n C₀ p)

omit [NeZero p] in
theorem convex_measure_prop_lem_846 {Γ Δ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] {y : (towerBound → Γ) → W.M.F}
    (hy : Eqv y) (l : ℝ≥0) {E L : towerBound → Γ} {Q : towerBound → Δ} (hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E Q)) (hL : MatrixLinearNs1134 L)
    (hi : Indep (mvpoly_poly_eq_lem_28 E Q) L) :
    absDef_484 L (y (fun ω => E ω - L ω) ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 E Q)) = exp_le_of_measurable_lem W l y L := by
  obtain ⟨submoduleDef_44, artinGaloisDef_656, h_step_hyp_7260⟩ := convex_measure_iff_lem_102.1 hu
  obtain ⟨uD, h_step_hyp_52856⟩ := convex_measure_eq_lem_2688 submoduleDef_44 (hi.mono (convex_measure_eq_lem_7102 E Q) (core_arithmetic_eq_lem_17244 L)) (core_arithmetic_eq_lem_17244 L)
  have mvpolyPolyLogDef_4 : Indep Q (mvpoly_poly_eq_lem_28 L E) := (hi.symm.convex_measure_eq_lem_18 h_step_hyp_7260).1.symm
  have mvpolyPolyDerivDef_68 : IsConvexMeasureEqPred184 (fun ω => E ω - L ω) (mvpoly_poly_eq_lem_28 L E) := by tac_step_22
  have h_eq_hyp_8096 : ConvexMeasureConeNs14 (l • IsMvpolyPolyIdealEqZeroPred12 W Q) := (convex_measure_eq_lem_3042 artinGaloisDef_656.1).smul l
  have mvpolyPolyProdDef_12 : ConvexMeasureConeNs2 Q (l • IsMvpolyPolyIdealEqZeroPred12 W Q) := convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 artinGaloisDef_656.1) l
  have polynomial_rings_eq_lem_7266 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 L E) (y fun ω => E ω - L ω) := (hy.polynomial_rings_exists_lem uD).mono mvpolyPolyDerivDef_68
  have artinGaloisDef_1418 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 L E) (l • IsMvpolyPolyIdealEqZeroPred12 W E) := convex_measure_eq_lem_7566 ((convex_measure_eq_lem_6708 submoduleDef_44.1).mono (inj_eq_lem_156 L E)) l
  have sum : (fun ω => L ω + (E ω - L ω)) = E := funext fun ω => add_sub_cancel _ _
  rw [(convex_measure_eq_zero_lem_1022 h_step_hyp_7260).1, convex_measure_eq_lem_5054, convex_measure_eq_lem_5090 (l • IsMvpolyPolyIdealEqZeroPred12 W E), ← convex_measure_eq_lem_6716 mvpolyPolyLogDef_4 h_eq_hyp_8096 mvpolyPolyProdDef_12 polynomial_rings_eq_lem_7266 artinGaloisDef_1418,
    convex_measure_eq_lem_982 mvpolyPolyLogDef_4 (convex_measure_eq_lem_7102 L E) h_eq_hyp_8096 mvpolyPolyProdDef_12 (convex_measure_eq_lem_178 polynomial_rings_eq_lem_7266 artinGaloisDef_1418), convex_measure_eq_lem_2370 hy l (matrix_linear_prop_of_lin_indep_zmod_lem_2 hL uD h_step_hyp_52856.symm),
    sum]

include h
omit [NeZero p] [W.IsDense] in
theorem convex_measure_le_of_log_zmod_lem_8 {q m : ℕ} [NeZero q] [NeZero m] (hq : Real.log q ≤ s.J) {X : towerBound → ZMod q}
    {E : towerBound → ZMod m} {Q : towerBound → Fin (q / m)} (hX : Loc X) (hu : Loc (mvpoly_poly_eq_lem_28 E Q))
    (hpr : card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 X ω ≠ core_arithmetic_iff_lem_206 E ω + m * (Q ω : ℕ)) ≤ s.J⁻¹ ^ 3) :
    dist (IsMvpolyPolyIdealEqZeroPred12 W X) (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 E Q)) ≤ 2 * ackermannBound s := by
  let f : ZMod m × Fin (q / m) → ℕ := fun e => e.1.val + m * e.2
  have lt : ∀ e, f e < q := fun e => show e.1.val + m * e.2 < q by
    nlinarith [e.1.val_lt, Nat.mul_le_mul_left m e.2.isLt, Nat.mul_div_le q m]
  have u : ∀ e, f e / m = e.2 ∧ f e % m = e.1.val := fun e =>
    (Nat.div_mod_unique (NeZero.pos m)).2 ⟨rfl, e.1.val_lt⟩
  have inj : Function.Injective f := fun e e' h => Prod.ext
    (ZMod.val_injective m (by rw [← (u e).2, h, (u e').2]))
    (Fin.ext (by rw [← (u e).1, h, (u e').1]))
  let Z : towerBound → ZMod q := fun ω => (f (mvpoly_poly_eq_lem_28 E Q ω) : ZMod q)
  have statement_type_bridge : IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 E Q) = IsMvpolyPolyIdealEqZeroPred12 W Z := by
    refine convex_measure_eq_lem_5488 (fun ω ω' e => inj ?_) (fun ω ω' e => by simp only [Z, e])
    rw [← Nat.mod_eq_of_lt (lt _), ← Nat.mod_eq_of_lt (lt (mvpoly_poly_eq_lem_28 E Q ω'))]
    exact (ZMod.natCast_eq_natCast_iff' _ _ q).1 e
  have card : ∀ Y : towerBound → ZMod q, (Set.range Y).ncard ≤ q := fun Y =>
    (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp [Set.ncard_univ])
  rw [statement_type_bridge]
  refine convex_measure_le_of_log_ncard_lem (by linarith [h.combinatorics_graph_le_lem_480]) hX (hu.comp fun e => (f e : ZMod q)) (card X) (card Z) hq
    ((convex_measure_iff_lem_124 fun ω coeff_ne_zero_of_val_lem heq => coeff_ne_zero_of_val_lem ?_).trans hpr)
  rw [← zmod_le_lem_2 X ω, heq]; simp [Z, f, core_arithmetic_iff_lem_206]

theorem zmod_exists_lem_60 {T : TowerConstants W n s.lam s.IsConvexMeasureLePred} {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q]
    (hq : Real.log q ≤ s.J) (h_eq_hyp_1520 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hle : p ^ n ≤ q) {ρ : ℝ≥0}
    (hρ : 1 ≤ ρ) (h_le_hyp_10960 : ρ ≤ s.lam)
    {X' : towerBound → ZMod q} {V : towerBound → ℤ} (hX : MatrixLinearNs1134 X') (hi : Indep X' V) {m : ℝ}
    (hm : ∀ ω, |(V ω : ℝ)| ≤ m) (matrix_linear_iff_lem_194 : m / q ≤ s.J⁻¹ ^ 5) {X₀ L₀ : towerBound → ZMod (p ^ n)}
    (h_step_hyp_52420 : MatrixLinearNs1134 X₀)
    (h_step_hyp_90 : card_abs_prod_le_lem (fun ω => X₀ ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 X') ω) ≤ 2 * s.J⁻¹ ^ 5) (h_step_hyp_59308 : MatrixLinearNs1134 L₀)
    (h_step_hyp_5094 : card_abs_prod_le_lem (fun ω => L₀ ω ≠ matrixLinearDef_666 _ V ω) ≤ 2 * s.J⁻¹ ^ 5) :
    ∃ E₀, ConvexMeasureNs1482 s E₀ (core_arithmetic_iff_lem_206 X') ∧ ∀ E, ConvexMeasureNs1482 s E V →
      dist (absDef_484 V (ρ • T.q j E₀ ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_12 X' V))) (s.idealNormIdealDiscrDef_2 • T.G (j + 1) E) ≤
        √(s.lam ^ 2 / ρ) + 3 := by
  obtain ⟨h_step_hyp_18576, h_step_hyp_1352⟩ := convex_measure_prop_of_zmod_lem_138 hX hi (core_arithmetic_eq_lem_17244 V)
  have polynomial_rings_eq_lem_1896 : IsConvexMeasureEqPred184 (matrixLinearDef_666 (p ^ n) V) V := by tac_step_22
  obtain ⟨L, h_step_hyp_62058, h_step_hyp_24170, contDef_4⟩ := convex_measure_ne_lem_66 h_step_hyp_1352.symm polynomial_rings_eq_lem_1896 h_step_hyp_59308
  obtain ⟨E, Q, h_step_hyp_50036, h_step_hyp_7260, pS⟩ := supp_abs_exists_lem hle h_step_hyp_18576 h_step_hyp_24170.symm
  have h_step_hyp_30286 : Indep (mvpoly_poly_eq_lem_28 E Q) V := h_step_hyp_7260.mono (core_arithmetic_eq_lem_17244 _) (inj_eq_lem_156 L V)
  have submoduleDef_44 := (convex_measure_iff_lem_102.1 h_step_hyp_50036).1
  obtain ⟨h_step_hyp_30172, -⟩ := convex_measure_eq_lem_2688 submoduleDef_44 (h_step_hyp_30286.mono (convex_measure_eq_lem_7102 E Q) (core_arithmetic_eq_lem_17244 V)) polynomial_rings_eq_lem_1896
  obtain ⟨uD, -⟩ := convex_measure_eq_lem_2688 submoduleDef_44 (h_step_hyp_7260.mono (convex_measure_eq_lem_7102 E Q) (convex_measure_eq_lem_7102 L V)) (core_arithmetic_eq_lem_17244 L)
  obtain ⟨p₄, h4⟩ := h.tendstoCardNcardDef 3; obtain ⟨p₅, h5⟩ := h.tendstoCardNcardDef 4
  have matrix_eq_zero_lem_168 := h.convex_measure_le_lem_854; have hl := h.log_card_zmod_le_lem_14
  have h_step_hyp_16466 : card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X' V) ω ≠ core_arithmetic_iff_lem_206 E ω + ((p ^ n : ℕ) : ℤ) * (Q ω : ℕ)) ≤ s.J⁻¹ ^ 5 :=
    pS.trans (by push_cast; exact h_eq_hyp_1520)
  have z : (((p ^ n : ℕ) : ℤ) : ZMod (p ^ n)) = 0 := by rw [Int.cast_natCast, ZMod.natCast_self]
  refine ⟨fun ω => E ω - matrixLinearDef_666 (p ^ n) V ω, ⟨h_step_hyp_30172, (convex_measure_le_lem_1206 h_step_hyp_16466 ((convex_measure_ne_lem_50 hX hi hm).trans matrix_linear_iff_lem_194)
    fun ω e₁ e₂ => not_not.2 ?_).trans (by linarith)⟩, fun h_mvpoly_poly_hyp_118 h_ideal_hyp_78 => ?_⟩
  · have e : core_arithmetic_iff_lem_206 E ω = core_arithmetic_iff_lem_206 X' ω + V ω - ((p ^ n : ℕ) : ℤ) * (Q ω : ℕ) := by
      linarith [not_not.1 e₁, not_not.1 e₂]
    show E ω - ((V ω : ℤ) : ZMod (p ^ n)) = ((core_arithmetic_iff_lem_206 X' ω : ℤ) : ZMod (p ^ n))
    rw [← zmod_le_lem_2 E ω, e]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, z, zero_mul, sub_zero,
      add_sub_cancel_right]
  have hy : Eqv fun E' => ρ • T.q j E' := convex_measure_eq_lem_2526 (T.prop_fld_360 j hj).eqv ρ
  have h_step_hyp_13102 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E Q) (s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 E Q)) := convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 h_step_hyp_50036.1) _
  have mvpolyPolyDerivDef_68 : IsConvexMeasureEqPred184 (fun ω => E ω - L ω) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E Q) L) := by tac_step_22
  have f₀ : IsConvexMeasureEqPred184 (fun ω => E ω - matrixLinearDef_666 (p ^ n) V ω) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E Q) (matrixLinearDef_666 (p ^ n) V)) := by tac_step_22
  have matrixLinearDef_580 := convex_measure_eq_lem_178 (convex_measure_prop_lem_1136 (T.prop_fld_360 j hj).eqv uD mvpolyPolyDerivDef_68 ρ) (h_step_hyp_13102.mono (convex_measure_eq_lem_7102 _ L))
  have h_eq_hyp_280 := convex_measure_eq_lem_178 (convex_measure_prop_lem_1136 (T.prop_fld_360 j hj).eqv h_step_hyp_30172 f₀ ρ)
    (h_step_hyp_13102.mono (convex_measure_eq_lem_7102 _ (matrixLinearDef_666 (p ^ n) V)))
  have h_step_hyp_3158 : IsConvexMeasureEqPred184 (matrixLinearDef_666 (p ^ n) V) (mvpoly_poly_eq_lem_28 L V) := by tac_step_22
  have d₂ : dist (absDef_484 V (ρ • T.q j (fun ω => E ω - matrixLinearDef_666 (p ^ n) V ω) ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 E Q)))
      (exp_le_of_measurable_lem W s.idealNormIdealDiscrDef_2 (fun E' => ρ • T.q j E') L) ≤ ρ * (2 * 0 + 4 * convexMeasureDef_912 s.IsConvexMeasureLePred s.lam * ackermannBound s) := by
    rw [← convex_measure_prop_lem_846 hy s.idealNormIdealDiscrDef_2 h_step_hyp_50036 h_step_hyp_62058 (h_step_hyp_7260.mono (core_arithmetic_eq_lem_17244 _) (convex_measure_eq_lem_7102 L V)), convex_measure_eq_lem_1676 h_step_hyp_30286 polynomial_rings_eq_lem_1896 h_eq_hyp_280,
      ← convex_measure_eq_lem_1676 h_step_hyp_7260 h_step_hyp_3158 h_eq_hyp_280, ← convex_measure_eq_lem_1676 h_step_hyp_7260 (convex_measure_eq_lem_7102 L V) matrixLinearDef_580]
    refine (convex_measure_le_lem_992 _ _ _).trans ((core_arithmetic_ne_zero_lem_660 _ _ _).trans_eq (CoreArithmeticNs3666.convex_measure_eq_zero_lem _ _ _) |>.trans
      (mul_le_mul_of_nonneg_left
        (sum_ne_zero_of_abs_lem matrix_eq_zero_lem_168 hl (T.prop_fld_360 j hj).eqv (val_iff_lem.1 (T.core_arithmetic_eq_lem_5852 j hj)) h_step_hyp_30172 uD ?_) ρ.2))
    exact (convex_measure_iff_lem_124 fun ω hA hB => hA (by rw [hB])).trans (contDef_4.trans (by linarith))
  have d₃ : dist (exp_le_of_measurable_lem W s.idealNormIdealDiscrDef_2 (fun E' => ρ • T.q j E') L) (s.idealNormIdealDiscrDef_2 • T.G (j + 1) L) ≤
      √(s.lam ^ 2 / ρ) := (le_abs_self _).trans (Real.abs_le_sqrt (T.prop_fld_464 j hj ρ hρ L h_step_hyp_62058).2)
  have h_step_hyp_47104 : card_abs_prod_le_lem (fun ω => L ω ≠ h_mvpoly_poly_hyp_118 ω) ≤ s.J⁻¹ ^ 3 := (convex_measure_le_lem_1206 contDef_4 h_ideal_hyp_78.2
    fun ω e e' ne => ne ((not_not.1 e).trans (not_not.1 e').symm)).trans (by linarith)
  have h_step_hyp_28846 := (CoreArithmeticNs3666.convex_measure_eq_zero_lem s.idealNormIdealDiscrDef_2 (T.G (j + 1) L) (T.G (j + 1) h_mvpoly_poly_hyp_118)).trans_le
    (mul_le_mul_of_nonneg_left
      (sum_ne_zero_of_abs_lem matrix_eq_zero_lem_168 hl (T.convex_measure_le_lem_3974 (j + 1) hj).eqv (convex_measure_eq_lem_6786 (T.convex_measure_prop_lem_922 (j + 1) hj)) h_step_hyp_62058 h_ideal_hyp_78.1 h_step_hyp_47104) s.idealNormIdealDiscrDef_2.2)
  have h_eq_hyp_7308 := convex_measure_le_of_log_zmod_lem_8 (W := W) h hq h_step_hyp_18576.1 h_step_hyp_50036.1 (h_step_hyp_16466.trans (by linarith))
  have hl₂ : 2 ≤ s.lam := by linarith [h.convex_measure_le_lem_2478, h.prop_fld_270]
  have h_log_ne_zero_hyp : (s.idealNormIdealDiscrDef_2 : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have ht := h.prop_fld_270; unfold Sc.t at ht
  have he : s.IsConvexMeasureLePred ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have hhi : (convexMeasureDef_912 s.IsConvexMeasureLePred s.lam : ℝ) ≤ 2 * s.lam := by
    rw [convexMeasureDef_912, Real.coe_toNNReal', PlacedTensorLiouville.MatrixLinearNs370.polynomial_rings_prop_lem_12]; exact max_le (by nlinarith) (by linarith)
  have k₀ := sqrt_le_lem_72 s
  have B : s.lam * ackermannBound s ≤ 32⁻¹ := by nlinarith [h.artin_galois_le_lem_42, mul_nonneg (by linarith : 0 ≤ s.lam) k₀]
  have C : (ρ : ℝ) * convexMeasureDef_912 s.IsConvexMeasureLePred s.lam * ackermannBound s ≤ s.lam * (2 * s.lam) * ackermannBound s :=
    mul_le_mul_of_nonneg_right (mul_le_mul h_le_hyp_10960 hhi (by positivity) (by linarith)) k₀
  refine ((dist_triangle _ _ _).trans (add_le_add ((dist_triangle4 _ _ _ _).trans
    (add_le_add (add_le_add ((convex_measure_le_lem_992 V _ _).trans ((convex_measure_le_lem_2110 _ _ _).trans_eq
      (CoreArithmeticNs3666.convex_measure_eq_zero_lem _ _ _))) d₂) d₃)) h_step_hyp_28846)).trans ?_
  have e₁ := mul_le_mul_of_nonneg_left h_eq_hyp_7308 (by linarith : (0 : ℝ) ≤ s.lam)
  rw [h_log_ne_zero_hyp, NNReal.coe_one]
  linarith [h.artin_galois_le_lem_42]

theorem matrixDef_316 {x x' : (towerBound → ZMod (p ^ n)) → W.M.F} {X Y : towerBound → ℤ} {Q : ℤ} {E' L₀ : towerBound → ZMod (p ^ n)}
    (hx : ConvexMeasureStruct116 x) (hx' : ConvexMeasureStruct116 x') (le : Le x (IsMvpolyPolyIdealEqZeroPred12 W)) (h_step_hyp_59308 : MatrixLinearNs1134 L₀)
    (h_step_hyp_5094 : card_abs_prod_le_lem (fun ω => L₀ ω ≠ matrixLinearDef_666 _ (fun ω => X ω + Q * Y ω) ω) ≤ 2 * s.J⁻¹ ^ 5) (h_step_hyp_9118 : MatrixLinearNs1134 E')
    (hi : Indep E' fun ω => X ω + Q * Y ω) (h_step_hyp_42814 : card_abs_prod_le_lem (fun ω => E' ω ≠ matrixLinearDef_666 _ Y ω) ≤ s.J⁻¹ ^ 5) :
    ∃ E₁ E₂, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) ∧ card_abs_prod_le_lem (fun ω => E₁ ω ≠ matrixLinearDef_666 _ X ω ∨ E₂ ω ≠ matrixLinearDef_666 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, ConvexMeasureNs1482 s E (fun ω => X ω + Q * Y ω) →
        dist (absDef_484 (fun ω => X ω + Q * Y ω) (x (mvpolyPolyDef_42 E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ 8 * ackermannBound s := by
  obtain ⟨p₄, h4⟩ := h.tendstoCardNcardDef 3; obtain ⟨p₅, h5⟩ := h.tendstoCardNcardDef 4
  have matrix_eq_zero_lem_168 := h.convex_measure_le_lem_854; have hl := h.log_card_zmod_le_lem_14
  have IsCoreArithmeticEqPred1338 : IsConvexMeasureEqPred184 (matrixLinearDef_666 (p ^ n) fun ω => X ω + Q * Y ω) fun ω => X ω + Q * Y ω := by tac_step_22
  obtain ⟨L, h_step_hyp_62058, h_step_hyp_34588, contDef_4⟩ := convex_measure_ne_lem_66 hi.symm IsCoreArithmeticEqPred1338 h_step_hyp_59308
  obtain ⟨h_step_hyp_59038, h_step_hyp_4482⟩ := convex_measure_eq_lem_2688 h_step_hyp_62058 (h_step_hyp_34588.mono (convex_measure_eq_lem_7102 _ _) (core_arithmetic_eq_lem_17244 _))
    (f := fun ω => (Q : ZMod (p ^ n)) * E' ω) (by tac_step_22)
  have h_eq_hyp_2998 := contDef_4.trans h_step_hyp_5094
  refine ⟨fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω, E', matrix_linear_prop_of_lin_indep_zmod_lem_2 h_step_hyp_59038 h_step_hyp_9118 h_step_hyp_4482,
    (convex_measure_le_lem_1206 h_eq_hyp_2998 h_step_hyp_42814 fun ω e₁ e₂ => ?_).trans (by linarith), fun E hE => ?_⟩
  · simp only [matrixLinearDef_666, not_or, not_not, ne_eq] at e₁ e₂ ⊢
    refine ⟨?_, e₂⟩; rw [e₁, e₂]; push_cast; ring
  have h_step_hyp_49490 : mvpolyPolyDef_42 (fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω) E' Q = L :=
    funext fun ω => by simp only [mvpolyPolyDef_42]; ring
  rw [h_step_hyp_49490, convex_measure_eq_lem_5090, convex_measure_eq_lem_982 h_step_hyp_34588.symm (inj_eq_lem_156 L _) (hx'.coreArithmeticDef_824 E' h_step_hyp_9118) (hx'.eqv.polynomial_rings_exists_lem h_step_hyp_9118)
    ((hx.eqv.polynomial_rings_exists_lem h_step_hyp_62058).mono (convex_measure_eq_lem_7102 L _))]
  have d₁ := convex_measure_le_lem_4018 matrix_eq_zero_lem_168 hl hx.eqv (convex_measure_eq_lem_6786 le) h_step_hyp_62058 hi.2.1 IsCoreArithmeticEqPred1338 h_eq_hyp_2998 (by linarith)
  have d₂ := sum_ne_zero_of_abs_lem matrix_eq_zero_lem_168 hl hx.eqv (convex_measure_eq_lem_6786 le) h_step_hyp_62058 hE.1 ((convex_measure_le_lem_1206 h_eq_hyp_2998 hE.2
    fun ω e e' => fun ne => ne ((not_not.1 e).trans (not_not.1 e').symm)).trans (by linarith))
  rw [dist_comm] at d₁; simp only [NNReal.coe_one] at d₁ d₂
  linarith [dist_triangle (absDef_484 (fun ω => X ω + Q * Y ω) (x L)) (x L) (x E)]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506
