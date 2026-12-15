module

public import Proofs.ConvexMeasure.ConvexMeasureNs506CombinatoricsGraphNs

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506
open CoreArithmeticNs3666

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : CombinatoricsGraphNs s n C₀ p)

omit [NeZero p] in
theorem convex_measure_prop_lem_846 {Γ Δ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] {y : (towerBound → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0)
    {E L : towerBound → Γ} {Q : towerBound → Δ} (hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E Q)) (hL : MatrixLinearNs1134 L) (hi : Indep (mvpoly_poly_eq_lem_28 E Q) L) :
    absDef_484 L (y (fun ω => E ω - L ω) ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 E Q)) = exp_le_of_measurable_lem W l y L := by
  obtain ⟨submoduleDef_44, artinGaloisDef_656, h_step_hyp_7260⟩ := convex_measure_iff_lem_102.1 hu
  have mvpolyPolyLogDef_4 : Indep Q (mvpoly_poly_eq_lem_28 E L) := (convex_measure_prop_lem_478 hi.symm h_step_hyp_7260).mono (core_arithmetic_eq_lem_17244 _) (by tac_step_22)
  obtain ⟨uD, tensorLiouvilleDef_188⟩ := convex_measure_eq_lem_2688 submoduleDef_44 (convex_measure_eq_lem_6492 hi (convex_measure_eq_lem_7102 _ _)) (core_arithmetic_eq_lem_17244 L)
  have polynomial_rings_eq_lem_7266 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E L) (y fun ω => E ω - L ω) := (hy.polynomial_rings_exists_lem uD).mono (by tac_step_22)
  have artinGaloisDef_1418 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E L) (l • IsMvpolyPolyIdealEqZeroPred12 W E) := convex_measure_prop_lem_1136 convex_measure_eq_zero_lem_496 submoduleDef_44 (convex_measure_eq_lem_7102 _ _) l
  have h_eq_hyp_8096 := (convex_measure_eq_lem_3042 (W := W) artinGaloisDef_656.1).smul l
  have mvpolyPolyProdDef_12 : ConvexMeasureConeNs2 Q (l • IsMvpolyPolyIdealEqZeroPred12 W Q) := convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 artinGaloisDef_656.1) l
  rw [(convex_measure_eq_zero_lem_1022 h_step_hyp_7260).1, convex_measure_eq_lem_5054, convex_measure_eq_lem_5090 (l • IsMvpolyPolyIdealEqZeroPred12 W E), ← convex_measure_eq_lem_6716 mvpolyPolyLogDef_4 h_eq_hyp_8096 mvpolyPolyProdDef_12 polynomial_rings_eq_lem_7266 artinGaloisDef_1418,
    convex_measure_eq_lem_982 mvpolyPolyLogDef_4 (inj_eq_lem_156 _ _) h_eq_hyp_8096 mvpolyPolyProdDef_12 (convex_measure_eq_lem_178 polynomial_rings_eq_lem_7266 artinGaloisDef_1418), convex_measure_eq_lem_2370 hy l (matrix_linear_prop_of_lin_indep_zmod_lem_2 hL uD tensorLiouvilleDef_188.symm)]
  simp

include h
omit [NeZero p] [W.IsDense] in
theorem convex_measure_le_of_log_zmod_lem_8 {q m : ℕ} [NeZero q] [NeZero m] (hq : Real.log q ≤ s.J) {X : towerBound → ZMod q} {E : towerBound → ZMod m}
    {Q : towerBound → Fin (q / m)} (hX : Loc X) (hu : Loc (mvpoly_poly_eq_lem_28 E Q))
    (hpr : card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 X ω ≠ core_arithmetic_iff_lem_206 E ω + m * (Q ω : ℕ)) ≤ s.J⁻¹ ^ 3) :
    dist (IsMvpolyPolyIdealEqZeroPred12 W X) (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 E Q)) ≤ 2 * ackermannBound s := by
  have back : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 E Q) fun ω => core_arithmetic_iff_lem_206 E ω + m * (Q ω : ℕ) := fun ω ω' e => by
    have coreArithmeticDef_222 : E ω = E ω' := by simpa [zmod_le_lem_2] using congrArg (Int.cast : ℤ → ZMod m) e
    have m0 : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
    simp only [core_arithmetic_iff_lem_206, coreArithmeticDef_222, add_right_inj, mul_eq_mul_left_iff, m0, or_false, Nat.cast_inj] at e
    exact Prod.ext coreArithmeticDef_222 (Fin.ext e)
  have polynomial_rings_le_lem_1864 : IsConvexMeasureEqPred184 (fun ω => core_arithmetic_iff_lem_206 E ω + m * (Q ω : ℕ)) (mvpoly_poly_eq_lem_28 E Q) := by tac_step_22
  have card : ∀ {Γ : Type} [Fintype Γ] (Z : towerBound → Γ) (f : Γ → ℤ), (Set.range (f ∘ Z)).ncard ≤ Fintype.card Γ :=
    fun Z f => by
      rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ, Set.range_comp]
      exact (Set.ncard_image_le (Set.toFinite _)).trans (Set.ncard_le_ncard (Set.subset_univ _))
  rw [convex_measure_eq_lem_5488 (zmod_eq_lem_1072 X) (by tac_step_22 : IsConvexMeasureEqPred184 (core_arithmetic_iff_lem_206 X) X), convex_measure_eq_lem_5488 back polynomial_rings_le_lem_1864]
  refine convex_measure_le_of_log_ncard_lem h.convex_measure_le_lem_854 (hX.convex_measure_eq_lem_7476 (by tac_step_22)) (hu.convex_measure_eq_lem_7476 polynomial_rings_le_lem_1864) (N := q) ?_ ?_ hq hpr
  · exact (card X fun x => x.val).trans_eq (ZMod.card q)
  · refine (card (mvpoly_poly_eq_lem_28 E Q) fun a => a.1.val + m * (a.2 : ℕ)).trans ?_
    simpa using Nat.mul_div_le q m

theorem zmod_exists_lem_60 {T : TowerConstants W n s.lam s.IsConvexMeasureLePred} {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q] (hq : Real.log q ≤ s.J)
    (h_eq_hyp_1520 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hle : p ^ n ≤ q) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) (h_le_hyp_10960 : ρ ≤ s.lam)
    {X' : towerBound → ZMod q} {V : towerBound → ℤ} (hX : MatrixLinearNs1134 X') (hi : Indep X' V) {m : ℝ} (hm : ∀ ω, |(V ω : ℝ)| ≤ m)
    (matrix_linear_iff_lem_194 : m / q ≤ s.J⁻¹ ^ 5) {X₀ L₀ : towerBound → ZMod (p ^ n)} (h_step_hyp_52420 : MatrixLinearNs1134 X₀)
    (h_step_hyp_90 : card_abs_prod_le_lem (fun ω => X₀ ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 X') ω) ≤ 2 * s.J⁻¹ ^ 5) (h_step_hyp_59308 : MatrixLinearNs1134 L₀)
    (h_step_hyp_5094 : card_abs_prod_le_lem (fun ω => L₀ ω ≠ matrixLinearDef_666 _ V ω) ≤ 2 * s.J⁻¹ ^ 5) : ∃ E₀, ConvexMeasureNs1482 s E₀ (core_arithmetic_iff_lem_206 X') ∧ ∀ E, ConvexMeasureNs1482 s E V →
      dist (absDef_484 V (ρ • T.q j E₀ ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_12 X' V))) (s.idealNormIdealDiscrDef_2 • T.G (j + 1) E) ≤ √(s.lam ^ 2 / ρ) + 3 := by
  obtain ⟨witt_subspace_le_lem_560, witt_subspace_eq_lem_3180⟩ := h.tendstoCardNcardDef 4
  obtain ⟨h_step_hyp_8314, witt_subspace_eq_lem_2272⟩ := h.tendstoCardNcardDef 3
  obtain ⟨L, h_step_hyp_62058, iL, idealDef_218⟩ := convex_measure_ne_lem_66 (V := matrixLinearDef_666 (p ^ n) V) hi.symm (by tac_step_22) h_step_hyp_59308
  obtain ⟨E₀, h_step_hyp_30172, h_step_hyp_56468, h_step_hyp_17668⟩ := convex_measure_ne_lem_66 (V := matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 X')) iL.symm (by tac_step_22) h_step_hyp_52420
  replace idealDef_218 := idealDef_218.trans h_step_hyp_5094
  replace h_step_hyp_17668 := h_step_hyp_17668.trans h_step_hyp_90
  refine ⟨E₀, ⟨h_step_hyp_30172, h_step_hyp_17668.trans (by linarith)⟩, fun E hE => ?_⟩
  obtain ⟨h_eq_hyp_4052, IsPolynomialRingsLtPred158⟩ := convex_measure_prop_of_zmod_lem_138 hX iL.symm (inj_eq_lem_156 _ _)
  obtain ⟨E'', Q, h_step_hyp_50036, h_step_hyp_7260, split⟩ := supp_abs_exists_lem hle h_eq_hyp_4052 IsPolynomialRingsLtPred158
  replace split := split.trans (by exact_mod_cast h_eq_hyp_1520)
  have wrap := (convex_measure_ne_lem_50 hX hi hm).trans matrix_linear_iff_lem_194
  have h_eq_hyp_5446 := (convex_measure_iff_lem_102.1 h_step_hyp_50036).1
  have uD := (convex_measure_eq_lem_2688 h_eq_hyp_5446 (h_step_hyp_7260.mono (convex_measure_eq_lem_7102 _ _) (convex_measure_eq_lem_7102 _ _)) (core_arithmetic_eq_lem_17244 L)).1
  have polynomialRingsDef_480 : card_abs_prod_le_lem (fun ω => E₀ ω ≠ E'' ω - L ω) ≤ s.J⁻¹ ^ 3 := by
    refine (convex_measure_le_lem_1206 (convex_measure_ne_lem_36 h_step_hyp_17668 idealDef_218) (convex_measure_ne_lem_36 split wrap) fun ω h₁ h₂ => not_not.2 ?_).trans (by linarith)
    simp only [not_or, not_not, matrixLinearDef_666] at h₁ h₂
    have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) (h₂.1.symm.trans h₂.2)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero, zmod_le_lem_2] at this
    rw [h₁.1, h₁.2, this, add_sub_cancel_right]
  have convex_measure_eq_lem_1910 := T.prop_fld_360 j hj
  have dq := sum_ne_zero_of_abs_lem h.convex_measure_le_lem_854 h.log_card_zmod_le_lem_14 convex_measure_eq_lem_1910.eqv (val_iff_lem.1 (T.core_arithmetic_eq_lem_5852 j hj)) h_step_hyp_30172 uD polynomialRingsDef_480
  have polynomial_rings_eq_lem_3844 := convex_measure_le_of_log_zmod_lem_8 (W := W) h hq h_eq_hyp_4052.1 h_step_hyp_50036.1 (split.trans (by linarith))
  have derivSumDef_2 := sum_ne_zero_of_abs_lem h.convex_measure_le_lem_854 h.log_card_zmod_le_lem_14 (T.convex_measure_le_lem_3974 (j + 1) hj).eqv (convex_measure_eq_lem_6786 (T.convex_measure_prop_lem_922 (j + 1) hj)) h_step_hyp_62058 hE.1
    ((convex_measure_le_lem_1206 idealDef_218 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  set u := ρ • T.q j E₀ ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_12 X' V) with hu
  set u' := ρ • T.q j (fun ω => E'' ω - L ω) ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 E'' Q) with hu'
  have e₁ : absDef_484 (mvpoly_poly_eq_lem_28 L V) u = absDef_484 V u := convex_measure_eq_lem_1676 h_step_hyp_56468 (inj_eq_lem_156 _ _)
    (convex_measure_eq_lem_178 (convex_measure_prop_lem_1136 convex_measure_eq_lem_1910.eqv h_step_hyp_30172 (by tac_step_22) ρ) (convex_measure_prop_lem_1136 convex_measure_eq_zero_lem_496 h_eq_hyp_4052 (by tac_step_22) _))
  have e₂ : absDef_484 (mvpoly_poly_eq_lem_28 L V) u' = absDef_484 L u' := convex_measure_eq_lem_1676 h_step_hyp_7260 (convex_measure_eq_lem_7102 _ _)
    (convex_measure_eq_lem_178 (convex_measure_prop_lem_1136 convex_measure_eq_lem_1910.eqv uD (by tac_step_22) ρ) (convex_measure_prop_lem_1136 convex_measure_eq_zero_lem_496 h_step_hyp_50036 (convex_measure_eq_lem_7102 _ _) _))
  have e₃ : absDef_484 L u' = exp_le_of_measurable_lem W s.idealNormIdealDiscrDef_2 (fun E' => ρ • T.q j E') L :=
    convex_measure_prop_lem_846 (convex_measure_eq_lem_2526 convex_measure_eq_lem_1910.eqv ρ) s.idealNormIdealDiscrDef_2 h_step_hyp_50036 h_step_hyp_62058 (convex_measure_eq_lem_5114 h_step_hyp_7260 (convex_measure_eq_lem_7102 _ _))
  have IsComplexAnalyticMemPred12 := Real.le_sqrt_of_sq_le (T.prop_fld_464 j hj ρ hρ L h_step_hyp_62058).2
  have h_le_hyp_8038 : dist u u' ≤ 2 := by
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, CoreArithmeticNs3666.convex_measure_eq_zero_lem, h.convex_measure_le_lem_82]
    have h₁ : (ρ : ℝ) * dist (T.q j E₀) (T.q j fun ω => E'' ω - L ω) ≤ s.lam * (4 * (2 * s.lam) * ackermannBound s) := by
      refine mul_le_mul h_le_hyp_10960 (dq.trans ?_) dist_nonneg h.tendsto_eventually_lem_46.le
      have := h.convex_measure_le_lem_3926.2
      have := sqrt_le_lem_72 s
      rw [mul_zero, zero_add]
      gcongr
    have h₂ := mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_3844 h.tendsto_eventually_lem_46.le
    nlinarith [h.artin_galois_le_lem_42, h.convex_measure_le_lem_1106 (ϱ := s.lam) (by linarith [h.tendsto_eventually_lem_46]), sqrt_le_lem_72 s, h.tendsto_eventually_lem_46]
  have h_step_hyp_224 : dist (s.idealNormIdealDiscrDef_2 • T.G (j + 1) L) (s.idealNormIdealDiscrDef_2 • T.G (j + 1) E) ≤ 1 := by
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, h.convex_measure_le_lem_82]
    refine (mul_le_mul_of_nonneg_left derivSumDef_2 h.tendsto_eventually_lem_46.le).trans ?_
    simpa [mul_left_comm, mul_assoc] using h.convex_measure_le_lem_1106 (ϱ := s.lam) (by linarith [h.tendsto_eventually_lem_46])
  have IsSumZmodLePred8 := (convex_measure_le_lem_992 (mvpoly_poly_eq_lem_28 L V) u u').trans h_le_hyp_8038
  rw [e₁, e₂, e₃] at IsSumZmodLePred8
  linarith [dist_triangle4 (absDef_484 V u) (exp_le_of_measurable_lem W s.idealNormIdealDiscrDef_2 (fun E' => ρ • T.q j E') L) (s.idealNormIdealDiscrDef_2 • T.G (j + 1) L)
    (s.idealNormIdealDiscrDef_2 • T.G (j + 1) E), show dist (exp_le_of_measurable_lem W s.idealNormIdealDiscrDef_2 (fun E' => ρ • T.q j E') L) (s.idealNormIdealDiscrDef_2 • T.G (j + 1) L) ≤ _ from IsComplexAnalyticMemPred12]

theorem matrixDef_316 {x x' : (towerBound → ZMod (p ^ n)) → W.M.F} {X Y : towerBound → ℤ} {Q : ℤ} {E' L₀ : towerBound → ZMod (p ^ n)} (hx : ConvexMeasureStruct116 x)
    (hx' : ConvexMeasureStruct116 x') (le : Le x (IsMvpolyPolyIdealEqZeroPred12 W)) (h_step_hyp_59308 : MatrixLinearNs1134 L₀)
    (h_step_hyp_5094 : card_abs_prod_le_lem (fun ω => L₀ ω ≠ matrixLinearDef_666 _ (fun ω => X ω + Q * Y ω) ω) ≤ 2 * s.J⁻¹ ^ 5) (h_step_hyp_9118 : MatrixLinearNs1134 E')
    (hi : Indep E' fun ω => X ω + Q * Y ω) (h_step_hyp_42814 : card_abs_prod_le_lem (fun ω => E' ω ≠ matrixLinearDef_666 _ Y ω) ≤ s.J⁻¹ ^ 5) :
    ∃ E₁ E₂, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) ∧ card_abs_prod_le_lem (fun ω => E₁ ω ≠ matrixLinearDef_666 _ X ω ∨ E₂ ω ≠ matrixLinearDef_666 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, ConvexMeasureNs1482 s E (fun ω => X ω + Q * Y ω) →
        dist (absDef_484 (fun ω => X ω + Q * Y ω) (x (mvpolyPolyDef_42 E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ 8 * ackermannBound s := by
  obtain ⟨witt_subspace_le_lem_560, witt_subspace_eq_lem_3180⟩ := h.tendstoCardNcardDef 4
  obtain ⟨h_step_hyp_8314, witt_subspace_eq_lem_2272⟩ := h.tendstoCardNcardDef 3
  set V := fun ω => X ω + Q * Y ω with hV
  have polynomial_rings_eq_lem_1896 : IsConvexMeasureEqPred184 (matrixLinearDef_666 (p ^ n) V) V := fun ω ω' e => congrArg Int.cast e
  obtain ⟨L, h_step_hyp_62058, iL, idealDef_218⟩ := convex_measure_ne_lem_66 hi.symm polynomial_rings_eq_lem_1896 h_step_hyp_59308
  replace idealDef_218 := idealDef_218.trans h_step_hyp_5094
  obtain ⟨u₁, i₁⟩ := convex_measure_eq_lem_2688 (f := fun ω => (Q : ZMod (p ^ n)) * E' ω) h_step_hyp_62058 (convex_measure_eq_lem_6492 iL (convex_measure_eq_lem_7102 _ _))
    (by tac_step_22)
  refine ⟨_, E', matrix_linear_prop_of_lin_indep_zmod_lem_2 u₁ h_step_hyp_9118 i₁, ?_, fun E hE => ?_⟩
  · refine (convex_measure_le_lem_1206 idealDef_218 h_step_hyp_42814 fun ω h₁ h₂ => ?_).trans (by linarith)
    simp only [not_or, not_not, matrixLinearDef_666, hV] at h₁ h₂ ⊢
    simp [h₁, h₂]
  rw [show mvpolyPolyDef_42 (fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω) E' Q = L from funext fun ω => by simp [mvpolyPolyDef_42], convex_measure_eq_lem_5090,
    convex_measure_eq_lem_982 iL.symm (inj_eq_lem_156 _ _) (hx'.coreArithmeticDef_824 _ h_step_hyp_9118) (hx'.eqv.polynomial_rings_exists_lem h_step_hyp_9118) ((hx.eqv.polynomial_rings_exists_lem h_step_hyp_62058).mono (convex_measure_eq_lem_7102 _ _))]
  have d₁ := convex_measure_le_lem_4018 h.convex_measure_le_lem_854 h.log_card_zmod_le_lem_14 hx.eqv (convex_measure_eq_lem_6786 le) h_step_hyp_62058 hi.2.1 polynomial_rings_eq_lem_1896 idealDef_218 (by linarith)
  have d₂ := sum_ne_zero_of_abs_lem h.convex_measure_le_lem_854 h.log_card_zmod_le_lem_14 hx.eqv (convex_measure_eq_lem_6786 le) h_step_hyp_62058 hE.1
    ((convex_measure_le_lem_1206 idealDef_218 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  simp only [NNReal.coe_one] at d₁ d₂
  linarith [dist_triangle_left (absDef_484 V (x L)) (x E) (x L)]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506
