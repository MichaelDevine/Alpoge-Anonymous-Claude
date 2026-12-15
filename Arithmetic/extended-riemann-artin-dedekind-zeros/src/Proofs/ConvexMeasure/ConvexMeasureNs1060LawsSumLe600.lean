module
public import Proofs.ConvexMeasure.ConvexMeasureNs1060CoreArithmeticNs230
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasure1572
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart17
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
public import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1060

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34 ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1312

section Laws

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem sum_le_lem_600 {κ : Type} [Fintype κ] {Γ : κ → Type} {h_eq_hyp_9606 : ∀ k, towerBound → Γ k} (hX : CombinatoricsGraphNs454 h_eq_hyp_9606)
    {x x' : κ → w.A.M.F} (hx : ∀ k, ConvexMeasureConeNs2 (h_eq_hyp_9606 k) (x k) ∧ (x k).integrable_integral_eq_of_tendsto_lem = 0)
    (hx' : ∀ k, ConvexMeasureConeNs2 (h_eq_hyp_9606 k) (x' k) ∧ (x' k).integrable_integral_eq_of_tendsto_lem = 0) :
    dist (core_arithmetic_prop_lem_1546 Finset.univ x) (core_arithmetic_prop_lem_1546 Finset.univ x') ≤ ∑ k, dist (x k) (x' k) := by
  obtain ⟨-, hd, -, -⟩ := sum_eq_lem_2354 (W := w.A.toConvexMeasureNs210) (Z' := fun _ : towerBound => ()) hX
    (ConvexMeasureNs72.convex_measure_eq_lem_6748 (Loc.coreArithmeticDef_34 hX.1)) (fun k => core_arithmetic_mem_lem_642 w.A (h_eq_hyp_9606 k))
    (fun k y hy => ⟨convex_measure_eq_lem_3976 hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (Chain2.zmod_eventually_lem_12 (X := w.A.M.F) _)
    (Chain2.zmod_eventually_lem_12 (X := w.A.M.F) _)
  have h2 : dist (core_arithmetic_prop_lem_1546 Finset.univ x) (core_arithmetic_prop_lem_1546 Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 := by
    simpa using hd
  have hS : 0 ≤ ∑ k, dist (x k) (x' k) := Finset.sum_nonneg fun k _ => dist_nonneg
  have hsq : ∑ k, dist (x k) (x' k) ^ 2 ≤ (∑ k, dist (x k) (x' k)) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j => dist (x j) (x' j)) (fun j _ => dist_nonneg) (Finset.mem_univ k))
      dist_nonneg
  have h0 := dist_nonneg (x := core_arithmetic_prop_lem_1546 Finset.univ x) (y := core_arithmetic_prop_lem_1546 Finset.univ x')
  nlinarith [sq_nonneg (dist (core_arithmetic_prop_lem_1546 Finset.univ x) (core_arithmetic_prop_lem_1546 Finset.univ x') - ∑ k, dist (x k) (x' k))]

variable {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ]
  [DecidableEq (Pl ⊕ h_step_hyp_49496)] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)]

theorem sum_eq_lem_100 (B' : towerBound → Box Q) (Z : towerBound → Box N) (h_step_hyp_11636 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z)) (d : Pl ⊕ h_step_hyp_49496 → w.A.M.F)
    (hd : ∀ x, ConvexMeasureConeNs2 (fun o => split e Q (IsZmodZmodEqPred20 (B' o) (Z o)) x) (d x) ∧ (d x).integrable_integral_eq_of_tendsto_lem = 0) :
    tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ d) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') =
      ∑ x, tensorLiouvilleDef_126 (d x) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => split e Q (B' o) x) := by
  set MatrixLinearNs2518 : ∀ x : Pl ⊕ h_step_hyp_49496, towerBound → CoreArithmeticNs230 e Q x × CoreArithmeticNs230 e N x :=
    fun x o => (split e Q (B' o) x, split e N (Z o) x) with h_step_hyp_8462
  have hΦ : Function.Bijective fun V : Box Q × Box N =>
      (Equiv.arrowProdEquivProdArrow _ _ _).symm (Prod.map (split e Q) (split e N) V) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm.bijective.comp ((bij_eq_lem_4 e Q).prodMap (bij_eq_lem_4 e N))
  have h_le_hyp_8298 : MatrixLinearNs1134 fun o x => MatrixLinearNs2518 x o :=
    PolynomialRingsNs52.convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 (Equiv.ofBijective _ hΦ)) _ h_step_hyp_11636
  obtain ⟨-, h_step_hyp_44304⟩ := convex_measure_iff_lem_316.mp h_le_hyp_8298
  obtain ⟨h_step_hyp_13554, -, -⟩ := convex_measure_iff_lem_102.mp h_step_hyp_11636
  have hsB : MatrixLinearNs1134 fun o => split e Q (B' o) := convex_measure_eq_lem_2132 e Q h_step_hyp_13554
  obtain ⟨h_step_hyp_28902, h_step_hyp_16004⟩ := convex_measure_iff_lem_316 (E := fun x o => split e Q (B' o) x) |>.mp hsB
  have h_step_hyp_42340 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B' = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => split e Q (B' o)) := by
    have h_eq_hyp_9734 : IsConvexMeasureEqPred184 (fun o => split e Q (B' o)) B' := fun ω ω' h => by simp only [h]
    have h := convex_measure_eq_lem_5416 (W := w.A.toConvexMeasureNs210) h_step_hyp_13554.1 h_eq_hyp_9734
    rw [MatrixLinearNs1134.H h_step_hyp_13554, MatrixLinearNs1134.H hsB, Fintype.card_of_bijective (bij_eq_lem_4 e Q), sub_self] at h
    exact dist_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h)
  have h_step_hyp_46984 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => split e Q (B' o)) =
      core_arithmetic_prop_lem_1546 Finset.univ fun x => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => split e Q (B' o) x :=
    (AnalyticZeroFree.artin_galois_eq_lem_10080 w.A h_step_hyp_16004 (fun x => (h_step_hyp_28902 x).1)).symm
  rw [h_step_hyp_42340, h_step_hyp_46984]
  apply ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1524.sum_eq_lem_1202 h_step_hyp_44304
  · intro x
    refine ⟨ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1524.convex_measure_prop_lem_1572 ?_ (hd x).1, (hd x).2⟩
    intro ω ω' h
    simp only [h_step_hyp_8462, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    cases x with
    | inl π =>
      simp only [split] at h1 h2 ⊢
      funext i
      have a := congrFun h1 i
      have b := congrFun h2 i
      simp only [IsZmodZmodEqPred20]
      rw [a, b]
    | inr i =>
      simp only [split] at h1 h2 ⊢
      simp only [IsZmodZmodEqPred20]
      rw [h1, h2]
  · intro x
    refine ⟨ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1524.convex_measure_prop_lem_1572 ?_ (convex_measure_eq_lem_6708 (h_step_hyp_28902 x).1), PolynomialRingsNs52.convex_measure_eq_zero_lem_636 _ (h_step_hyp_28902 x).1⟩
    intro ω ω' h
    exact congrArg Prod.fst h

theorem log_sum_eq_lem_14 (B : towerBound → Box Q) (hB : MatrixLinearNs1134 B) :
    norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) = √(∑ α, Real.log (Q α)) := by
  have h1 := convex_measure_eq_lem_5852 (W := w.A.toConvexMeasureNs210) hB.1
  rw [MatrixLinearNs1134.H hB, Fintype.card_pi] at h1
  simp only [ZMod.card] at h1
  rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α))] at h1
  rw [← h1, Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]

end Laws

section CoreArithmeticNs2644

theorem convex_measure_le_lem_694 {T G t : ℝ} {R n : ℕ} (hT : 100 ≤ T) (h_step_hyp_47444 : T ≤ G) (ht : 1 ≤ t) (hn : 1 ≤ n)
    (h_le_hyp_8126 : (n : ℝ) ≤ T) (hR : t * G ^ 5 + 2 ≤ R) : 2 * (t * G + 2) ≤ ((R / n : ℕ) : ℝ) := by
  have core_arithmetic_le_lem_1142 : 0 < n := hn
  have hlt : R < R / n * n + n := Nat.lt_div_mul_add core_arithmetic_le_lem_1142
  have h_lt_hyp_646 : (R : ℝ) < ((R / n : ℕ) : ℝ) * n + n := by exact_mod_cast hlt
  have hG : 100 ≤ G := le_trans hT h_step_hyp_47444
  have h_ne_zero_hyp_784 : (n : ℝ) ≤ G := le_trans h_le_hyp_8126 h_step_hyp_47444
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h_ne_zero_hyp_1506 : 0 ≤ G := by linarith
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by linarith
  have val_fld_4718 : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_le_hyp_1966 : 100 * G ≤ G ^ 2 := by nlinarith
  have key : (n : ℝ) * (2 * (t * G + 2) + 1) ≤ R := by
    have h1 : (n : ℝ) * (2 * (t * G + 2) + 1) ≤ G * (2 * (t * G + 2) + 1) :=
      mul_le_mul_of_nonneg_right h_ne_zero_hyp_784 (by positivity)
    have h2 : G * (2 * (t * G + 2) + 1) ≤ t * G ^ 5 := by
      have h3 : G * (2 * (t * G + 2) + 1) = 2 * t * G ^ 2 + 5 * G := by ring
      rw [h3]
      have h4 : 5 * G ≤ 5 * t * G := by nlinarith
      have h5 : t * G ^ 2 * 7 ≤ t * G ^ 5 := by
        have : 7 * G ^ 2 ≤ G ^ 5 := by
          have core_arithmetic_eq_lem_23628 : G ^ 5 = G ^ 2 * G ^ 3 := by ring
          have h7 : 7 ≤ G ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hG 3]
          rw [core_arithmetic_eq_lem_23628]; nlinarith [sq_nonneg G]
        nlinarith
      have h_dvd_hyp_98 : 5 * t * G ≤ 5 * t * G ^ 2 := by
        have : G ≤ G ^ 2 := by nlinarith
        nlinarith
      nlinarith
    linarith
  by_contra h_step_hyp_27318
  have hcon := not_le.mp h_step_hyp_27318
  have : (R : ℝ) < (2 * (t * G + 2) + 1) * n := by nlinarith
  nlinarith

theorem core_arithmetic_le_lem_4212 {T t o h_step_hyp_52440 : ℝ} {p i M c c₁ : ℕ} (hT : 100 ≤ T) (ht : 1 ≤ t) (ho : 0 ≤ o)
    (h_le_hyp_14604 : o ≤ 2 * (T ^ c)⁻¹) (hc : c₁ + 10 ≤ c) (hM : M = 2 * p + i) (h_step_hyp_29554 : (M : ℝ) ≤ T ^ ((1 : ℝ) / 100))
    (h_ne_zero_hyp_980 : 0 ≤ h_step_hyp_52440) (h_step_hyp_40362 : h_step_hyp_52440 ^ 2 ≤ M * T) :
    i * (T ^ (c₁ + 2))⁻¹ + h_step_hyp_52440 * ((2 * o + 22 / t) * (p + i) + (p * (4 * o + 4 / t) + i * (2 * o + 22 / t))) ≤
      (T ^ c₁)⁻¹ + 60 * M * h_step_hyp_52440 / t := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have val_fld_2864 : 0 < T := by linarith
  have matrix_linear_exists_lem_1318 : 0 < t := by linarith
  have h_le_hyp_14174 : (M : ℝ) ≤ T := by
    have h := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (show (1 : ℝ) / 100 ≤ 1 by norm_num)
    rw [Real.rpow_one] at h
    linarith
  have h_not_hyp_164 : (p : ℝ) ≤ M := by rw [hM]; push_cast; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i), (Nat.cast_nonneg p : (0:ℝ) ≤ p)]
  have h_le_hyp_13044 : (i : ℝ) ≤ M := by rw [hM]; push_cast; linarith [(Nat.cast_nonneg p : (0:ℝ) ≤ p)]
  have h_step_hyp_49394 : (M : ℝ) = 2 * p + i := by rw [hM]; push_cast; ring
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have matrix_linear_eq_zero_lem_1390 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have prop_fld_1538 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have h_le_hyp_6684 : h_step_hyp_52440 ≤ T := by
    have h1 : h_step_hyp_52440 ^ 2 ≤ T ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ h_ne_zero_hyp_980 val_fld_2864.le (by norm_num)).mp h1
  have hsplit : h_step_hyp_52440 * ((2 * o + 22 / t) * (p + i) + (p * (4 * o + 4 / t) + i * (2 * o + 22 / t))) =
      h_step_hyp_52440 * o * (6 * p + 4 * i) + h_step_hyp_52440 / t * (26 * p + 44 * i) := by
    field_simp
    ring
  rw [hsplit]
  have hA : h_step_hyp_52440 / t * (26 * p + 44 * i) ≤ 60 * M * h_step_hyp_52440 / t := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right matrix_linear_exists_lem_1318, h_step_hyp_49394]
    nlinarith
  set u : ℝ := (T ^ c₁)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hpow2 : (T ^ (c₁ + 2))⁻¹ = u / T ^ 2 := by
    rw [hu, pow_add, mul_inv, div_eq_mul_inv]
  have h_mem_hyp_1064 : (T ^ c)⁻¹ ≤ u / T ^ 10 := by
    have h1 : T ^ (c₁ + 10) ≤ T ^ c := pow_le_pow_right₀ val_fld_5822 hc
    have h2 : (T ^ c)⁻¹ ≤ (T ^ (c₁ + 10))⁻¹ := inv_anti₀ (by positivity) h1
    rw [pow_add, mul_inv] at h2
    rw [hu, div_eq_mul_inv]
    exact h2
  have hB : (i : ℝ) * (T ^ (c₁ + 2))⁻¹ ≤ u / 100 := by
    rw [hpow2]
    have h1 : (i : ℝ) * (u / T ^ 2) ≤ T * (u / T ^ 2) := mul_le_mul_of_nonneg_right (le_trans h_le_hyp_13044 h_le_hyp_14174) (by positivity)
    have h2 : T * (u / T ^ 2) = u / T := by field_simp
    have h3 : u / T ≤ u / 100 := div_le_div_of_nonneg_left hu0.le (by norm_num) hT
    linarith
  have hC : h_step_hyp_52440 * o * (6 * p + 4 * i) ≤ u / 100 := by
    have core_arithmetic_eq_lem_23628 : 6 * (p : ℝ) + 4 * i ≤ 4 * M := by rw [h_step_hyp_49394]; linarith
    have h1 : h_step_hyp_52440 * o * (6 * p + 4 * i) ≤ T * (2 * (u / T ^ 10)) * (4 * T) := by
      have h_step_hyp_43854 : o ≤ 2 * (u / T ^ 10) := le_trans h_le_hyp_14604 (by linarith)
      have hpos : 0 ≤ 6 * (p : ℝ) + 4 * i := by positivity
      calc h_step_hyp_52440 * o * (6 * p + 4 * i) ≤ T * (2 * (u / T ^ 10)) * (6 * p + 4 * i) := by
            apply mul_le_mul_of_nonneg_right _ hpos
            exact mul_le_mul h_le_hyp_6684 h_step_hyp_43854 ho val_fld_2864.le
        _ ≤ T * (2 * (u / T ^ 10)) * (4 * T) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
    have h2 : T * (2 * (u / T ^ 10)) * (4 * T) = 8 * u / T ^ 8 := by field_simp; ring
    have h3 : 8 * u / T ^ 8 ≤ u / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h4 : (100 : ℝ) ^ 8 ≤ T ^ 8 := pow_le_pow_left₀ (by norm_num) hT 8
      nlinarith
    linarith
  linarith

end CoreArithmeticNs2644

end ArtinDedekindLSeries.ConvexMeasureNs1060
