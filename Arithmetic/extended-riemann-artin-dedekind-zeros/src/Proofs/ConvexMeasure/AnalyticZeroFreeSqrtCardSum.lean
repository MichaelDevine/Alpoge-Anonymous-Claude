module
public import Proofs.ConvexMeasure.AnalyticZeroFreeLogExistsPred56
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureExistsPart2
public import Proofs.CoreArithmetic.AnalyticZeroFreeSqrtLe106
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmetic3142
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart22
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart15
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart26

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 AnalyticZeroFree.Cone AnalyticZeroFree.ConvexMeasureNs2138 AnalyticZeroFree.ConvexMeasureNs444

theorem sqrt_card_sum_le_lem_10 {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f i) / Fintype.card ι ≤ Real.sqrt ((∑ i, f i ^ 2) / Fintype.card ι) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h0 : 0 ≤ (∑ i, f i) / Fintype.card ι := div_nonneg (Finset.sum_nonneg fun i _ => hf i) hN.le
  apply Real.le_sqrt_of_sq_le
  have hcs : (∑ i, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, f i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)
    simpa using this
  rw [div_pow, div_le_div_iff₀ (by positivity) hN]
  nlinarith [hcs]


open Classical in
theorem convex_measure_prop_of_prime_zmod_lem_44 (w : CombinatoricsGraphNs232) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {S t e : ℝ} {k Y N' n i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} {h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod ((P : ℕ) ^ n)} {G : Subgroup convexMeasureDef_312} [Fintype G] {ε₁ δ' δ η ζ : ℝ}
    (F : ConvexMeasureNs2056 (w.sys P h7) n h_step_hyp_41600 h_zmod_hyp_8 t ((k : ℝ) * t) e S k i₀ om (coreArithmeticDef_112 Y N') G Y N'
      (CoreArithmeticNs2884.convexMeasureDef_14 Y S) ε₁ δ' δ S η (δ ^ 2 / 4) ζ)
    (hY : 2 ≤ Y) (hN : 2 ≤ N') (h_le_hyp_15170 : CoreArithmeticNs2884.convexMeasureDef_14 Y S ≤ Y) (hk : k ≤ CoreArithmeticNs2884.convexMeasureDef_14 Y S) (ht : 0 < t)
    (hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0)) (hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1) [NeZero (CoreArithmeticNs2884.convexMeasureDef_14 Y S)]
    (h_step_hyp_31808 : Y ≤ (P : ℕ)) (h_step_hyp_49020 : (P : ℕ) ≤ Y + CoreArithmeticNs2884.convexMeasureDef_14 Y S) (h_eq_hyp_4536 : 4 * CoreArithmeticNs2884.convexMeasureDef_14 Y S + k ≤ (P : ℕ))
    (h_sqrt_hyp_54 : Real.sqrt (10 ^ 6 * S ^ 4 * (δ + ζ + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / CoreArithmeticNs2884.convexMeasureDef_14 Y S)) ≤
      S⁻¹ ^ 8 / 2)
    (h_step_hyp_2050 : (k : ℝ) * (k + 1) / CoreArithmeticNs2884.convexMeasureDef_14 Y S * (20 * S ^ 2) ≤ S⁻¹ ^ 8 / 2) (hS : 1 ≤ S) :
    ((Finset.univ.filter fun x : Fin k → (Bool × Fin (CoreArithmeticNs2884.convexMeasureDef_14 Y S)) × G =>
        ¬ (logSqrtDef_14 (G := G) w.A Y N' (CoreArithmeticNs2884.convexMeasureDef_14 Y S) t (1 / 2 + e.toNNReal) hY hN h_le_hyp_15170 hk ht hθ hθ₁ x).CoreArithmeticNs3170 P).card
        : ℝ) / Fintype.card (Fin k → (Bool × Fin (CoreArithmeticNs2884.convexMeasureDef_14 Y S)) × G) ≤ S⁻¹ ^ 8 ∧
    (∑ x : Fin k → (Bool × Fin (CoreArithmeticNs2884.convexMeasureDef_14 Y S)) × G,
        if (logSqrtDef_14 (G := G) w.A Y N' (CoreArithmeticNs2884.convexMeasureDef_14 Y S) t (1 / 2 + e.toNNReal) hY hN h_le_hyp_15170 hk ht hθ hθ₁ x).CoreArithmeticNs3170 P
        then dist ((logSqrtDef_14 (G := G) w.A Y N' (CoreArithmeticNs2884.convexMeasureDef_14 Y S) t (1 / 2 + e.toNNReal) hY hN h_le_hyp_15170 hk ht hθ hθ₁
            x).IsPrimeExistsPred186 P (w.A.res P) (w.ideal_mem_of_mvpoly_poly_lem P n ![om, om] ![h_step_hyp_41600, h_zmod_hyp_8]))
          (w.ideal_mem_of_mvpoly_poly_lem P n ![convexMeasureDef_308 (coreArithmeticDef_1862 t ((k : ℝ) * t)) e om, convexMeasureDef_146 e om] ![h_step_hyp_41600, h_zmod_hyp_8]) else 0) /
      Fintype.card (Fin k → (Bool × Fin (CoreArithmeticNs2884.convexMeasureDef_14 Y S)) × G) ≤ S⁻¹ ^ 8 := by
  set H' := CoreArithmeticNs2884.convexMeasureDef_14 Y S with h_lt_hyp_1960
  set D := logSqrtDef_14 (G := G) w.A Y N' H' t (1 / 2 + e.toNNReal) hY hN h_le_hyp_15170 hk ht hθ hθ₁ with hD
  set IsFinrankExistsPred132 : (Fin k → (Bool × Fin H') × G) → Prop := fun x => IsInjMemPred4 (primeDef_26 (P : ℕ) Y H' G) (IsAbsZmodPrimeExistsPred (P : ℕ) H' k) x
    with h_le_hyp_8456
  have h_step_hyp_35436 : ∀ x, IsFinrankExistsPred132 x → (D x).CoreArithmeticNs3170 P := fun x hx =>
    (matrix_linear_iff_of_prime_lem_2 w.A hY hN h_le_hyp_15170 hk ht hθ hθ₁ h_step_hyp_31808 h_step_hyp_49020 h_eq_hyp_4536 x).2 (by rw [matrix_linear_eq_of_prime_lem_14 hk hx]; exact hx)
  have h_step_hyp_34028 := card_le_of_prime_lem_6 (G := G) h_le_hyp_15170 hk h_step_hyp_31808 h_step_hyp_49020 h_eq_hyp_4536
  have h_le_hyp_12128 : (0 : ℝ) < Fintype.card (Fin k → (Bool × Fin H') × G) := by
    have : Nonempty (Fin k → (Bool × Fin H') × G) := ⟨IsMatrixLinearLePred132 hk⟩
    exact_mod_cast Fintype.card_pos
  have hS2 : (1 : ℝ) ≤ 20 * S ^ 2 := by nlinarith
  have polynomial_rings_eq_lem_1442 : 0 ≤ (k : ℝ) * (k + 1) / H' := by positivity
  have polynomial_rings_eq_lem_774 : (k : ℝ) * (k + 1) / H' ≤ S⁻¹ ^ 8 / 2 := by
    calc (k : ℝ) * (k + 1) / H' ≤ (k : ℝ) * (k + 1) / H' * (20 * S ^ 2) := le_mul_of_one_le_right polynomial_rings_eq_lem_1442 hS2
      _ ≤ S⁻¹ ^ 8 / 2 := h_step_hyp_2050
  have h_mem_hyp_3180 : 0 ≤ S⁻¹ ^ 8 := by positivity
  have h_card_le_hyp_224 : ((Finset.univ.filter fun x => ¬ (D x).CoreArithmeticNs3170 P).card : ℝ) ≤
      (Finset.univ.filter fun x => ¬ IsFinrankExistsPred132 x).card := by
    exact_mod_cast Finset.card_le_card fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact fun h => hx (h_step_hyp_35436 x h)
  refine ⟨?_, ?_⟩
  · calc ((Finset.univ.filter fun x => ¬ (D x).CoreArithmeticNs3170 P).card : ℝ) / Fintype.card (Fin k → (Bool × Fin H') × G)
        ≤ (Finset.univ.filter fun x => ¬ IsFinrankExistsPred132 x).card / Fintype.card (Fin k → (Bool × Fin H') × G) :=
          div_le_div_of_nonneg_right h_card_le_hyp_224 h_le_hyp_12128.le
      _ ≤ (k : ℝ) * (k + 1) / H' := h_step_hyp_34028
      _ ≤ S⁻¹ ^ 8 := by linarith
  · have h_step_hyp_18502 : w.ideal_mem_of_mvpoly_poly_lem P n ![convexMeasureDef_308 (coreArithmeticDef_1862 t ((k : ℝ) * t)) e om, convexMeasureDef_146 e om] ![h_step_hyp_41600, h_zmod_hyp_8] =
        (w.core P).convexMeasureDef_4 (primeZmodDef_20 (w.sys P h7) n (convexMeasureDef_218 t ((k : ℝ) * t) e om) h_step_hyp_41600 ⊞₂
          primeZmodDef_20 (w.sys P h7) n (convexMeasureDef_338 e om) h_zmod_hyp_8) := by
      simp only [CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem, core_arithmetic_eq_lem_11726, CombinatoricsGraphNs232.cone_2, dif_pos h7, Core.convex_measure_eq_lem_510, convexMeasureDef_218, convexMeasureDef_338,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    set h_eq_hyp_2688 := primeZmodDef_20 (w.sys P h7) n (convexMeasureDef_218 t ((k : ℝ) * t) e om) h_step_hyp_41600 ⊞₂ primeZmodDef_20 (w.sys P h7) n (convexMeasureDef_338 e om) h_zmod_hyp_8
      with h_step_hyp_5082
    set d : (Fin k → (Bool × Fin H') × G) → ℝ := fun y => dist (((k : ℝ) * t).toNNReal⁻¹ •
        (IsConvexMeasureExistsPred76 (P : ℕ) (primeDef_26 (P : ℕ) Y H' G)
          (zmodDef_300 (w.sys P h7) n om h_step_hyp_41600 h_zmod_hyp_8 t e Y N' H' (coreArithmeticDef_112 Y N') G) y).convex_measure_eq_lem_120
            ((0 : AlgClosureLoc6 (P : ℕ)) : OnePoint (AlgClosureLoc6 (P : ℕ)))) h_eq_hyp_2688 with hd
    have core_arithmetic_exists_lem_630 : ∀ x, (D x).CoreArithmeticNs3170 P → dist ((D x).IsPrimeExistsPred186 P (w.A.res P) (w.ideal_mem_of_mvpoly_poly_lem P n ![om, om] ![h_step_hyp_41600, h_zmod_hyp_8]))
        (w.ideal_mem_of_mvpoly_poly_lem P n ![convexMeasureDef_308 (coreArithmeticDef_1862 t ((k : ℝ) * t)) e om, convexMeasureDef_146 e om] ![h_step_hyp_41600, h_zmod_hyp_8]) = d (IsLogSqrtInjLePred Y H' hk x) := by
      intro x hx
      rw [convex_measure_prop_of_prime_zmod_lem_52 w h7 ![h_step_hyp_41600, h_zmod_hyp_8] hY hN h_le_hyp_15170 hk ht hθ hθ₁ x hx, h_step_hyp_18502, (w.core P).convex_measure_eq_lem_1636.dist_eq]
      rfl
    have h_ne_zero_hyp_670 : ∀ y, d y ≤ 20 * S ^ 2 := fun y => convex_measure_le_lem_244 F y
    have core_arithmetic_exists_lem_828 : ∀ y, 0 ≤ d y := fun y => dist_nonneg
    have h_le_hyp_4048 : (0 : ℝ) ≤ 20 * S ^ 2 := by positivity
    have h_abs_hyp_36 : ∀ x, (if (D x).CoreArithmeticNs3170 P then dist ((D x).IsPrimeExistsPred186 P (w.A.res P) (w.ideal_mem_of_mvpoly_poly_lem P n ![om, om] ![h_step_hyp_41600, h_zmod_hyp_8]))
        (w.ideal_mem_of_mvpoly_poly_lem P n ![convexMeasureDef_308 (coreArithmeticDef_1862 t ((k : ℝ) * t)) e om, convexMeasureDef_146 e om] ![h_step_hyp_41600, h_zmod_hyp_8]) else 0) ≤
        (if IsFinrankExistsPred132 x then d x else 0) + (if IsFinrankExistsPred132 x then 0 else 20 * S ^ 2) := by
      intro x
      by_cases hg : (D x).CoreArithmeticNs3170 P <;> by_cases hx : IsFinrankExistsPred132 x
      · rw [if_pos hg, if_pos hx, if_pos hx, core_arithmetic_exists_lem_630 x hg, matrix_linear_eq_of_prime_lem_14 hk hx, add_zero]
      · rw [if_pos hg, if_neg hx, if_neg hx, core_arithmetic_exists_lem_630 x hg, zero_add]; exact h_ne_zero_hyp_670 _
      · rw [if_neg hg, if_pos hx, if_pos hx, add_zero]; exact core_arithmetic_exists_lem_828 x
      · rw [if_neg hg, if_neg hx, if_neg hx, zero_add]; exact h_le_hyp_4048
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset (Fin k → (Bool × Fin H') × G))) => h_abs_hyp_36 x
    rw [Finset.sum_add_distrib] at hsum
    have h2 : (∑ x : Fin k → (Bool × Fin H') × G, if IsFinrankExistsPred132 x then (0 : ℝ) else 20 * S ^ 2) =
        20 * S ^ 2 * (Finset.univ.filter fun x => ¬ IsFinrankExistsPred132 x).card := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]; ring
    rw [h2] at hsum
    have h_norm_lt_hyp_26 := convex_measure_le_lem_2886 F
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ] at h_norm_lt_hyp_26
    have hj := sqrt_card_sum_le_lem_10 (fun x => if IsFinrankExistsPred132 x then d x else 0)
      (fun x => by by_cases hx : IsFinrankExistsPred132 x <;> simp only [hx, if_true, if_false] <;> [exact core_arithmetic_exists_lem_828 x; exact le_rfl])
    have hsq : ∀ x, (if IsFinrankExistsPred132 x then d x else 0) ^ 2 = if IsFinrankExistsPred132 x then d x ^ 2 else 0 := fun x => by
      by_cases hx : IsFinrankExistsPred132 x <;> simp [hx]
    simp only [hsq] at hj
    have hA : (∑ x, if IsFinrankExistsPred132 x then d x else 0) / Fintype.card (Fin k → (Bool × Fin H') × G) ≤ S⁻¹ ^ 8 / 2 := by
      refine hj.trans ((Real.sqrt_le_sqrt ?_).trans h_sqrt_hyp_54)
      simpa only [one_div] using h_norm_lt_hyp_26
    have hB : (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ IsFinrankExistsPred132 x).card : ℝ) /
        Fintype.card (Fin k → (Bool × Fin H') × G)) ≤ S⁻¹ ^ 8 / 2 := by
      calc (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ IsFinrankExistsPred132 x).card : ℝ) /
            Fintype.card (Fin k → (Bool × Fin H') × G)) ≤ (20 * S ^ 2) * ((k : ℝ) * (k + 1) / H') :=
            mul_le_mul_of_nonneg_left h_step_hyp_34028 h_le_hyp_4048
        _ = (k : ℝ) * (k + 1) / H' * (20 * S ^ 2) := by ring
        _ ≤ S⁻¹ ^ 8 / 2 := h_step_hyp_2050
    calc _ ≤ ((∑ x, if IsFinrankExistsPred132 x then d x else 0) + 20 * S ^ 2 * (Finset.univ.filter fun x => ¬ IsFinrankExistsPred132 x).card) /
          Fintype.card (Fin k → (Bool × Fin H') × G) := div_le_div_of_nonneg_right hsum h_le_hyp_12128.le
      _ = (∑ x, if IsFinrankExistsPred132 x then d x else 0) / Fintype.card (Fin k → (Bool × Fin H') × G) +
          (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ IsFinrankExistsPred132 x).card : ℝ) /
            Fintype.card (Fin k → (Bool × Fin H') × G)) := by ring
      _ ≤ S⁻¹ ^ 8 / 2 + S⁻¹ ^ 8 / 2 := add_le_add hA hB
      _ = S⁻¹ ^ 8 := by ring


theorem convex_measure_le_lem_1454 : IsLogExistsPred56 := by
  refine ⟨300, ?_⟩
  intro w ω S G hR t k Y B i₀ n N' _ ht hk hY h_step_hyp_14172 val_fld_2436 hBS hn hq hlq
  have hS : (100 : ℝ) ≤ S := hR.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := ω.artin_galois_eq_of_sum_lem_26
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have hq' : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N' := by exact_mod_cast hq
  have h_step_hyp_14350 : Real.log ((Y : ℝ) * N') ≤ S / 2 := by exact_mod_cast hlq
  have h_step_hyp_25912 : ∀ P ∈ ω.S, Y < (P : ℕ) ∧ (P : ℝ) ≤ Y * (1 + S⁻¹ ^ 300) := fun P hP => by
    have h1 := h_step_hyp_14172 P hP
    rwa [← inv_pow] at h1
  have num := fun P (hP : P ∈ ω.S) =>
    CoreArithmeticNs2884.log_sqrt_le_lem_34 hS ht hk hY (h_step_hyp_25912 P hP).1 (h_step_hyp_25912 P hP).2 hq' h_step_hyp_14350
  obtain ⟨⟨hnS, -, core_arithmetic_eq_lem_1284, prop_fld_1940, -, -, diff_on_diff_exists_lem_8⟩, ⟨h_le_hyp_1782, -, h_le_hyp_15170, -, -, -⟩, ⟨h_mem_hyp_2592, hN2, h_le_hyp_1824, h_sum_eq_hyp_14⟩, -, -, -⟩ := num P₀ hP₀
  have hζ1 : (S ^ 300)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
  refine ⟨?_, core_arithmetic_prop_lem_3142 h_mem_hyp_2592 hN2 hS1 h_sum_eq_hyp_14 h_step_hyp_14172 hζ1 hq⟩
  intro om hom hle core_arithmetic_exists_lem_630 _
  set e : ℝ := 1 / (2 * (B : ℝ)) with he
  have hB : (2 : ℝ) ≤ B := by exact_mod_cast val_fld_2436
  have he0 : 0 < e := by positivity
  have h_lt_hyp_2108 : e ≤ 1 / 4 := by
    rw [he]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hyps : MeasurableStruct6 t ((k : ℝ) * t) e S k i₀ n om :=
    { convex_measure_le_lem_750 := by linarith
      k_pos := by omega
      log_abs_sum_mem_lem_4 := rfl
      polynomial_rings_lt_lem_40 := he0
      tot_deg_le_lem_36 := h_lt_hyp_2108
      prop_fld_2204 := by
        have h1 : (1 : ℝ) / (2 * e) = B := by rw [he]; field_simp
        rw [h1]; exact_mod_cast hn
      convex_measure_eq_lem_2594 := hom
      matrix_linear_le_lem_2158 := hle
      prop_fld_1300 := core_arithmetic_exists_lem_630 }
  have h7 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) := fun P hP => by
    have h1 : (7 : ℝ) < Y := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 5]
    have h2 := (h_step_hyp_25912 P hP).1
    have h3 : 7 < Y := by exact_mod_cast h1
    omega
  have hex : ∀ P (hP : P ∈ ω.S), ∃ h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod ((P : ℕ) ^ n),
      CombinatoricsGraphNs150 (CoreArithmeticNs2884.IsPrimeSumPrimeLePred P n N') ![h_step_hyp_41600, h_zmod_hyp_8] (coreArithmeticDef_1686 Y N') ∧
      ∀ᶠ I in Filter.atTop, ∀ [Fintype (Lift.convexMeasureDef_714 (IsPrimeLePred116 (coreArithmeticDef_112 Y N')) I)],
        Nonempty (ConvexMeasureNs2056 (w.sys P (h7 P hP)) n h_step_hyp_41600 h_zmod_hyp_8 t ((k : ℝ) * t) e S k i₀ om (coreArithmeticDef_112 Y N')
          (Lift.convexMeasureDef_714 (IsPrimeLePred116 (coreArithmeticDef_112 Y N')) I) Y N' (CoreArithmeticNs2884.convexMeasureDef_14 Y S) (CoreArithmeticNs2884.sqrt_le_lem_166 S k) (1 / k)
          (S⁻¹ ^ 30) S (CoreArithmeticNs2884.logSqrtDef_2 S P n Y N') ((S⁻¹ ^ 30) ^ 2 / 4) (S⁻¹ ^ 30)) := by
    intro P hP
    obtain ⟨⟨h_step_hyp_39614, hnp, h_val_eq_hyp_8, h_le_hyp_7428, core_arithmetic_eq_lem_17526, prop_fld_1074, h_log_hyp_218⟩, ⟨h_le_hyp_12766, h_le_hyp_15006, h_step_hyp_55106, h_step_hyp_49020, h_eq_hyp_4536, card_le_fld_18⟩, ⟨h_step_hyp_18068, h_eq_hyp_1908, -, -⟩,
      ⟨h_dvd_hyp_62, hQ, -, hτ, -, -, h_le_hyp_5570⟩, ⟨val_fld_4128, h_eq_hyp_4688, hδ1, h_log_hyp_28⟩, -⟩ := num P hP
    exact convex_measure_prop_of_log_sqrt_lem_4 (w.sys P (h7 P hP)) w.matrix_linear_mem_lem_64 hyps h_step_hyp_18068 h_eq_hyp_1908 prop_fld_1074 hQ h_dvd_hyp_62 hS1 h_step_hyp_39614 hnp h_log_hyp_218 h_val_eq_hyp_8
      (by omega) h_step_hyp_55106 card_le_fld_18 h_log_hyp_28 (by positivity) h_eq_hyp_4536 h_le_hyp_7428 core_arithmetic_eq_lem_17526 hτ h_le_hyp_5570 val_fld_4128 h_eq_hyp_4688 hδ1 (by positivity)
  choose h_step_hyp_41600 h_zmod_hyp_8 hE hI using hex
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ I in Filter.atTop, ∀ P ∈ ω.S, ∀ hP : P ∈ ω.S,
      ∀ [Fintype (Lift.convexMeasureDef_714 (IsPrimeLePred116 (coreArithmeticDef_112 Y N')) I)],
        Nonempty (ConvexMeasureNs2056 (w.sys P (h7 P hP)) n (h_step_hyp_41600 P hP) (h_zmod_hyp_8 P hP) t ((k : ℝ) * t) e S k i₀ om
          (coreArithmeticDef_112 Y N') (Lift.convexMeasureDef_714 (IsPrimeLePred116 (coreArithmeticDef_112 Y N')) I) Y N' (CoreArithmeticNs2884.convexMeasureDef_14 Y S) (CoreArithmeticNs2884.sqrt_le_lem_166 S k)
          (1 / k) (S⁻¹ ^ 30) S (CoreArithmeticNs2884.logSqrtDef_2 S P n Y N') ((S⁻¹ ^ 30) ^ 2 / 4) (S⁻¹ ^ 30)) :=
    (Filter.eventually_all_finset ω.S).2 fun P hP => (hI P hP).mono fun I hx _ => hx
  obtain ⟨I, h_step_hyp_18658⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12.exists
  haveI : Finite (Lift.convexMeasureDef_714 (IsPrimeLePred116 (coreArithmeticDef_112 Y N')) I) := Lift.convex_measure_eq_lem_994 _ _
  letI : Fintype (Lift.convexMeasureDef_714 (IsPrimeLePred116 (coreArithmeticDef_112 Y N')) I) := Fintype.ofFinite _
  haveI : NeZero (CoreArithmeticNs2884.convexMeasureDef_14 Y S) := ⟨by omega⟩
  have matrix_linear_exists_lem_1318 : 0 < t := by linarith
  have hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0) := by positivity
  have hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ he0.le]
    linarith
  refine ⟨Fin k → (Bool × Fin (CoreArithmeticNs2884.convexMeasureDef_14 Y S)) × Lift.convexMeasureDef_714 (IsPrimeLePred116 (coreArithmeticDef_112 Y N')) I, inferInstance,
    ⟨IsMatrixLinearLePred132 h_le_hyp_1824⟩, logSqrtDef_14 w.A Y N' (CoreArithmeticNs2884.convexMeasureDef_14 Y S) t (1 / 2 + e.toNNReal) h_mem_hyp_2592 hN2 h_le_hyp_15170 h_le_hyp_1824 matrix_linear_exists_lem_1318 hθ hθ₁, ?_⟩
  intro P hP
  obtain ⟨F⟩ := h_step_hyp_18658 P hP hP
  obtain ⟨⟨-, -, -, -, -, h_step_hyp_31808, -⟩, ⟨-, -, -, h_step_hyp_49020, h_eq_hyp_4536, -⟩, -, ⟨-, -, -, -, h_mem_hyp_1942, -, -⟩, -, ⟨h_sqrt_hyp_54, h_step_hyp_2050⟩⟩ := num P hP
  have core_arithmetic_exists_lem_630 := convex_measure_prop_of_prime_zmod_lem_44 w (h7 P hP) F h_mem_hyp_2592 hN2 h_le_hyp_15170 h_le_hyp_1824 matrix_linear_exists_lem_1318 hθ hθ₁ h_step_hyp_31808 h_step_hyp_49020 h_eq_hyp_4536 h_sqrt_hyp_54 h_step_hyp_2050 hS1
  refine ⟨core_arithmetic_exists_lem_630.1, ![h_step_hyp_41600 P hP, h_zmod_hyp_8 P hP], ⟨(hE P hP).1, fun α => ((hE P hP).2 α).trans h_mem_hyp_1942⟩, core_arithmetic_exists_lem_630.2⟩

end AnalyticZeroFree
