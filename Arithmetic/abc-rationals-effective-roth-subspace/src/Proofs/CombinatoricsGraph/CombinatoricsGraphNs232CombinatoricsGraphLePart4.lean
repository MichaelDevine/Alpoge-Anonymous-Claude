import Proofs.CoreArithmetic.CoreArithmeticNs3278CombinatoricsGraphNs232Part2
import Proofs.CoreArithmetic.ExplicitBoundsCoreArithmeticLePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3278.CombinatoricsGraphNs232
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.Heights.CombinatoricsGraphNs786 CoreArithmeticNs3666

theorem combinatorics_graph_le_lem_728 (t X Y J c L : ℝ) (t1 : 1 ≤ t) (hX : 4 * t ^ 19 ≤ X) (h_mem_hyp_2608 : 0 ≤ Y) (hY : Y ≤ J)
    (matrix_eq_zero_lem_168 : 8 * t ^ 31 ≤ J) (hc0 : 0 ≤ c) (hc : c ≤ t ^ 2) (hL : X ≤ L) :
    2 * t ^ 2 * (X * Y + 2 * c * (X * X * t ^ 10)) ≤ L ^ 2 * J / t ^ 17 := by
  have submoduleDef_184 : 0 < t := by linarith
  have h_lt_hyp_448 : 0 < t ^ 17 := pow_pos submoduleDef_184 17
  have MatrixLinearNs766 : 0 ≤ X := le_trans (by positivity) hX
  have ConvexMeasureNs1902 : 0 ≤ J := le_trans (by positivity) matrix_eq_zero_lem_168
  rw [le_div_iff₀ h_lt_hyp_448]
  have a1 : 2 * t ^ 19 * X * Y ≤ X * X * J / 2 := by
    have h1 : 2 * t ^ 19 * Y ≤ X / 2 * J := mul_le_mul (by linarith) hY h_mem_hyp_2608 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h1 MatrixLinearNs766]
  have a2 : 4 * c * t ^ 29 * X * X ≤ X * X * J / 2 := by
    have h2 : 4 * c * t ^ 29 ≤ J / 2 := by
      have : c * t ^ 29 ≤ t ^ 2 * t ^ 29 := mul_le_mul_of_nonneg_right hc (by positivity)
      have e : t ^ 2 * t ^ 29 = t ^ 31 := by ring
      linarith
    nlinarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg MatrixLinearNs766 MatrixLinearNs766)]
  have a3 : X * X ≤ L ^ 2 := by rw [sq]; exact mul_le_mul hL hL MatrixLinearNs766 (MatrixLinearNs766.trans hL)
  calc 2 * t ^ 2 * (X * Y + 2 * c * (X * X * t ^ 10)) * t ^ 17
        = 2 * t ^ 19 * X * Y + 4 * c * t ^ 29 * X * X := by ring
    _ ≤ X * X * J := by linarith
    _ ≤ L ^ 2 * J := mul_le_mul_of_nonneg_right a3 ConvexMeasureNs1902

theorem combinatorics_graph_le_lem_2562 (t L : ℝ) (k : ℕ) (h_le_hyp_6700 : 20 ≤ t) (hk : 15 ≤ k) (hL : t ^ k * t ^ 5 ≤ L) :
    2 * t ^ 2 * (3 + 2 * t ^ k) ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := by
  have submoduleDef_184 : 0 < t := by linarith
  have q : 0 ≤ 4 / t ^ 3 + 1 / t ^ 5 := by positivity
  have e : t ^ k * t ^ 5 * (4 / t ^ 3 + 1 / t ^ 5) = 4 * t ^ 2 * t ^ k + t ^ k := by
    field_simp
  have idealDef_134 : 6 * t ^ 2 ≤ t ^ k := by
    have h3 : t ^ 3 ≤ t ^ k := pow_le_pow_right₀ (by linarith) (by omega)
    have matrix_linear_eq_lem_9940 : t ^ 3 = t * t ^ 2 := by ring
    nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_6700 (sq_nonneg t)]
  calc 2 * t ^ 2 * (3 + 2 * t ^ k) ≤ t ^ k * t ^ 5 * (4 / t ^ 3 + 1 / t ^ 5) := by rw [e]; nlinarith
    _ ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := mul_le_mul_of_nonneg_right hL q

theorem combinatorics_graph_eq_lem_1400 : IsCoreArithmeticEqPred2386 := by
  intro h_step_hyp_43736 h_eq_hyp_4546 h_step_hyp_9860 IsConvexMeasureExistsPred82 hK A d n W 𝔖 h𝔖 hc
  have hB := W.val_fld_6034
  have h_le_hyp_6700 : (20 : ℝ) ≤ W.t := by
    have h := hB.prop_fld_2310.2.1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    show (20 : ℝ) ≤ W.t
    linarith
  have t0 : 0 ≤ W.t := by linarith
  have t1 : 1 ≤ W.t := by linarith
  have tpos : 0 < W.t := by linarith
  have tb : W.t ^ (10 * (W.b + 30)) ≤ W.J := hB.prop_fld_2026
  have matrix_linear_eq_of_matrix_lem_1076 : ∀ i : ℕ, i ≤ 500 → W.t ^ i ≤ W.J := fun i hi =>
    (pow_le_pow_right₀ t1 (by have := hB.prop_fld_910; omega)).trans tb
  have h_lt_hyp_1306 : 0 < W.J := by have := hB.prop_fld_718; linarith
  have hJ1 : 1 ≤ W.J := by have := hB.prop_fld_718; linarith
  have h_le_hyp_11156 : (361 : ℝ) ^ 2 ≤ W.J := by
    have h4 : (20 : ℝ) ^ 4 ≤ W.t ^ 4 := pow_le_pow_left₀ (by norm_num) h_le_hyp_6700 4
    have := matrix_linear_eq_of_matrix_lem_1076 4 (by norm_num)
    norm_num at h4 ⊢
    linarith
  have h_le_hyp_3712 : W.t ^ 2 ≤ 2 * W.J := by have := matrix_linear_eq_of_matrix_lem_1076 2 (by norm_num); linarith
  have h_le_hyp_4980 : W.t ^ 3 ≤ W.J := matrix_linear_eq_of_matrix_lem_1076 3 (by norm_num)
  have F : ∀ (z : ℝ) (j : Fin n), ∃ (y : A.M.F) (B : Finset Nat.Primes), W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J →
      (A.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs2026.ConvexMeasureNs836 y W.coreArithmeticDef_2088 ∧ d.D y ≤ (1 + W.coreArithmeticDef_2040) * ((j : ℕ) + 1) * ackermannBound W.t W.Λ * z + W.coreArithmeticDef_1596 ∧
      (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * IsDisjointAbsPrimeEventuallyPred W.J + 2 * W.J ^ 4 ∧
      ∀ P ∈ ExplicitBounds.primeDef_146 W.J, P ∉ B → ∃ E, ExplicitBounds.ConvexMeasureNs634 ((P : ℕ) ^ n) (fun _ : Unit => MatrixLinearNs370.expDef z 0) E (W.J⁻¹ ^ 4) ∧
        dist (A.primeDef_126 P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.coreArithmeticDef_974) := by
    intro z j
    by_cases hz : W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J
    · obtain ⟨y, B, h⟩ := h_eq_hyp_4546 W j z hz.1 hz.2
      exact ⟨y, B, fun _ => h⟩
    · obtain ⟨y, B, -⟩ := h_eq_hyp_4546 W j (W.t ^ 2) le_rfl h_le_hyp_3712
      exact ⟨y, B, fun h => absurd h hz⟩
  choose y B h_mem_hyp_1420 using F
  set Ball : Finset Nat.Primes := 𝔖.biUnion fun z => Finset.univ.biUnion fun j : Fin n => B z j with h_step_hyp_6368
  have h_card_le_hyp_148 : (Ball.card : ℝ) ≤ (IsDisjointAbsPrimeEventuallyPred W.J : ℝ) / 50 + W.J ^ 5 := by
    set X : ℝ := 2 * W.t⁻¹ ^ 3 * IsDisjointAbsPrimeEventuallyPred W.J + 2 * W.J ^ 4 with hX
    have h1 : Ball.card ≤ ∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => Finset.card_biUnion_le)
    have h2 : (((∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card : ℕ)) : ℝ) ≤ ∑ z ∈ 𝔖, ∑ _j : Fin n, X := by
      push_cast
      exact Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => (h_mem_hyp_1420 z j (h𝔖 z hz)).2.2.2.1
    have h3 : (∑ z ∈ 𝔖, ∑ _j : Fin n, X) = (𝔖.card : ℝ) * n * X := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have polynomial_rings_le_lem_24 : W.t ^ 3 * W.t⁻¹ ^ 3 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ tpos.ne', one_pow]
    have h_le_hyp_1494 : 0 ≤ W.t⁻¹ ^ 3 := pow_nonneg (inv_nonneg.2 t0) 3
    have e1 : (n : ℝ) * 𝔖.card * W.t⁻¹ ^ 3 ≤ 1 / 100 := by
      calc (n : ℝ) * 𝔖.card * W.t⁻¹ ^ 3 ≤ (W.t ^ 3 / 100) * W.t⁻¹ ^ 3 :=
            mul_le_mul_of_nonneg_right (by linarith) h_le_hyp_1494
        _ = (W.t ^ 3 * W.t⁻¹ ^ 3) / 100 := by ring
        _ = 1 / 100 := by rw [polynomial_rings_le_lem_24]
    have h_card_le_hyp_190 : (n : ℝ) * 𝔖.card ≤ W.J / 100 := by linarith
    have e2 : (n : ℝ) * 𝔖.card * (2 * W.J ^ 4) ≤ W.J / 100 * (2 * W.J ^ 4) :=
      mul_le_mul_of_nonneg_right h_card_le_hyp_190 (by positivity)
    have hP0 : (0 : ℝ) ≤ IsDisjointAbsPrimeEventuallyPred W.J := Nat.cast_nonneg _
    have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_right e1 hP0
    have IsMatrixLinearEqPred602 : 0 ≤ W.J ^ 5 := by positivity
    calc (Ball.card : ℝ) ≤ (𝔖.card : ℝ) * n * X := by
          rw [← h3]; exact le_trans (by exact_mod_cast h1) h2
      _ = 2 * ((n : ℝ) * 𝔖.card * W.t⁻¹ ^ 3 * IsDisjointAbsPrimeEventuallyPred W.J) + (n : ℝ) * 𝔖.card * (2 * W.J ^ 4) := by
          rw [hX]; ring
      _ ≤ (IsDisjointAbsPrimeEventuallyPred W.J : ℝ) / 50 + W.J ^ 5 := by nlinarith
  obtain ⟨hcard, h_le_hyp_860⟩ := h_step_hyp_43736 W.J h_le_hyp_11156 Ball h_card_le_hyp_148
  have hsub : ∀ P ∈ ExplicitBounds.primeDef_146 W.J \ Ball, P ∈ ExplicitBounds.primeDef_146 W.J := fun P hP => (Finset.mem_sdiff.1 hP).1
  have hl : ((IsConvexMeasureLePred94 W.b W.t : ℝ≥0) : ℝ) = ((IsConvexMeasureLePred94 W.b W.t : ℕ) : ℝ) := NNReal.coe_natCast _
  have val_fld_4140 : W.t ^ W.b ≤ ((IsConvexMeasureLePred94 W.b W.t : ℕ) : ℝ) := Nat.le_ceil _
  have hKW := hK W
  have c0 : 0 ≤ W.c₀ := W.hA.nonneg
  refine ⟨{
    schemesCurvesDef_788 := W.c₀
    finrank_lt_lem_104 := W.hA
    IsDisjointAbsPrimeEventuallyPred := ExplicitBounds.primeDef_146 W.J \ Ball
    val_fld_3292 := ⌈W.J ^ 10⌉₊
    val_fld_5290 := 11 * W.t
    log_le_fld_32 := fun P hP => ⟨(h_le_hyp_860 P (hsub P hP)).2.2.1, (h_le_hyp_860 P (hsub P hP)).2.2.2.trans (by linarith [hB.log_le_lem_222])⟩
    lam := (IsConvexMeasureLePred94 W.b W.t : ℝ≥0)
    κ := ackermannBound W.t W.Λ
    κ₁ := IsPrimeSumMemPred W.t W.Λ
    κ' := MatrixLinearNs1650.sumDef_208 (IsConvexMeasureLePred W.t) W.Λ
    prop_fld_2326 := le_trans (by positivity) hKW.1
    coreArithmeticDef_684 := W.coreArithmeticDef_2188
    IsAbsExistsPred204 := W.ζ
    prime_eq_fld := W.ζ'
    prop_fld_56 := fun P hP => (IsConvexMeasureExistsPred82 W P (hsub P hP)).1
    prop_fld_2242 := by
      intro P hP
      exact (IsConvexMeasureExistsPred82 W P (hsub P hP)).2.2.2
    isExact := fun P hP => (IsConvexMeasureExistsPred82 W P (hsub P hP)).2.1
    prop_fld_1700 := by
      intro P hP
      exact (IsConvexMeasureExistsPred82 W P (hsub P hP)).2.2.1
    cardDef_28 := W.cardDef_92
    polynomialRingsDef_430 := by
      intro P hP
      exact (h_step_hyp_9860 W).1 P (hsub P hP)
    sizes := 𝔖
    prop_fld_598 := fun z hz => le_trans (pow_nonneg t0 2) (h𝔖 z hz).1
    zmodDef_356 := W.coreArithmeticDef_2088
    coreArithmeticDef_1112 := W.coreArithmeticDef_2040
    coreArithmeticDef_672 := W.coreArithmeticDef_1596
    coreArithmeticDef_864 := W.coreArithmeticDef_974
    val_fld_6478 := W.J⁻¹ ^ 4
    lift := y
    lift_spec := by
      intro z hz j
      obtain ⟨h1, h2, h3, -, h5⟩ := h_mem_hyp_1420 z j (h𝔖 z hz)
      refine ⟨h1, h2, h3, fun P hP => h5 P (hsub P hP) fun h_le_hyp_15198 => (Finset.mem_sdiff.1 hP).2 ?_⟩
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, h_le_hyp_15198⟩⟩
    core_arithmetic_le_lem_1038 := ⌊W.J ^ (1 / 4 : ℝ)⌋₊
    abelianHeightsDef_622 := W.J ^ 3
    η := W.J⁻¹ ^ 2
    prop_fld_876 := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hJ1 (by norm_num))
    val_fld_6058 := pow_pos (inv_pos.2 h_lt_hyp_1306) 2 }, ?_, rfl, rfl, rfl, rfl⟩
  refine
    { card_le_fld_8 := hcard
      prop_fld_260 := fun P hP => ⟨(h_le_hyp_860 P (hsub P hP)).1, (h_le_hyp_860 P (hsub P hP)).2.1⟩
      val_fld_3292 := Nat.le_ceil _
      val_fld_5290 := rfl
      schemesCurvesDef_788 := hB.prop_fld_2310.2.2
      lam := ?_
      artinGaloisDef_72 := ?_
      coreArithmeticDef_684 := ?_
      cardDef_28 := ?_
      zmodDef_356 := Nat.floor_le (pow_nonneg t0 _)
      coreArithmeticDef_1112 := rfl
      coreArithmeticDef_672 := ?_
      coreArithmeticDef_864 := ?_
      val_fld_6478 := ⟨by positivity, le_rfl⟩
      sizes := h𝔖
      core_arithmetic_le_lem_1038 := rfl
      abelianHeightsDef_622 := rfl
      η := rfl }
  · show ((IsConvexMeasureLePred94 W.b W.t : ℝ≥0) : ℝ) = ((⌈W.t ^ W.b⌉₊ : ℕ) : ℝ)
    rw [hl]
  · show ((IsConvexMeasureLePred94 W.b W.t : ℝ≥0) : ℝ) ^ 2 / 3 ≤ ackermannBound W.t W.Λ ∧ ackermannBound W.t W.Λ ≤ MatrixLinearNs1650.sumDef_208 (IsConvexMeasureLePred W.t) W.Λ ∧
      MatrixLinearNs1650.sumDef_208 (IsConvexMeasureLePred W.t) W.Λ ≤ (1 + 3 / W.t ^ 2) * ackermannBound W.t W.Λ ∧
      MatrixLinearNs1650.sumDef_208 (IsConvexMeasureLePred W.t) W.Λ ≤ 2 / 5 * ((IsConvexMeasureLePred94 W.b W.t : ℝ≥0) : ℝ) ^ 2
    rw [hl]
    exact hKW
  · show 0 ≤ W.coreArithmeticDef_2188 ∧ W.coreArithmeticDef_2188 ≤ √(2 * n) * ((IsConvexMeasureLePred94 W.b W.t : ℝ≥0) : ℝ) / W.t ^ 2
    rw [hl]
    unfold CombinatoricsGraphNs232.coreArithmeticDef_2188 IsConvexMeasureLePred
    refine ⟨by positivity, le_of_eq ?_⟩
    show √(2 * n) * W.t⁻¹ ^ 2 * ((IsConvexMeasureLePred94 W.b W.t : ℕ) : ℝ) =
      √(2 * n) * ((IsConvexMeasureLePred94 W.b W.t : ℕ) : ℝ) / W.t ^ 2
    ring
  · intro k s hk hs0 hs
    show 0 ≤ W.cardDef_92 k s ∧ W.cardDef_92 k s ≤ n * ((IsConvexMeasureLePred94 W.b W.t : ℝ≥0) : ℝ) ^ 2 / (2 * W.t ^ 2)
    rw [hl]
    exact (h_step_hyp_9860 W).2 k s hk hs0 hs
  · show 0 ≤ W.coreArithmeticDef_1596 ∧ W.coreArithmeticDef_1596 ≤ ((IsConvexMeasureLePred94 W.b W.t : ℝ≥0) : ℝ) ^ 2 * W.J / W.t ^ 17
    rw [hl]
    have eA : W.coreArithmeticDef_1596 = 2 * W.t ^ 2 * (W.t ^ W.b * W.t ^ W.C + 2 * W.c₀ * (W.t ^ W.b * W.t ^ W.b * W.t ^ 10)) := by
      unfold CombinatoricsGraphNs232.coreArithmeticDef_1596
      ring
    rw [eA]
    refine ⟨by positivity, ?_⟩
    have hX : 4 * W.t ^ 19 ≤ W.t ^ W.b := by
      have h_le_hyp_11598 : W.t ^ 20 ≤ W.t ^ W.b := pow_le_pow_right₀ t1 (by have := hB.prop_fld_910; omega)
      have h_eq_hyp_1574 := pow_nonneg t0 19
      calc 4 * W.t ^ 19 ≤ 20 * W.t ^ 19 := by linarith
        _ ≤ W.t * W.t ^ 19 := mul_le_mul_of_nonneg_right h_le_hyp_6700 h_eq_hyp_1574
        _ = W.t ^ 20 := by ring
        _ ≤ W.t ^ W.b := h_le_hyp_11598
    have h_step_hyp_806 : 8 * W.t ^ 31 ≤ W.J := by
      have h32 := matrix_linear_eq_of_matrix_lem_1076 32 (by norm_num)
      have h31 := pow_nonneg t0 31
      calc 8 * W.t ^ 31 ≤ 20 * W.t ^ 31 := by linarith
        _ ≤ W.t * W.t ^ 31 := mul_le_mul_of_nonneg_right h_le_hyp_6700 h31
        _ = W.t ^ 32 := by ring
        _ ≤ W.J := h32
    exact combinatorics_graph_le_lem_728 W.t (W.t ^ W.b) (W.t ^ W.C) W.J W.c₀ _ t1 hX (pow_nonneg t0 _) hB.prop_fld_2342 h_step_hyp_806 c0 hB.prop_fld_2310.2.2 val_fld_4140
  · show W.coreArithmeticDef_974 ≤ ((IsConvexMeasureLePred94 W.b W.t : ℝ≥0) : ℝ) * (4 / W.t ^ 3 + 1 / W.t ^ 5)
    rw [hl]
    unfold CombinatoricsGraphNs232.coreArithmeticDef_974
    have h_le_hyp_14844 : 5 ≤ W.b := by have := hB.prop_fld_910; omega
    refine combinatorics_graph_le_lem_2562 W.t _ (W.b - 5) h_le_hyp_6700 (by have := hB.prop_fld_910; omega) ?_
    rw [← pow_add, Nat.sub_add_cancel h_le_hyp_14844]
    exact val_fld_4140

end Arithmetic2.E.CoreArithmeticNs3278.CombinatoricsGraphNs232
