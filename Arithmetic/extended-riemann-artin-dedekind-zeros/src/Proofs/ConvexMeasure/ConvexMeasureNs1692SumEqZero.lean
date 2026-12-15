module
public import Proofs.ConvexMeasure.ConvexMeasureNs1362ContMeasurableLe
public import Proofs.CombinatoricsGraph.ConvexMeasureNs1488AbsNe58
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1076CombinatoricsGraphEq
public import Proofs.ConvexMeasure.ConvexMeasureNs60LogEqPrime
public import Proofs.ConvexMeasure.ConvexMeasureNs472MeasurableAbsLe
public import Proofs.ConvexMeasure.ConeConvexMeasureLePart2
public import Proofs.ConvexMeasure.ConeMeasurableEq68

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs1692

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ArtinGaloisNs38 ArtinDedekindLSeries.ConvexMeasureNs1488

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem sum_eq_zero_lem_36 (r : ℕ) : ∑ i : Fin (r + 1), rho r i = 0 := by
  have h1 : ∑ i : Fin (r + 1), ((i : ℕ) : ℝ) = ∑ i ∈ Finset.range (r + 1), (i : ℝ) :=
    Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) (r + 1)
  have h2 : (∑ i ∈ Finset.range (r + 1), (i : ℝ)) * 2 = ((r : ℝ) + 1) * r := by
    have h := Finset.sum_range_id_mul_two (r + 1)
    rw [Nat.add_sub_cancel] at h
    have h' : ((∑ i ∈ Finset.range (r + 1), i : ℕ) : ℝ) * 2 = (((r + 1) * r : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    exact h'
  simp only [ConvexMeasureNs188.rho, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h1]
  push_cast
  linarith

theorem convex_measure_le_of_sum_lem_14 (r : ℕ) : ∑ i : Fin (r + 1), rho r i ^ 2 ≤ (r + 1) * (r : ℝ) ^ 2 := by
  have h : ∀ i : Fin (r + 1), rho r i ^ 2 ≤ (r : ℝ) ^ 2 := by
    intro i
    have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    have matrix_linear_eq_zero_lem_1390 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    unfold ConvexMeasureNs188.rho
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (r : ℝ) / 2 + (i : ℕ))
      (by linarith : (0 : ℝ) ≤ 3 * (r : ℝ) / 2 - (i : ℕ))]
  calc ∑ i : Fin (r + 1), rho r i ^ 2 ≤ ∑ _i : Fin (r + 1), (r : ℝ) ^ 2 :=
        Finset.sum_le_sum fun i _ => h i
    _ = (r + 1) * (r : ℝ) ^ 2 := by simp

theorem convex_measure_prop_of_sum_lem_10 (r : ℕ) (x A : ℝ) :
    ∑ i : Fin (r + 1), (x * rho r i + A) ^ 2 =
      x ^ 2 * ∑ i : Fin (r + 1), rho r i ^ 2 + (r + 1) * A ^ 2 := by
  have h : ∀ i : Fin (r + 1), (x * rho r i + A) ^ 2 = x ^ 2 * rho r i ^ 2 + 2 * x * A * rho r i + A ^ 2 :=
    fun i => by ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, sum_eq_zero_lem_36, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

theorem convex_measure_prop_of_sum_lem_14 (r : ℕ) {A G : ℝ} (hG : 0 ≤ G) (h_mem_hyp_440 : G * r ≤ 2 * A) :
    ∑ i : Fin (r + 1), (((A + G * rho r i).toNNReal : ℝ≥0) : ℝ) ^ 2 =
      G ^ 2 * ∑ i : Fin (r + 1), rho r i ^ 2 + (r + 1) * A ^ 2 := by
  have h : ∀ i : Fin (r + 1), (((A + G * rho r i).toNNReal : ℝ≥0) : ℝ) = G * rho r i + A := by
    intro i
    have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    have h0 : 0 ≤ A + G * rho r i := by
      unfold ConvexMeasureNs188.rho
      nlinarith [mul_nonneg hG (sub_nonneg.2 hi)]
    rw [Real.coe_toNNReal _ h0]
    ring
  simp only [h]
  exact convex_measure_prop_of_sum_lem_10 r G A

theorem convex_measure_le_lem_2062 {g G R A T E : ℝ} (hg0 : 0 ≤ g) (hG : 0 ≤ G) (h_le_hyp_13138 : g ≤ max 1 G) (hR : 0 ≤ R)
    (hRE : R ≤ E) (hT : G ^ 2 * R + A ≤ T) : g ^ 2 * R + A ≤ T + E := by
  have hm : g ^ 2 ≤ 1 + G ^ 2 := by
    rcases le_total 1 G with h | h
    · rw [max_eq_right h] at h_le_hyp_13138
      nlinarith
    · rw [max_eq_left h] at h_le_hyp_13138
      nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hm hR]

omit [Fact p.Prime] in
theorem convex_measure_eq_lem_2644 (L : ConvexMeasureStruct52 p n) :
    L.a • coreArithmeticDef_1914 r L.b L.c = primeZmodDef_50 r (L.a • L.b) (L.a • L.c) := by
  funext i j μ
  show L.a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * L.b j μ + L.c j μ) =
    (r - (i : ℕ)) • (L.a * L.b j μ) + L.a * L.c j μ
  rw [nsmul_eq_mul]
  ring

theorem abs_le_of_card_zmod_lem_2 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hp : 7 ≤ p) (L : ConvexMeasureStruct52 p n) {N : Finset (OnePoint (ZMod p))}
    (hN : N.card = 3) (j : ℕ) {μ : ℝ} (hμ : μ ∈ matrix_linear_eq_lem_80 p) :
    ∃ e : ℕ, Odd e ∧ (AnalyticZeroFree.Cone.zmodZmodDef_270 N (fun _ => L.a • L.b) j μ : ℝ) ≤
      max 1 (μ - 3 * |(L.a : ℝ) * L.b j μ - e * μ|) := by
  obtain ⟨h1, h2⟩ := AnalyticZeroFree.Cone.convex_measure_le_lem_700 hW hμ
  have hμ0 : 0 < μ := by linarith
  have h_ne_zero_hyp_732 : μ ≠ 0 := hμ0.ne'
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have ha0 : (0 : ℝ) ≤ L.a := L.a.2
  have hb1 : (L.b j μ : ℝ) ≤ 1 := by exact_mod_cast L.prop_fld_1162 j μ
  set ω : ℝ≥0 := L.a * L.b j μ / μ.toNNReal with hω
  have h_le_hyp_8598 : (ω : ℝ) = L.a * L.b j μ / μ := by
    rw [hω, NNReal.coe_div, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  have h3 : 3 * (ω : ℝ) ≤ 2 * p := by
    rw [h_le_hyp_8598, ← mul_div_assoc, div_le_iff₀ hμ0]
    by_cases hb : L.b j μ = 0
    · rw [hb, NNReal.coe_zero]
      nlinarith [mul_pos hp0 hμ0]
    · have hlo := (L.prop_fld_168 j μ hb).1
      have h3a := L.prop_fld_1202
      nlinarith [mul_le_mul_of_nonneg_left hb1 ha0, mul_le_mul_of_nonneg_left hlo.le hp0.le, mul_pos hp0 hμ0]
  obtain ⟨e, he, hd⟩ := ArtinDedekindLSeries.ConvexMeasureNs1488.abs_le_of_card_zmod_lem hp hN h3
  refine ⟨e, he, ?_⟩
  have hg : (AnalyticZeroFree.Cone.zmodZmodDef_270 N (fun _ => L.a • L.b) j μ : ℝ) = μ * (zmodZmodDef_264 N ω : ℝ) := by
    show ((μ.toNNReal * zmodZmodDef_264 N ω : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  rw [hg]
  refine (mul_le_mul_of_nonneg_left hd hμ0.le).trans ?_
  rw [mul_max_of_nonneg _ _ hμ0.le]
  refine max_le_max ?_ (le_of_eq ?_)
  · rw [mul_one_div, div_le_one hp0]
    exact h2.le
  · rw [h_le_hyp_8598]
    have hq : (L.a : ℝ) * L.b j μ / μ - e = ((L.a : ℝ) * L.b j μ - e * μ) / μ := by
      field_simp
    rw [hq, abs_div, abs_of_pos hμ0]
    field_simp
    try ring

theorem exp_norm_le_lem_48 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hp : 7 ≤ p) (L : ConvexMeasureStruct52 p n) {N : Finset (OnePoint (ZMod p))}
    (hN : N.card = 3) {B : Set ℝ} (hB : IsMeasurableZmodLtPred L B) (j : ℕ) {μ : ℝ} (hμ : μ ∈ matrix_linear_eq_lem_80 p) :
    ∑ i : Fin (r + 1), ((AnalyticZeroFree.Cone.zmodZmodDef_270 N (fun _ => L.a • L.b) j μ : ℝ) * rho r i +
        ∑ _v ∈ N, ((((L.a • L.c) j μ : ℝ≥0) : ℝ) + (r : ℝ) * (((L.a • L.b) j μ : ℝ≥0) : ℝ) / 2)) ^ 2 ≤
      ∑ i : Fin (r + 1), (convexMeasureDef_196 r L.a L.b L.c i j μ : ℝ) ^ 2 +
        ∑ e ∈ convexMeasureDef_804 L.a L.lo, ∑ i : Fin (r + 1), (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e i j μ : ℝ) ^ 2 +
          ∑ i : Fin (r + 1), (convexMeasureDef_502 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 + (r + 1) * (r : ℝ) ^ 2 := by
  classical
  obtain ⟨h1, h2⟩ := AnalyticZeroFree.Cone.convex_measure_le_lem_700 hW hμ
  have hμ0 : 0 < μ := by linarith
  have ha0 : (0 : ℝ) < L.a := L.a_pos
  have polynomial_rings_eq_lem_496 : (0 : ℝ) ≤ L.b j μ := (L.b j μ).2
  have hc0 : (0 : ℝ) ≤ L.c j μ := (L.c j μ).2
  have hb1 : (L.b j μ : ℝ) ≤ 1 := by exact_mod_cast L.prop_fld_1162 j μ
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_eq_hyp_5568 : (0.76 : ℝ) = 19 / 25 := by norm_num
  have h_step_hyp_25618 : ∑ _v ∈ N, ((((L.a • L.c) j μ : ℝ≥0) : ℝ) + (r : ℝ) * (((L.a • L.b) j μ : ℝ≥0) : ℝ) / 2) =
      3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) := by
    rw [Finset.sum_const, hN, nsmul_eq_mul]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    push_cast
    ring
  rw [h_step_hyp_25618, convex_measure_prop_of_sum_lem_10]
  have hg0 : (0 : ℝ) ≤ AnalyticZeroFree.Cone.zmodZmodDef_270 N (fun _ => L.a • L.b) j μ := NNReal.coe_nonneg _
  have h_step_hyp_14068 : 0 ≤ ∑ i : Fin (r + 1), rho r i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hRE := convex_measure_le_of_sum_lem_14 r
  have h_eq_hyp_1070 : 0 ≤ ∑ i : Fin (r + 1), (convexMeasureDef_196 r L.a L.b L.c i j μ : ℝ) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have h_mem_hyp_1354 : 0 ≤ ∑ e ∈ convexMeasureDef_804 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e i j μ : ℝ) ^ 2 :=
    Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  have h_mem_hyp_1064 : 0 ≤ ∑ i : Fin (r + 1), (convexMeasureDef_502 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  obtain ⟨e', matrix_linear_eq_zero_lem_1192, IsSumExistsPred28⟩ := abs_le_of_card_zmod_lem_2 hW hp L hN j hμ
  by_cases hhi : μ ∈ IsAbsLePred30 (L.a : ℝ)
  ·
    have h_eq_hyp_1618 : 19 / 25 * (L.a : ℝ) ≤ μ := by
      have h := (show 0.76 * (L.a : ℝ) ≤ μ from hhi)
      rwa [h_eq_hyp_5568] at h
    have h_ne_zero_hyp_1506 : 0 ≤ matrixLinearDef_1192 L.a L.b j μ := by
      unfold matrixLinearDef_1192
      exact le_max_left _ _
    have h_le_hyp_14222 : matrixLinearDef_1192 L.a L.b j μ ≤ 3 * L.a * L.b j μ := by
      unfold matrixLinearDef_1192
      refine max_le (by positivity) ?_
      have := min_le_left ((L.a : ℝ) * L.b j μ) μ
      nlinarith
    have h_ne_hyp_194 : ∑ i : Fin (r + 1), (convexMeasureDef_196 r L.a L.b L.c i j μ : ℝ) ^ 2 =
        matrixLinearDef_1192 L.a L.b j μ ^ 2 * ∑ i : Fin (r + 1), rho r i ^ 2 +
          (r + 1) * (3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2)) ^ 2 := by
      simp only [convexMeasureDef_196, Set.indicator_of_mem hhi]
      exact convex_measure_prop_of_sum_lem_14 r h_ne_zero_hyp_1506 (by nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_14222 hr0, mul_nonneg ha0.le hc0])
    refine convex_measure_le_lem_2062 hg0 h_ne_zero_hyp_1506 (IsSumExistsPred28.trans (max_le_max le_rfl ?_)) h_step_hyp_14068 hRE (by linarith)
    unfold matrixLinearDef_1192
    rcases matrix_linear_eq_zero_lem_1192 with ⟨k, rfl⟩
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      refine le_max_of_le_right ?_
      have h_eq_hyp_8490 : (((2 * 0 + 1 : ℕ) : ℝ)) = 1 := by norm_num
      rw [h_eq_hyp_8490, one_mul]
      rcases le_total ((L.a : ℝ) * L.b j μ) μ with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]
        linarith
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]
        linarith
    · refine le_trans ?_ (le_max_left _ _)
      have schemes_curves_mem_lem_272 : (3 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        push_cast
        linarith
      have hab : (L.a : ℝ) * L.b j μ ≤ L.a := by nlinarith
      nlinarith [neg_le_abs ((L.a : ℝ) * L.b j μ - ((2 * k + 1 : ℕ) : ℝ) * μ),
        mul_le_mul_of_nonneg_right schemes_curves_mem_lem_272 hμ0.le]
  · have hlt : μ < 19 / 25 * (L.a : ℝ) := by
      have h := not_le.1 (show ¬ (0.76 * (L.a : ℝ) ≤ μ) from hhi)
      rwa [h_eq_hyp_5568] at h
    have h_eq_hyp_1402 := hB.2 j μ hhi
    have witt_subspace_eq_zero_lem_174 : (L.b j μ : ℝ) = 0 → ∀ e : ℕ, Odd e → μ - 3 * |(L.a : ℝ) * L.b j μ - e * μ| ≤ 0 := by
      intro hb e he
      rw [hb, mul_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      have : (1 : ℝ) ≤ e := Nat.one_le_cast.2 he.pos
      nlinarith [mul_le_mul_of_nonneg_right this hμ0.le]
    by_cases polynomial_rings_le_of_mvpoly_poly_lem_152 : ∃ e ∈ convexMeasureDef_804 (L.a : ℝ) L.lo, μ ∈ IsPrimePrimeLtPred6 (L.a : ℝ) B e
    · obtain ⟨e, artin_galois_eq_lem_10008, h_mem_hyp_3708⟩ := polynomial_rings_le_of_mvpoly_poly_lem_152
      have h_log_le_hyp_1098 : μ ∈ B := h_mem_hyp_3708.1.1
      have h_eq_hyp_3334 : |(L.a : ℝ) - e * μ| < μ / 3 := h_mem_hyp_3708.2
      have h_prod_hyp_2 : ∑ i : Fin (r + 1), (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e i j μ : ℝ) ^ 2 ≤
          ∑ e ∈ convexMeasureDef_804 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e i j μ : ℝ) ^ 2 :=
        Finset.single_le_sum (f := fun e => ∑ i : Fin (r + 1), (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e i j μ : ℝ) ^ 2)
          (fun e _ => Finset.sum_nonneg fun i _ => sq_nonneg _) artin_galois_eq_lem_10008
      by_cases hj : j < L.PolynomialRingsNs1632
      · have hb : L.b j μ = 1 := by rw [h_eq_hyp_1402]; exact if_pos ⟨hj, h_log_le_hyp_1098⟩
        have h_step_hyp_47926 : (L.b j μ : ℝ) = 1 := by rw [hb, NNReal.coe_one]
        have h_ne_zero_hyp_1506 : 0 ≤ contDef_50 L.a e μ := by
          unfold contDef_50
          exact le_max_left _ _
        have h_le_hyp_14222 : contDef_50 L.a e μ ≤ μ := by
          unfold contDef_50
          exact max_le hμ0.le (by linarith [abs_nonneg ((L.a : ℝ) - e * μ)])
        have artin_galois_exists_lem_838 : ∑ i : Fin (r + 1), (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e i j μ : ℝ) ^ 2 =
            contDef_50 L.a e μ ^ 2 * ∑ i : Fin (r + 1), rho r i ^ 2 +
              (r + 1) * (3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r / 2)) ^ 2 := by
          simp only [IsConvexMeasureLtPred14, Set.indicator_of_mem h_mem_hyp_3708, if_pos hj]
          exact convex_measure_prop_of_sum_lem_14 r h_ne_zero_hyp_1506 (by nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_14222 hr0,
                                                 mul_le_mul_of_nonneg_right (by linarith : μ ≤ 3 * (L.a : ℝ)) hr0, mul_nonneg ha0.le hc0])
        have hA : 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) =
            3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r / 2) := by
          rw [h_step_hyp_47926, mul_one]
        rw [hA]
        refine convex_measure_le_lem_2062 hg0 h_ne_zero_hyp_1506 (IsSumExistsPred28.trans (max_le_max le_rfl ?_)) h_step_hyp_14068 hRE (by linarith)
        rw [h_step_hyp_47926, mul_one]
        by_cases hee : e' = e
        · subst hee
          unfold contDef_50
          exact le_max_right _ _
        · refine le_trans ?_ h_ne_zero_hyp_1506
          rcases abs_lt.1 h_eq_hyp_3334 with ⟨hc1, norm_le_lem_26⟩
          rcases Nat.lt_or_gt_of_ne hee with h | h
          · have hc : (e' : ℝ) + 1 ≤ e := by exact_mod_cast h
            have := mul_le_mul_of_nonneg_right hc hμ0.le
            linarith [le_abs_self ((L.a : ℝ) - e' * μ)]
          · have hc : (e : ℝ) + 1 ≤ e' := by exact_mod_cast h
            have := mul_le_mul_of_nonneg_right hc hμ0.le
            linarith [neg_le_abs ((L.a : ℝ) - e' * μ)]
      · have hbz : (L.b j μ : ℝ) = 0 := by
          rw [congrFun (L.val_fld_794.2.2.2 j (not_lt.1 hj)) μ, Pi.zero_apply, NNReal.coe_zero]
        have hcz : (L.c j μ : ℝ) = 0 := by
          rw [congrFun (L.val_fld_3512.2.2.2 j (not_lt.1 hj)) μ, Pi.zero_apply, NNReal.coe_zero]
        have h_ne_zero_hyp_1368 : 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) = 0 := by
          rw [hbz, hcz]
          ring
        refine convex_measure_le_lem_2062 hg0 le_rfl (IsSumExistsPred28.trans (max_le_max le_rfl (witt_subspace_eq_zero_lem_174 hbz e' matrix_linear_eq_zero_lem_1192))) h_step_hyp_14068 hRE ?_
        rw [h_ne_zero_hyp_1368]
        linarith
    ·
      have h_prod_mem_hyp_4 : μ ∈ convexMeasureDef_88 (L.a : ℝ) L.lo B := by
        intro hmem
        rcases hmem with h | h
        · exact hhi h
        · obtain ⟨e, he, hm⟩ := Set.mem_iUnion₂.1 h
          exact polynomial_rings_le_of_mvpoly_poly_lem_152 ⟨e, he, hm⟩
      have h_ne_zero_hyp_1368 : 0 ≤ 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) := by positivity
      have h_cont_hyp_248 : ∑ i : Fin (r + 1), (convexMeasureDef_502 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 =
          (r + 1) * (3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2)) ^ 2 := by
        simp only [convexMeasureDef_502, Set.indicator_of_mem h_prod_mem_hyp_4, Real.coe_toNNReal _ h_ne_zero_hyp_1368, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
      have val_fld_2332 : μ - 3 * |(L.a : ℝ) * L.b j μ - e' * μ| ≤ 0 := by
        by_contra hpos
        push_neg at hpos
        by_cases hbz : (L.b j μ : ℝ) = 0
        · exact absurd (witt_subspace_eq_zero_lem_174 hbz e' matrix_linear_eq_zero_lem_1192) (not_le.2 hpos)
        · have h_step_hyp_9938 : L.b j μ ≠ 0 := fun h => hbz (by rw [h, NNReal.coe_zero])
          have h_diff_on_diff_eventually_hyp : j < L.PolynomialRingsNs1632 ∧ μ ∈ B := by
            by_contra hc
            rw [if_neg hc] at h_eq_hyp_1402
            exact h_step_hyp_9938 h_eq_hyp_1402
          have h_le_hyp_7696 : (L.b j μ : ℝ) = 1 := by rw [h_eq_hyp_1402, if_pos h_diff_on_diff_eventually_hyp, NNReal.coe_one]
          have hlo := (L.prop_fld_168 j μ h_step_hyp_9938).1
          rw [h_le_hyp_7696, mul_one] at hpos
          have polynomial_rings_eq_lem_148 : |(L.a : ℝ) - e' * μ| < μ / 3 := by linarith
          have hmem : μ ∈ IsPrimePrimeLtPred6 (L.a : ℝ) B e' := ⟨⟨h_diff_on_diff_eventually_hyp.2, hhi⟩, polynomial_rings_eq_lem_148⟩
          have h_le_hyp_5526 : e' ∈ convexMeasureDef_804 (L.a : ℝ) L.lo := by
            refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor ?_)), matrix_linear_eq_zero_lem_1192⟩
            have h_exp_hyp_66 : (2 : ℝ) ≤ L.lo := L.prop_fld_752
            have he1 : (1 : ℝ) ≤ e' := Nat.one_le_cast.2 matrix_linear_eq_zero_lem_1192.pos
            rcases abs_lt.1 polynomial_rings_eq_lem_148 with ⟨hc1, norm_le_lem_26⟩
            rw [le_div_iff₀ (by linarith)]
            linarith [mul_le_mul_of_nonneg_left hlo.le (by linarith : (0 : ℝ) ≤ e'),
              mul_le_mul_of_nonneg_right he1 hμ0.le]
          exact polynomial_rings_le_of_mvpoly_poly_lem_152 ⟨e', h_le_hyp_5526, hmem⟩
      exact convex_measure_le_lem_2062 hg0 le_rfl (IsSumExistsPred28.trans (max_le_max le_rfl val_fld_2332)) h_step_hyp_14068 hRE (by linarith)

theorem integrable_integral_eq_lem {t : AbsAbsStruct r} (ht : IsConvexMeasureEqPred56 n t) (i : Fin (r + 1)) (j : ℕ) :
    Integrable (fun μ => (t i j μ : ℝ) ^ 2) ((zmodDef_38 p).restrict (matrix_linear_eq_lem_80 p)) := by
  haveI : IsFiniteMeasure (zmodDef_38 p) := AnalyticZeroFree.ConvexMeasureNs60.log_eq_lem_138
  obtain ⟨hm, ⟨C, hC⟩, -, -⟩ := ht i
  refine Integrable.of_bound (((hm j).coe_nnreal_real.pow_const 2).aestronglyMeasurable) ((C : ℝ) ^ 2)
    (Filter.Eventually.of_forall fun μ => ?_)
  have h0 : (0 : ℝ) ≤ t i j μ := NNReal.coe_nonneg _
  have h1 : (t i j μ : ℝ) ≤ C := by exact_mod_cast hC j μ
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith

end ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs1692
