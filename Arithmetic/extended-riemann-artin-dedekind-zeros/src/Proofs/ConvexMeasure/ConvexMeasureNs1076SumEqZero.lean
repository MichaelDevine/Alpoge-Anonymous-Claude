module
public import Proofs.ConvexMeasure.ConvexMeasureNs1488AbsVariant4
public import Proofs.CombinatoricsGraph.ConvexMeasureNs1488AbsNe58
public import Proofs.ConvexMeasure.ConvexMeasureNs1076CombinatoricsGraphEq
public import Proofs.ConvexMeasure.ConvexMeasureNs472MeasurableAbsLe
public import Proofs.ConvexMeasure.ConvexMeasureNs60LogEqPrime

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs1076

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ArtinGaloisNs38 ArtinDedekindLSeries.ConvexMeasureNs1488

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem sum_eq_zero_lem_110 (r : ℕ) : ∑ i : Fin (r + 1), ConvexMeasureNs188.rho r i = 0 := by
  have key : ∀ m : ℕ, (∑ i ∈ Finset.range m, (i : ℝ)) * 2 = m * (m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; push_cast; ring
  have h2 : ∑ i : Fin (r + 1), ((i : ℕ) : ℝ) = ∑ i ∈ Finset.range (r + 1), (i : ℝ) :=
    Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ℝ)) (r + 1)
  unfold ConvexMeasureNs188.rho
  rw [Finset.sum_sub_distrib, h2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 := key (r + 1)
  push_cast at h3 ⊢
  linear_combination (-1 / 2 : ℝ) * h3

theorem abs_le_lem_440 (i : Fin (r + 1)) : |ConvexMeasureNs188.rho r i| ≤ r / 2 := by
  unfold ConvexMeasureNs188.rho
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h1 : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  rw [abs_le]
  constructor <;> linarith

theorem convex_measure_le_of_sum_lem_46 (r : ℕ) : ∑ i : Fin (r + 1), ConvexMeasureNs188.rho r i ^ 2 ≤ (r + 1) * r ^ 2 := by
  have h : ∀ i : Fin (r + 1), ConvexMeasureNs188.rho r i ^ 2 ≤ (r : ℝ) ^ 2 := by
    intro i
    have hi := abs_le_lem_440 i
    have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    rw [abs_le] at hi
    nlinarith [mul_nonneg (sub_nonneg.2 hi.2) (by linarith [hi.1] : (0 : ℝ) ≤ r / 2 + ConvexMeasureNs188.rho r i)]
  calc ∑ i : Fin (r + 1), ConvexMeasureNs188.rho r i ^ 2 ≤ ∑ _i : Fin (r + 1), (r : ℝ) ^ 2 :=
        Finset.sum_le_sum fun i _ => h i
    _ = (r + 1) * r ^ 2 := by simp

theorem convex_measure_prop_of_sum_lem_16 (x A : ℝ) :
    ∑ i : Fin (r + 1), (x * ConvexMeasureNs188.rho r i + A) ^ 2 =
      (r + 1) * A ^ 2 + x ^ 2 * ∑ i : Fin (r + 1), ConvexMeasureNs188.rho r i ^ 2 := by
  have e : ∀ i : Fin (r + 1), (x * ConvexMeasureNs188.rho r i + A) ^ 2 =
      x ^ 2 * ConvexMeasureNs188.rho r i ^ 2 + 2 * x * A * ConvexMeasureNs188.rho r i + A ^ 2 := fun i => by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, sum_eq_zero_lem_110, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem convex_measure_le_lem_3480 (a : ℝ) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : 0 ≤ matrixLinearDef_1192 a b j μ := le_max_left _ _

theorem convex_measure_le_lem_3412 {a : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : matrixLinearDef_1192 a b j μ ≤ 3 * a * b j μ := by
  unfold matrixLinearDef_1192
  have hb : (0 : ℝ) ≤ b j μ := NNReal.coe_nonneg _
  have h1 := min_le_left (a * b j μ) μ
  have h2 := min_le_right (a * b j μ) μ
  have h3 : 0 ≤ a * b j μ := mul_nonneg ha hb
  refine max_le (by positivity) ?_
  nlinarith

theorem convex_measure_le_of_card_zmod_lem_8 (hp : 7 ≤ p) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (a : ℝ≥0)
    (b : ℕ → ℝ → ℝ≥0) (j : ℕ) {μ : ℝ} (hμ : μ ∈ matrix_linear_eq_lem_80 p) (hab : 0.76 * ((a : ℝ) * b j μ) ≤ μ) :
    (AnalyticZeroFree.Cone.zmodZmodDef_270 N (fun _ => a • b) j μ : ℝ) ≤ max 1 (matrixLinearDef_1192 a b j μ) := by
  have hμ' : 1 < μ ∧ μ < (p : ℝ) := by simpa [matrix_linear_eq_lem_80, Set.mem_Ioo] using hμ
  have hμ0 : 0 < μ := by linarith [hμ'.1]
  have hp' : (7 : ℝ) ≤ p := by exact_mod_cast hp
  have matrix_linear_exists_lem_1318 : 0 ≤ (a : ℝ) * b j μ := mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  have ht : (a : ℝ) * b j μ ≤ 2 * μ := by norm_num at hab; linarith
  have hx : (((a • b) j μ / μ.toNNReal : ℝ≥0) : ℝ) = (a : ℝ) * b j μ / μ := by
    rw [NNReal.coe_div, Real.coe_toNNReal _ hμ0.le]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  have h3 : 3 * ((((a • b) j μ / μ.toNNReal : ℝ≥0)) : ℝ) ≤ 2 * p := by
    rw [hx]
    have : (a : ℝ) * b j μ / μ ≤ 2 := by rw [div_le_iff₀ hμ0]; linarith
    linarith
  obtain ⟨e, he, hd⟩ := abs_le_of_card_zmod_lem hp hN h3
  have hg : (AnalyticZeroFree.Cone.zmodZmodDef_270 N (fun _ => a • b) j μ : ℝ) =
      μ * (zmodZmodDef_264 N ((a • b) j μ / μ.toNNReal) : ℝ) := by
    show ((μ.toNNReal * zmodZmodDef_264 N ((a • b) j μ / μ.toNNReal) : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  rw [hg]
  rw [hx] at hd
  have hmul : μ * |(a : ℝ) * b j μ / μ - e| = |(a : ℝ) * b j μ - e * μ| := by
    have h := abs_mul μ ((a : ℝ) * b j μ / μ - e)
    rw [abs_of_pos hμ0] at h
    rw [← h]
    congr 1
    field_simp
  have hle := mul_le_mul_of_nonneg_left hd hμ0.le
  rw [mul_max_of_nonneg _ _ hμ0.le] at hle
  refine hle.trans (max_le ?_ ?_)
  · refine le_max_of_le_left ?_
    rw [mul_one_div, div_le_iff₀ (by linarith)]
    linarith [hμ'.2]
  · have matrix_linear_eq_lem_5150 : μ * (1 - 3 * |(a : ℝ) * b j μ / μ - e|) = μ - 3 * |(a : ℝ) * b j μ - e * μ| := by
      rw [← hmul]; ring
    rw [matrix_linear_eq_lem_5150]
    obtain ⟨k, rfl⟩ := he
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      refine le_max_of_le_right ?_
      unfold matrixLinearDef_1192
      refine le_max_of_le_right ?_
      push_cast
      rcases le_total ((a : ℝ) * b j μ) μ with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]
        linarith
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]
        linarith
    · refine le_max_of_le_left ?_
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have habs : ((2 * k + 1 : ℕ) : ℝ) * μ - (a : ℝ) * b j μ ≤ |(a : ℝ) * b j μ - ((2 * k + 1 : ℕ) : ℝ) * μ| := by
        rw [abs_sub_comm]; exact le_abs_self _
      push_cast at habs ⊢
      nlinarith [mul_le_mul_of_nonneg_right hk' hμ0.le]

theorem convex_measure_prop_of_card_sum_lem (hp : 7 ≤ p) (L : ConvexMeasureStruct52 p n) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3)
    (hhi : ∀ j μ, μ ∉ IsAbsLePred30 L.a → L.b j μ = 0 ∧ L.c j μ = 0) (j : ℕ) {μ : ℝ} (hμ : μ ∈ matrix_linear_eq_lem_80 p) :
    ∑ i : Fin (r + 1), ((AnalyticZeroFree.Cone.zmodZmodDef_270 N (fun _ => L.a • L.b) j μ : ℝ) * ConvexMeasureNs188.rho r i +
        ∑ v ∈ N, (((L.a • L.c) j μ : ℝ) + r * ((L.a • L.b) j μ : ℝ) / 2)) ^ 2 ≤
      ∑ i : Fin (r + 1), (convexMeasureDef_196 r L.a L.b L.c i j μ : ℝ) ^ 2 + ∑ i : Fin (r + 1), ConvexMeasureNs188.rho r i ^ 2 := by
  have hμ' : 1 < μ ∧ μ < (p : ℝ) := by simpa [matrix_linear_eq_lem_80, Set.mem_Ioo] using hμ
  have hμ0 : 0 < μ := by linarith [hμ'.1]
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  have hc0 : (0 : ℝ) ≤ L.c j μ := NNReal.coe_nonneg _
  have h_ne_zero_hyp_44 : (0 : ℝ) ≤ L.b j μ := NNReal.coe_nonneg _
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hS0 : 0 ≤ ∑ i : Fin (r + 1), ConvexMeasureNs188.rho r i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hA : ∑ v ∈ N, (((L.a • L.c) j μ : ℝ) + r * ((L.a • L.b) j μ : ℝ) / 2) =
      3 * L.a * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) := by
    rw [Finset.sum_const, hN, nsmul_eq_mul]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    push_cast
    ring
  rw [hA, convex_measure_prop_of_sum_lem_16]
  have hg0 : (0 : ℝ) ≤ AnalyticZeroFree.Cone.zmodZmodDef_270 N (fun _ => L.a • L.b) j μ := NNReal.coe_nonneg _
  have infPlaceFinPlaceDiscrDef := convex_measure_le_lem_3480 (L.a : ℝ) L.b j μ
  have h_step_hyp_270 := convex_measure_le_lem_3412 ha L.b j μ
  by_cases hh : μ ∈ IsAbsLePred30 (L.a : ℝ)
  · have h_step_hyp_8682 : 0.76 * (L.a : ℝ) ≤ μ := hh
    have hb1 : (L.b j μ : ℝ) ≤ 1 := by exact_mod_cast L.prop_fld_1162 j μ
    have val_fld_2332 := convex_measure_le_of_card_zmod_lem_8 hp hN L.a L.b j hμ (by nlinarith [mul_le_mul_of_nonneg_left hb1 ha])
    have hk : ∀ i : Fin (r + 1), (convexMeasureDef_196 r L.a L.b L.c i j μ : ℝ) =
        matrixLinearDef_1192 L.a L.b j μ * ConvexMeasureNs188.rho r i + 3 * L.a * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) := by
      intro i
      simp only [convexMeasureDef_196, Set.indicator_of_mem hh]
      have hi := abs_le_lem_440 (r := r) i
      rw [abs_le] at hi
      rw [Real.coe_toNNReal]
      · ring
      · nlinarith [mul_nonneg infPlaceFinPlaceDiscrDef (by linarith [hi.1] : (0 : ℝ) ≤ ConvexMeasureNs188.rho r i + r / 2),
          mul_nonneg (sub_nonneg.2 h_step_hyp_270) (by linarith : (0 : ℝ) ≤ r / 2), mul_nonneg ha hc0]
    simp only [hk]
    rw [convex_measure_prop_of_sum_lem_16]
    have hg2 : (AnalyticZeroFree.Cone.zmodZmodDef_270 N (fun _ => L.a • L.b) j μ : ℝ) ^ 2 ≤ matrixLinearDef_1192 L.a L.b j μ ^ 2 + 1 := by
      rcases le_max_iff.1 val_fld_2332 with h1 | h1
      · nlinarith
      · nlinarith [mul_le_mul h1 h1 hg0 (hg0.trans h1)]
    nlinarith [mul_le_mul_of_nonneg_right hg2 hS0]
  · obtain ⟨hb, hc⟩ := hhi j μ hh
    have val_fld_2332 := convex_measure_le_of_card_zmod_lem_8 hp hN L.a L.b j hμ (by rw [hb]; simp; linarith)
    have h_le_hyp_6738 : matrixLinearDef_1192 L.a L.b j μ = 0 := le_antisymm (by rw [hb] at h_step_hyp_270; simpa using h_step_hyp_270) infPlaceFinPlaceDiscrDef
    rw [h_le_hyp_6738] at val_fld_2332
    have hg1 : (AnalyticZeroFree.Cone.zmodZmodDef_270 N (fun _ => L.a • L.b) j μ : ℝ) ≤ 1 := by
      simpa using val_fld_2332
    have hG : 0 ≤ ∑ i : Fin (r + 1), (convexMeasureDef_196 r L.a L.b L.c i j μ : ℝ) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [hb, hc]
    simp only [NNReal.coe_zero, mul_zero, zero_div, add_zero, ne_eq]
    nlinarith [mul_le_mul_of_nonneg_right (show (AnalyticZeroFree.Cone.zmodZmodDef_270 N (fun _ => L.a • L.b) j μ : ℝ) ^ 2 ≤ 1 by nlinarith) hS0]

theorem sum_le_of_card_zmod_lem (hp : 7 ≤ p) (L : ConvexMeasureStruct52 p n) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3)
    (hhi : ∀ j μ, μ ∉ IsAbsLePred30 L.a → L.b j μ = 0 ∧ L.c j μ = 0) :
    ∑ j ∈ Finset.range n, primeZmodDef_44 p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j ≤
      primeSumPrimeDef p n (convexMeasureDef_196 r L.a L.b L.c) (convexMeasureDef_196 r L.a L.b L.c) + core_arithmetic_le_lem_5138 p r n := by
  haveI : IsFiniteMeasure (zmodDef_38 p) := AnalyticZeroFree.ConvexMeasureNs60.log_eq_lem_138
  have h_step_hyp_47430 : MeasurableSet (matrix_linear_eq_lem_80 p) := by unfold matrix_linear_eq_lem_80; exact measurableSet_Ioo
  have hS0 : 0 ≤ ∑ i : Fin (r + 1), ConvexMeasureNs188.rho r i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h_le_hyp_13786 := convex_measure_le_of_sum_lem_46 r
  have diff_on_diff_exists_lem_8 : (zmodDef_38 p).real (matrix_linear_eq_lem_80 p) ≤ Real.log p := by
    rw [← AnalyticZeroFree.ConvexMeasureNs60.log_eq_lem_228]
    exact measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
  have h_log_le_hyp_998 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have h_eq_hyp_5812 := convex_measure_eq_lem_4230 (r := r) L
  have hint : ∀ (i : Fin (r + 1)) (j : ℕ),
      Integrable (fun μ => (convexMeasureDef_196 r L.a L.b L.c i j μ : ℝ) ^ 2) ((zmodDef_38 p).restrict (matrix_linear_eq_lem_80 p)) := by
    intro i j
    obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := h_eq_hyp_5812 i
    refine Integrable.mono' (integrable_const ((B : ℝ) ^ 2))
      (((hm j).coe_nnreal_real.pow_const 2).aestronglyMeasurable) (Filter.Eventually.of_forall fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (NNReal.coe_nonneg _) (NNReal.coe_le_coe.2 (hB j μ)) 2
  have h_sum_le_hyp_118 : ∀ j : ℕ, Integrable (fun μ => ∑ i : Fin (r + 1), (convexMeasureDef_196 r L.a L.b L.c i j μ : ℝ) ^ 2)
      ((zmodDef_38 p).restrict (matrix_linear_eq_lem_80 p)) := fun j => integrable_finset_sum _ fun i _ => hint i j
  have h_step_hyp_9926 : primeSumPrimeDef p n (convexMeasureDef_196 r L.a L.b L.c) (convexMeasureDef_196 r L.a L.b L.c) = ∑ j ∈ Finset.range n,
      ∫ μ in matrix_linear_eq_lem_80 p, ∑ i : Fin (r + 1), (convexMeasureDef_196 r L.a L.b L.c i j μ : ℝ) ^ 2 ∂zmodDef_38 p := by
    unfold primeSumPrimeDef AnalyticZeroFree.Cone.matrixMatrixDef_4
    simp only [AnalyticZeroFree.Cone.ConvexMeasureNs472.integral_exists_lem]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finset_sum _ fun i _ => hint i j]
  have h_sum_hyp_8 : core_arithmetic_le_lem_5138 p r n = ∑ j ∈ Finset.range n, ((r : ℝ) + 1) * r ^ 2 * Real.log p := by
    simp only [core_arithmetic_le_lem_5138, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [h_step_hyp_9926, h_sum_hyp_8, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold primeZmodDef_44
  have h_sum_hyp_258 : (zmodDef_38 p).real (matrix_linear_eq_lem_80 p) * ∑ i : Fin (r + 1), ConvexMeasureNs188.rho r i ^ 2 ≤
      ((r : ℝ) + 1) * r ^ 2 * Real.log p := by
    have := mul_le_mul diff_on_diff_exists_lem_8 h_le_hyp_13786 hS0 h_log_le_hyp_998
    linarith
  calc _ ≤ ∫ μ in matrix_linear_eq_lem_80 p, (∑ i : Fin (r + 1), (convexMeasureDef_196 r L.a L.b L.c i j μ : ℝ) ^ 2 +
          ∑ i : Fin (r + 1), ConvexMeasureNs188.rho r i ^ 2) ∂zmodDef_38 p := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => ?_)
          ((h_sum_le_hyp_118 j).add (integrable_const _)) ?_
        · exact Finset.sum_nonneg fun i _ => sq_nonneg _
        · exact ae_restrict_of_forall_mem h_step_hyp_47430 fun μ hμ => convex_measure_prop_of_card_sum_lem hp L hN hhi j hμ
    _ = ∫ μ in matrix_linear_eq_lem_80 p, ∑ i : Fin (r + 1), (convexMeasureDef_196 r L.a L.b L.c i j μ : ℝ) ^ 2 ∂zmodDef_38 p +
          (zmodDef_38 p).real (matrix_linear_eq_lem_80 p) * ∑ i : Fin (r + 1), ConvexMeasureNs188.rho r i ^ 2 := by
        rw [integral_add (h_sum_le_hyp_118 j) (integrable_const _), setIntegral_const, smul_eq_mul]
    _ ≤ _ := by linarith

end ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs1076
