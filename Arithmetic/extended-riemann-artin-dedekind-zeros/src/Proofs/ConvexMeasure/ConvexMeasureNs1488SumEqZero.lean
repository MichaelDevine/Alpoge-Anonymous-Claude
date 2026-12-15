module

public import Proofs.ConvexMeasure.ConvexMeasureNs1488ConvexMeasure38
public import Proofs.ConvexMeasure.ConvexMeasureNs472MeasurableAbsLe
public import Proofs.ConvexMeasure.ConvexMeasureNs60LogEqPrime

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1488

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ArtinGaloisNs38

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

namespace ConvexMeasureNs1306

theorem sum_eq_zero_lem_194 (r : ℕ) : ∑ i : Fin (r + 1), ConvexMeasureNs188.rho r i = 0 := by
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

theorem abs_le_lem_704 {r : ℕ} (i : Fin (r + 1)) : |ConvexMeasureNs188.rho r i| ≤ r / 2 := by
  unfold ConvexMeasureNs188.rho
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h1 : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  rw [abs_le]
  constructor <;> linarith


theorem integral_eq_lem_380 (f g : ℝ → ℝ≥0) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g) = ∫ μ in matrix_linear_eq_lem_80 p, (f μ : ℝ) * g μ ∂zmodDef_38 p := by
  unfold primeIntegralPrimeDef AnalyticZeroFree.core_arithmetic_prop_lem_2
  rw [← integral_indicator AnalyticZeroFree.Cone.ConvexMeasureNs472.measurable_abs_le_lem]
  congr 1
  funext μ
  by_cases h : μ ∈ matrix_linear_eq_lem_80 p
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

theorem exp_norm_le_lem_48 {ι : Type} (s : Finset ι) (ρ : ι → ℝ) (hρ : ∑ i ∈ s, ρ i = 0) {A a g M D : ℝ} (hg : 0 ≤ g)
    (h_le_hyp_15442 : g = 0 ∨ g ≤ 2 * M - 3 * a - D) :
    ∑ i ∈ s, (A + g * ρ i) ^ 2 ≤
      ∑ i ∈ s, (A + g * ρ i) * (A - 3 * a * ρ i + 2 * ρ i * M) - D * ∑ i ∈ s, ρ i * (A + g * ρ i) := by
  have hS : 0 ≤ ∑ i ∈ s, ρ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have key : ∑ i ∈ s, (A + g * ρ i) * (A - 3 * a * ρ i + 2 * ρ i * M) - D * ∑ i ∈ s, ρ i * (A + g * ρ i) -
      ∑ i ∈ s, (A + g * ρ i) ^ 2 = (2 * M - 3 * a - D - g) * (A * ∑ i ∈ s, ρ i + g * ∑ i ∈ s, ρ i ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hρ, mul_zero, zero_add] at key
  rcases h_le_hyp_15442 with h0 | hle
  · subst h0
    simp only [zero_mul, add_zero] at key ⊢
    nlinarith [key]
  · have : 0 ≤ (2 * M - 3 * a - D - g) * (g * ∑ i ∈ s, ρ i ^ 2) :=
      mul_nonneg (by linarith) (mul_nonneg hg hS)
    linarith

theorem sum_mem_lem_536 {ι κ : Type} (N : Finset κ) (s : Finset ι) (Y IsPolynomialRingsExistsPred146 : κ → ι → ℝ) (K : ι → ℝ) :
    ∑ v ∈ N, (∑ i ∈ s, Y v i * K i + ∑ i ∈ s, IsPolynomialRingsExistsPred146 v i * K i) = ∑ i ∈ s, K i * ∑ v ∈ N, (Y v i + IsPolynomialRingsExistsPred146 v i) := by
  calc ∑ v ∈ N, (∑ i ∈ s, Y v i * K i + ∑ i ∈ s, IsPolynomialRingsExistsPred146 v i * K i)
      = ∑ v ∈ N, ∑ i ∈ s, (Y v i + IsPolynomialRingsExistsPred146 v i) * K i := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = ∑ i ∈ s, ∑ v ∈ N, (Y v i + IsPolynomialRingsExistsPred146 v i) * K i := Finset.sum_comm
    _ = ∑ i ∈ s, K i * ∑ v ∈ N, (Y v i + IsPolynomialRingsExistsPred146 v i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        ring

theorem convex_measure_le_lem_3992 {a μ : ℝ} (ha : 0 ≤ a) (hμ : 0 ≤ μ) (e c : ℕ) :
    min a (e * μ) - c * μ ≤ min a (((e - c : ℕ) : ℝ) * μ) := by
  rcases le_total c e with hce | hce
  · rw [Nat.cast_sub hce]
    rcases le_total a ((e - c) * μ) with h | h
    · rw [min_eq_left h]
      have := min_le_left a (e * μ)
      have : 0 ≤ (c : ℝ) * μ := mul_nonneg (Nat.cast_nonneg _) hμ
      linarith
    · rw [min_eq_right h]
      have := min_le_right a (e * μ)
      nlinarith
  · rw [Nat.sub_eq_zero_of_le hce, Nat.cast_zero, zero_mul, min_eq_right ha]
    have h1 := min_le_right a (e * μ)
    have h2 : (e : ℝ) * μ ≤ c * μ := mul_le_mul_of_nonneg_right (by exact_mod_cast hce) hμ
    linarith

theorem sum_le_of_card_lem_4 (L : ConvexMeasureStruct52 p n) {B : Set ℝ} (hB : IsMeasurableZmodLtPred L B) {r : ℕ} {e : ℕ} (he : Odd e)
    (N : Finset (OnePoint (ZMod p))) (hN : N.card = 3) (c : OnePoint (ZMod p) → ℕ) (δ : ℕ)
    (h_le_hyp_2496 : ∑ v ∈ N, c v + δ ≤ (3 * e - 1) / 2) (j : ℕ) {μ : ℝ} (hμ : μ ∈ matrix_linear_eq_lem_80 p) :
    ∑ i : Fin (r + 1), (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e i j μ : ℝ) ^ 2 ≤
      ∑ v ∈ N, (∑ i : Fin (r + 1), (sqrtDef_16 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b i j μ : ℝ) *
            (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e i j μ : ℝ) +
          ∑ i : Fin (r + 1), (IsPrimeLePred88 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b L.c (Fin.rev i) j μ : ℝ) *
            (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e i j μ : ℝ)) -
        δ * ∑ i : Fin (r + 1), 2 * rho r i * ((IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e i j μ : ℝ) * μ) := by
  have hμ1 : 1 < μ := by
    have : μ ∈ Set.Ioo (1 : ℝ) p := hμ
    exact this.1
  have hμ0 : 0 < μ := by linarith
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  by_cases hU : μ ∈ IsPrimePrimeLtPred6 L.a B e ∧ j < L.PolynomialRingsNs1632
  · obtain ⟨h_eq_hyp_5566, hj⟩ := hU
    have h_step_hyp_6948 : μ ∈ B := h_eq_hyp_5566.1.1
    have h_step_hyp_26092 : μ ∉ IsAbsLePred30 L.a := h_eq_hyp_5566.1.2
    have h_mem_hyp_2146 : |(L.a : ℝ) - e * μ| < μ / 3 := h_eq_hyp_5566.2
    have h_step_hyp_23764 : μ < 0.76 * L.a := by
      have : ¬ (0.76 * (L.a : ℝ) ≤ μ) := h_step_hyp_26092
      linarith
    have hb : (L.b j μ : ℝ) = 1 := by
      rw [hB.2 j μ h_step_hyp_26092, if_pos ⟨hj, h_step_hyp_6948⟩]
      rfl
    set A : ℝ := 3 * L.a * ((L.c j μ : ℝ) + r / 2) with h_step_hyp_43928
    set g : ℝ := contDef_50 L.a e μ with h_step_hyp_54438
    have hg0 : 0 ≤ g := le_max_left _ _
    have h_le_hyp_4682 : g ≤ μ := by
      refine max_le hμ0.le ?_
      have := abs_nonneg ((L.a : ℝ) - e * μ)
      linarith
    have hc0 : (0 : ℝ) ≤ L.c j μ := NNReal.coe_nonneg _
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have artin_galois_exists_lem_838 : ∀ i : Fin (r + 1), (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e i j μ : ℝ) = A + g * rho r i := by
      intro i
      simp only [IsConvexMeasureLtPred14, Set.indicator_of_mem h_eq_hyp_5566, if_pos hj]
      rw [Real.coe_toNNReal]
      have hi := (abs_le.1 (abs_le_lem_704 (r := r) i))
      have h1 : -(g * (r / 2)) ≤ g * rho r i := by nlinarith
      have h2 : g * (r / 2) ≤ L.a * (r / 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h3 : (0 : ℝ) ≤ 3 * L.a * L.c j μ := by positivity
      nlinarith
    have hm : ∀ v, (convexMeasureDef_38 L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) μ : ℝ) = min (L.a : ℝ) (((e - c v : ℕ) : ℝ) * μ) := by
      intro v
      simp only [convexMeasureDef_38, Set.indicator_of_mem h_eq_hyp_5566]
      rw [Real.coe_toNNReal]
      exact le_min ha (mul_nonneg (Nat.cast_nonneg _) hμ0.le)
    have h_step_hyp_34698 : ∀ v, convexMeasureDef_38 L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) μ ≤ L.a := by
      intro v
      rw [← NNReal.coe_le_coe, hm v]
      exact min_le_left _ _
    set m : OnePoint (ZMod p) → ℝ := fun v => min (L.a : ℝ) (((e - c v : ℕ) : ℝ) * μ) with h_step_hyp_25718
    have hy : ∀ v (i : Fin (r + 1)), (sqrtDef_16 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b i j μ : ℝ) = (r - i : ℝ) * m v := by
      intro v i
      simp only [sqrtDef_16, NNReal.coe_mul, NNReal.coe_natCast, hm v, hb, mul_one]
      rw [Nat.cast_sub (Nat.lt_succ_iff.1 i.2)]
    have hy0 : ∀ v (i : Fin (r + 1)), (IsPrimeLePred88 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b L.c (Fin.rev i) j μ : ℝ) =
        (i : ℝ) * (L.a - m v) + L.a * L.c j μ := by
      intro v i
      simp only [IsPrimeLePred88, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_sub (h_step_hyp_34698 v), hm v, hb,
        mul_one, Fin.val_rev]
      have : r - (r + 1 - ((i : ℕ) + 1)) = (i : ℕ) := by have := i.2; omega
      rw [this]
    have h_step_hyp_31774 : ∀ i : Fin (r + 1), ∑ v ∈ N, ((sqrtDef_16 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b i j μ : ℝ) +
        (IsPrimeLePred88 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b L.c (Fin.rev i) j μ : ℝ)) =
          A - 3 * L.a * rho r i + 2 * rho r i * ∑ v ∈ N, m v := by
      intro i
      simp only [hy, hy0]
      have e1 : ∀ v ∈ N, (r - i : ℝ) * m v + ((i : ℝ) * (L.a - m v) + L.a * L.c j μ) =
          (r - 2 * i : ℝ) * m v + ((i : ℝ) * L.a + L.a * L.c j μ) := fun v _ => by ring
      rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hN, nsmul_eq_mul]
      simp only [h_step_hyp_43928, ConvexMeasureNs188.rho]
      push_cast
      ring
    rw [sum_mem_lem_536]
    simp only [h_step_hyp_31774, artin_galois_exists_lem_838]
    have hδ : (δ : ℝ) * ∑ i : Fin (r + 1), 2 * rho r i * ((A + g * rho r i) * μ) =
        (2 * δ * μ) * ∑ i : Fin (r + 1), rho r i * (A + g * rho r i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hδ]
    have hρ : ∑ i : Fin (r + 1), rho r i = 0 := sum_eq_zero_lem_194 r
    have hsq : ∀ i : Fin (r + 1), (A + g * rho r i) * (A - 3 * L.a * rho r i + 2 * rho r i * ∑ v ∈ N, m v) =
        (A + g * rho r i) * (A - 3 * L.a * rho r i + 2 * rho r i * ∑ v ∈ N, m v) := fun i => rfl
    refine ConvexMeasureNs1306.exp_norm_le_lem_48 Finset.univ (rho r) hρ hg0 ?_
    by_cases hpos : μ - 3 * |(L.a : ℝ) - e * μ| ≤ 0
    · left
      exact max_eq_left hpos
    · right
      push_neg at hpos
      have h_norm_hyp_92 : g = μ - 3 * |(L.a : ℝ) - e * μ| := max_eq_right hpos.le
      have hM : 3 * min (L.a : ℝ) (e * μ) - μ * ∑ v ∈ N, (c v : ℝ) ≤ ∑ v ∈ N, m v := by
        have h1 : ∑ v ∈ N, (min (L.a : ℝ) (e * μ) - c v * μ) ≤ ∑ v ∈ N, m v :=
          Finset.sum_le_sum fun v _ => convex_measure_le_lem_3992 ha hμ0.le e (c v)
        rw [Finset.sum_sub_distrib, Finset.sum_const, hN, nsmul_eq_mul, ← Finset.sum_mul] at h1
        push_cast at h1
        linarith
      have h_step_hyp_29828 : 2 * ((∑ v ∈ N, (c v : ℝ)) + δ) ≤ 3 * e - 1 := by
        have h1 : 2 * (∑ v ∈ N, c v + δ) ≤ 3 * e - 1 :=
          le_trans (Nat.mul_le_mul_left 2 h_le_hyp_2496) (Nat.mul_div_le (3 * e - 1) 2)
        have he1 : 1 ≤ 3 * e := by obtain ⟨k, hk⟩ := he; omega
        have h2 : ((2 * (∑ v ∈ N, c v + δ) : ℕ) : ℝ) ≤ ((3 * e - 1 : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast [Nat.cast_sub he1] at h2
        linarith
      have artin_galois_exists_of_submodule_matrix_lem : 2 * min (L.a : ℝ) (e * μ) = L.a + e * μ - |(L.a : ℝ) - e * μ| := by
        rcases le_total (L.a : ℝ) (e * μ) with h | h
        · rw [min_eq_left h, abs_of_nonpos (by linarith)]
          ring
        · rw [min_eq_right h, abs_of_nonneg (by linarith)]
          ring
      nlinarith
  · have hz : ∀ i : Fin (r + 1), (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e i j μ : ℝ) = 0 := by
      intro i
      simp only [IsConvexMeasureLtPred14]
      by_cases h1 : μ ∈ IsPrimePrimeLtPred6 L.a B e
      · rw [Set.indicator_of_mem h1, if_neg (fun hj => hU ⟨h1, hj⟩)]
        rfl
      · rw [Set.indicator_of_notMem h1]
        rfl
    simp [hz]

theorem integrable_eq_of_measurable_lem_28 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {MatrixLinearNs730 MatrixLinearNs774 : ℝ}
    (hCf : ∀ μ ∈ matrix_linear_eq_lem_80 p, (f μ : ℝ) ≤ MatrixLinearNs730) (h_mem_hyp_1704 : ∀ μ ∈ matrix_linear_eq_lem_80 p, (g μ : ℝ) ≤ MatrixLinearNs774) :
    Integrable (fun μ => (f μ : ℝ) * g μ) ((zmodDef_38 p).restrict (matrix_linear_eq_lem_80 p)) :=
  AnalyticZeroFree.Cone.ConvexMeasureNs472.integrable_eq_lem_52 (hf.coe_nnreal_real.mul hg.coe_nnreal_real) (MatrixLinearNs730 * MatrixLinearNs774)
    fun μ hμ => by
      rw [abs_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]
      exact mul_le_mul (hCf μ hμ) (h_mem_hyp_1704 μ hμ) (NNReal.coe_nonneg _) (le_trans (NNReal.coe_nonneg _) (hCf μ hμ))

theorem convex_measure_prop_of_measurable_sum_lem_4 {r : ℕ} (a b : AbsAbsStruct r) (ha : ∀ i j, Measurable (a i j)) (hb : ∀ i j, Measurable (b i j))
    (h_mem_hyp_3354 : ∀ i j, ∃ C : ℝ, ∀ μ ∈ matrix_linear_eq_lem_80 p, (a i j μ : ℝ) ≤ C) (h_step_hyp_9860 : ∀ i j, ∃ C : ℝ, ∀ μ ∈ matrix_linear_eq_lem_80 p, (b i j μ : ℝ) ≤ C) :
    primeSumPrimeDef p n a b = ∑ j ∈ Finset.range n, ∫ μ in matrix_linear_eq_lem_80 p, ∑ i : Fin (r + 1), (a i j μ : ℝ) * b i j μ ∂zmodDef_38 p := by
  unfold primeSumPrimeDef AnalyticZeroFree.Cone.matrixMatrixDef_4
  simp only [integral_eq_lem_380]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finset_sum _ fun i _ => ?_]
  obtain ⟨IsMatrixLinearExistsPred476, h_eq_hyp_5986⟩ := h_mem_hyp_3354 i j
  obtain ⟨Cb, h_le_hyp_11296⟩ := h_step_hyp_9860 i j
  exact integrable_eq_of_measurable_lem_28 (ha i j) (hb i j) h_eq_hyp_5986 h_le_hyp_11296

theorem measurable_eq_lem_116 {a : ℝ} {B : Set ℝ} (hB : MeasurableSet B) (e : ℕ) : MeasurableSet (IsPrimePrimeLtPred6 a B e) := by
  unfold IsPrimePrimeLtPred6 IsAbsLePred30
  refine (hB.diff (measurableSet_le measurable_const measurable_id)).inter ?_
  exact measurableSet_lt (by fun_prop) (by fun_prop)

theorem measurable_prop_lem_22 (L : ConvexMeasureStruct52 p n) {B : Set ℝ} (hB : MeasurableSet B) (r e : ℕ) (i : Fin (r + 1)) (j : ℕ) :
    Measurable (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e i j) := by
  have hc := L.val_fld_3512.1 j
  unfold IsConvexMeasureLtPred14
  refine Measurable.indicator ?_ (measurable_eq_lem_116 hB e)
  by_cases hj : j < L.PolynomialRingsNs1632
  · simp only [if_pos hj]
    unfold contDef_50
    fun_prop
  · simp only [if_neg hj]
    exact measurable_const

theorem convex_measure_le_lem_770 (L : ConvexMeasureStruct52 p n) {B : Set ℝ} (r e : ℕ) (i : Fin (r + 1)) (j : ℕ) :
    ∃ C : ℝ, ∀ μ ∈ matrix_linear_eq_lem_80 p, (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e i j μ : ℝ) ≤ C := by
  obtain ⟨-, ⟨MatrixLinearNs2072, hBc⟩, -, -⟩ := L.val_fld_3512
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  refine ⟨3 * L.a * (MatrixLinearNs2072 + r / 2) + p * (r / 2), fun μ hμ => ?_⟩
  have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := hμ
  have hr : (0 : ℝ) ≤ r / 2 := by positivity
  have hB0 : (0 : ℝ) ≤ MatrixLinearNs2072 := NNReal.coe_nonneg _
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have val_fld_5594 : 0 ≤ 3 * (L.a : ℝ) * (MatrixLinearNs2072 + r / 2) + p * (r / 2) := by positivity
  unfold IsConvexMeasureLtPred14
  by_cases hU : μ ∈ IsPrimePrimeLtPred6 L.a B e
  · rw [Set.indicator_of_mem hU]
    by_cases hj : j < L.PolynomialRingsNs1632
    · rw [if_pos hj, Real.coe_toNNReal']
      refine max_le ?_ val_fld_5594
      have hc : (L.c j μ : ℝ) ≤ MatrixLinearNs2072 := by exact_mod_cast hBc j μ
      have hg0 : 0 ≤ contDef_50 L.a e μ := le_max_left _ _
      have h_le_hyp_4682 : contDef_50 L.a e μ ≤ p := by
        refine max_le hp0 ?_
        have := abs_nonneg ((L.a : ℝ) - e * μ)
        linarith [hμ'.2]
      have hρ := (abs_le.1 (abs_le_lem_704 (r := r) i)).2
      have h1 : contDef_50 L.a e μ * rho r i ≤ p * (r / 2) := by
        calc contDef_50 L.a e μ * rho r i ≤ contDef_50 L.a e μ * (r / 2) := mul_le_mul_of_nonneg_left hρ hg0
          _ ≤ p * (r / 2) := mul_le_mul_of_nonneg_right h_le_hyp_4682 hr
      have h2 : 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r / 2) ≤ 3 * L.a * (MatrixLinearNs2072 + r / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    · rw [if_neg hj]
      exact val_fld_5594
  · rw [Set.indicator_of_notMem hU]
    exact val_fld_5594

end ConvexMeasureNs1306

end ArtinDedekindLSeries.ConvexMeasureNs1488
