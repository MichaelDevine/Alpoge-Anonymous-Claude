module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure92
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureShapes

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem convex_measure_eq_lem_4238 (γ : ℝ → ℝ) {e : ℝ} (he : 0 ≤ e) :
    card_exists_lem_2 γ e 1 = convexMeasureDef_644 fun μ => (max (max (γ μ) 0 / 2 - e) 0 / 2).toNNReal := by
  have hz : max (-e) 0 = 0 := max_eq_right (neg_nonpos.mpr he)
  funext i μ
  rcases i with _ | i
  · simp [card_exists_lem_2, convexMeasureDef_644, CoreArithmeticNs3406.card_exists_lem_2, CoreArithmeticNs3406.matrixLinearDef_20, CoreArithmeticNs3406.convexMeasureDef_308, CoreArithmeticNs3406.convexMeasureDef_146, CoreArithmeticNs3406.IsCoreArithmeticIffPred82, hz]
  · simp [card_exists_lem_2, convexMeasureDef_644, CoreArithmeticNs3406.card_exists_lem_2, CoreArithmeticNs3406.matrixLinearDef_20, CoreArithmeticNs3406.convexMeasureDef_308, CoreArithmeticNs3406.convexMeasureDef_146, CoreArithmeticNs3406.IsCoreArithmeticIffPred82, hz]

theorem convex_measure_le_lem_2616 {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (val_fld_4140 : 0 < lam) (μ : ℝ) :
    convexMeasureDef_92 k lam μ ≤ 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have e1 : μ * k / lam = μ / lam * k := by ring
  have e2 : 2 * μ / lam = 2 * (μ / lam) := by ring
  unfold convexMeasureDef_92
  rw [e1, e2]
  rcases le_or_gt 0 μ with hμ | hμ
  · have := min_le_left 1 (μ / lam * k)
    have : 0 ≤ μ / lam := div_nonneg hμ val_fld_4140.le
    linarith
  · have := min_le_right 1 (μ / lam * k)
    have ht : μ / lam < 0 := div_neg_of_neg_of_pos hμ val_fld_4140
    nlinarith

theorem convex_measure_le_lem_3836 {k : ℕ} (hk : (16 : ℝ) ≤ k) {l μ : ℝ} (hl : 0 < l)
    (hμ : μ ∈ Set.Icc (l / 2) (2 * l)) : 1 / 2 ≤ convexMeasureDef_92 k (8 * l) μ := by
  obtain ⟨h1, h2⟩ := hμ
  have artin_galois_exists_of_submodule_matrix_lem : min 1 (μ * k / (8 * l)) = 1 := by
    apply min_eq_left
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hk (by linarith : (0 : ℝ) ≤ μ)]
  unfold convexMeasureDef_92
  rw [artin_galois_exists_of_submodule_matrix_lem]
  have : 2 * μ / (8 * l) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

theorem convex_measure_eq_of_measurable_log_lem {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {g : ℝ → ℝ≥0} (hg : Measurable g) {M : ℝ}
    (hM : 0 ≤ M) (h_le_hyp_15442 : ∀ μ, (g μ : ℝ) ≤ M) (val_fld_1746 : M ≤ S) (hn : 1 ≤ n) (hS : 1 ≤ S)
    (hP : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    ConvexMeasureShapesNs ω S n (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 g) := by
  unfold ConvexMeasureShapesNs ConvexMeasureNs1910
  refine ⟨fun P _ => ⟨fun _ => ⟨fun m => ?_, ⟨⟨M, hM⟩, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    fun _ m μ => ?_⟩, by simpa using hS, hP⟩
  · simp only [convexMeasureDef_644]
    split_ifs
    · exact hg
    · exact measurable_const
  · simp only [convexMeasureDef_644]
    split_ifs
    · exact NNReal.coe_le_coe.mp (h_le_hyp_15442 μ)
    · exact zero_le
  · simp [convexMeasureDef_644]
  · have : m ≠ 0 := by omega
    simp [convexMeasureDef_644, this]
  · simp only [convexMeasureDef_644]
    split_ifs
    · exact (h_le_hyp_15442 μ).trans val_fld_1746
    · simp only [Pi.zero_apply, NNReal.coe_zero]
      linarith

theorem measurable_le_lem_12 {k : ℕ} (hk : (16 : ℝ) ≤ k) {l : ℝ} (hl : 0 < l) :
    Measurable (fun μ => (max (max (convexMeasureDef_92 k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal) ∧
    (∀ μ, ((max (max (convexMeasureDef_92 k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal : ℝ) ≤ 1 / 4) ∧
    ∀ μ ∈ Set.Icc (l / 2) (2 * l),
      (1 : ℝ) / 16 ≤ ((max (max (convexMeasureDef_92 k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal : ℝ) := by
  have schemes_curves_mem_lem_272 : 1 ≤ k := by exact_mod_cast (by linarith : (1 : ℝ) ≤ k)
  have h_step_hyp_26646 : Measurable (convexMeasureDef_92 k (8 * l)) := by
    unfold convexMeasureDef_92
    fun_prop
  have hgr : ∀ μ, ((max (max (convexMeasureDef_92 k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal : ℝ) =
      max (max (convexMeasureDef_92 k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2 := fun μ =>
    Real.coe_toNNReal _ (div_nonneg (le_max_right _ _) (by norm_num))
  refine ⟨by fun_prop, fun μ => ?_, fun μ hμ => ?_⟩
  · rw [hgr]
    have h1 := convex_measure_le_lem_2616 schemes_curves_mem_lem_272 (by linarith : (0 : ℝ) < 8 * l) μ
    have h2 : max (convexMeasureDef_92 k (8 * l) μ) 0 ≤ 1 := max_le h1 zero_le_one
    have h3 : max (max (convexMeasureDef_92 k (8 * l) μ) 0 / 2 - 1 / 8) 0 ≤ 3 / 8 :=
      max_le (by linarith) (by norm_num)
    linarith
  · rw [hgr]
    have h1 := convex_measure_le_lem_3836 hk hl hμ
    have h2 : 1 / 2 ≤ max (convexMeasureDef_92 k (8 * l) μ) 0 := le_max_of_le_left h1
    have h3 : 1 / 8 ≤ max (max (convexMeasureDef_92 k (8 * l) μ) 0 / 2 - 1 / 8) 0 :=
      le_max_of_le_left (by linarith)
    linarith

theorem convex_measure_le_lem_2704 {S l : ℝ} (c : ℕ) (hS : 100 ≤ S) (hl : S ^ (c * c + 4 * c + 40) ≤ l) :
    ∃ k : ℕ, (16 : ℝ) ≤ k ∧ S ^ c ≤ k ∧ ((k : ℝ) * S) ^ c ≤ 8 * l / k := by
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have deriv_coeff_nat_deg_le_lem_6 : ∀ m ≤ c * c + 4 * c + 40, S ^ m ≤ l := fun m hm => (pow_le_pow_right₀ hS1 hm).trans hl
  have h_step_hyp_18126 : S ≤ l := by simpa using deriv_coeff_nat_deg_le_lem_6 1 (by omega)
  refine ⟨⌈S ^ (c + 1)⌉₊, ?_⟩
  have h_le_hyp_7852 : S ≤ S ^ (c + 1) := le_self_pow₀ hS1 (by omega)
  have h_step_hyp_19120 : S ^ (c + 1) ≤ (⌈S ^ (c + 1)⌉₊ : ℝ) := Nat.le_ceil _
  have core_arithmetic_eq_lem_1694 : (⌈S ^ (c + 1)⌉₊ : ℝ) ≤ S ^ (c + 2) := by
    have := Nat.ceil_lt_add_one (pow_nonneg hS0 (c + 1))
    have e : S ^ (c + 2) = S ^ (c + 1) * S := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hS (pow_nonneg hS0 (c + 1)), one_le_pow₀ (n := c + 1) hS1]
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < ⌈S ^ (c + 1)⌉₊ := by linarith
  refine ⟨by linarith, (pow_le_pow_right₀ hS1 (by omega : c ≤ c + 1)).trans h_step_hyp_19120, ?_⟩
  rw [le_div_iff₀ core_arithmetic_exists_lem_758]
  have h1 : (⌈S ^ (c + 1)⌉₊ : ℝ) * S ≤ S ^ (c + 3) := by
    have e : S ^ (c + 3) = S ^ (c + 2) * S := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_1694 hS0
  have h2 : ((⌈S ^ (c + 1)⌉₊ : ℝ) * S) ^ c ≤ S ^ ((c + 3) * c) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (mul_nonneg core_arithmetic_exists_lem_758.le hS0) h1 c
  have h3 := mul_le_mul h2 core_arithmetic_eq_lem_1694 core_arithmetic_exists_lem_758.le (pow_nonneg hS0 _)
  have h4 : S ^ ((c + 3) * c) * S ^ (c + 2) ≤ l := by
    rw [← pow_add]
    exact deriv_coeff_nat_deg_le_lem_6 _ (by nlinarith)
  linarith

theorem convex_measure_le_lem_3328 {S G L l : ℝ} (c : ℕ) (hS : 40000 ≤ S) (hL2 : 2 ≤ L) (h_finrank_le_hyp_28 : 100 * L ≤ S)
    (hl : S ^ (c * c + 4 * c + 40) ≤ l) (h_lt_hyp_74 : l ^ 4 ≤ G) :
    12800 * (l * L ^ (c + 1)) + 4 * S ^ 30 ≤ G ∧
      12800 * (l * L ^ (c + 1)) + 4 * S ^ 30 ≤ l * L ^ (c * c + 4 * c + 40) := by
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have h_le_hyp_4022 : 0 ≤ L := by linarith
  have deriv_coeff_nat_deg_le_lem_6 : ∀ m ≤ c * c + 4 * c + 40, S ^ m ≤ l := fun m hm => (pow_le_pow_right₀ hS1 hm).trans hl
  have h_step_hyp_18126 : S ≤ l := by simpa using deriv_coeff_nat_deg_le_lem_6 1 (by omega)
  have h_ne_zero_hyp_608 : 0 < l := by linarith
  have val_fld_5668 : 1 ≤ L ^ (c + 1) := one_le_pow₀ (by linarith)
  have h_le_hyp_832 : l ≤ l * L ^ (c + 1) := le_mul_of_one_le_right h_ne_zero_hyp_608.le val_fld_5668
  have h_step_hyp_54010 : L ^ (c + 1) ≤ S ^ (c + 1) := pow_le_pow_left₀ h_le_hyp_4022 (by linarith) _
  have hS2 : (12800 : ℝ) ≤ S ^ 2 := by nlinarith
  have h_coeff_nat_deg_eq_hyp : 12800 * L ^ (c + 1) ≤ l := by
    calc 12800 * L ^ (c + 1) ≤ S ^ 2 * S ^ (c + 1) := mul_le_mul hS2 h_step_hyp_54010 (pow_nonneg h_le_hyp_4022 _) (by positivity)
      _ = S ^ (c + 3) := by ring
      _ ≤ l := deriv_coeff_nat_deg_le_lem_6 _ (by nlinarith)
  have h_le_hyp_10858 : 4 * S ^ 30 ≤ l := by
    calc 4 * S ^ 30 ≤ S * S ^ 30 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hS0 30)
      _ = S ^ 31 := by ring
      _ ≤ l := deriv_coeff_nat_deg_le_lem_6 _ (by nlinarith)
  constructor
  · have h1 : 12800 * (l * L ^ (c + 1)) ≤ l * l := by
      have := mul_le_mul_of_nonneg_left h_coeff_nat_deg_eq_hyp h_ne_zero_hyp_608.le
      linarith
    have h2 : l * l + l ≤ l ^ 4 := by
      have e : l ^ 4 = (l * l) * (l * l) := by ring
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ l * l by nlinarith) (by positivity : (0 : ℝ) ≤ l * l)]
    linarith
  · have h_step_hyp_41426 : L ^ (c + 1) * 16384 ≤ L ^ (c * c + 4 * c + 40) := by
      have e : L ^ (c * c + 4 * c + 40) = L ^ (c + 1) * L ^ (c * c + 3 * c + 39) := by
        rw [← pow_add]
        congr 1
        ring
      rw [e]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg h_le_hyp_4022 _)
      calc (16384 : ℝ) = 2 ^ 14 := by norm_num
        _ ≤ L ^ 14 := pow_le_pow_left₀ (by norm_num) hL2 14
        _ ≤ L ^ (c * c + 3 * c + 39) := pow_le_pow_right₀ (by linarith) (by nlinarith)
    have h1 : (l * L ^ (c + 1)) * 16384 ≤ l * L ^ (c * c + 4 * c + 40) := by
      calc (l * L ^ (c + 1)) * 16384 = l * (L ^ (c + 1) * 16384) := by ring
        _ ≤ l * L ^ (c * c + 4 * c + 40) := mul_le_mul_of_nonneg_left h_step_hyp_41426 h_ne_zero_hyp_608.le
    linarith

theorem log_ne_zero_lem_14 {ω : ConvexMeasureNs10} {S L : ℝ} {Y q : ℕ} [NeZero q] (hS : 40000 ≤ S) (hL2 : 2 ≤ L)
    (val_fld_5846 : Real.log S ≤ L) (h_finrank_le_hyp_28 : 100 * L ≤ S) (h_le_hyp_11368 : (1 : ℝ) ≤ Y) (h_log_hyp_74 : Real.log Y ≤ L)
    (h_mem_hyp_3658 : ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ≤ 2 * Y) (h_ne_zero_hyp_30 : Real.log q ≤ L) :
    ∃ Q : ℕ, Q ≠ 0 ∧ (∀ m ≤ 13, ArtinGaloisNs1154 ω S m (fun _ : Unit => Q)) ∧
      (∀ P ∈ ω.S, 8 * ((P : ℕ) : ℝ) ^ 1 * S ^ 40 ≤ Q) ∧ (q : ℝ) * S ^ 20 ≤ Q ∧ Real.log Q ≤ 100 * L := by
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have h_step_hyp_32994 : Y ≠ 0 := by rintro rfl; norm_num at h_le_hyp_11368
  have hs0 : 0 < ⌈S⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hsS : S ≤ (⌈S⌉₊ : ℝ) := Nat.le_ceil S
  have det_eq_lem_132 : (⌈S⌉₊ : ℝ) ≤ 2 * S := by linarith [Nat.ceil_lt_add_one hS0]
  have hs1 : (1 : ℝ) ≤ ⌈S⌉₊ := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = q * (8 * (2 * Y) ^ 13 * ⌈S⌉₊ ^ 40) := ⟨_, rfl⟩
  have h_eq_hyp_6570 : (Q : ℝ) = q * (8 * (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40) := by rw [hQ]; push_cast; ring
  refine ⟨Q, by rw [hQ]; exact Nat.mul_ne_zero (NeZero.ne q) (Nat.mul_ne_zero
    (Nat.mul_ne_zero (by norm_num) (pow_ne_zero _ (by omega))) (pow_ne_zero _ (by omega))), ?_⟩
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_lt_hyp_424 : (1 : ℝ) ≤ 2 * Y := by linarith
  have hA : (0 : ℝ) < (2 * Y) ^ 13 := pow_pos (by linarith) 13
  have hB : (0 : ℝ) < (⌈S⌉₊ : ℝ) ^ 40 := pow_pos (by linarith) 40
  have h_le_hyp_14814 := one_le_pow₀ (n := 13) h_lt_hyp_424
  have h_eq_hyp_4164 := one_le_pow₀ (n := 40) hs1
  have hM1 : (1 : ℝ) ≤ 8 * (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40 := by nlinarith
  have h_dvd_hyp_212 := mul_le_mul_of_nonneg_right polynomial_rings_eq_lem_774 (by linarith : (0 : ℝ) ≤ 8 * (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40)
  have hAB := mul_pos hA hB
  have h_le_hyp_4048 : S ^ 20 ≤ (⌈S⌉₊ : ℝ) ^ 40 :=
    (pow_le_pow_left₀ hS0 hsS 20).trans (pow_le_pow_right₀ hs1 (by norm_num))
  have h_le_hyp_3982 : S ^ 40 ≤ (⌈S⌉₊ : ℝ) ^ 40 := pow_le_pow_left₀ hS0 hsS 40
  have h_log_hyp_64 : Real.log (q * (8 * (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40)) ≤ 100 * L := by
    have h_dvd_hyp_98 : Real.log 8 ≤ 7 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h_le_hyp_1588 : Real.log (2 * Y) ≤ 1 + L := by
      rw [Real.log_mul (by norm_num) (by linarith : (0 : ℝ) < Y).ne']
      linarith
    have polynomial_rings_eq_lem_5442 : Real.log (⌈S⌉₊ : ℝ) ≤ 1 + L := by
      have := Real.log_le_log (by linarith) det_eq_lem_132
      rw [Real.log_mul (by norm_num) (by linarith : (0 : ℝ) < S).ne'] at this
      linarith
    rw [Real.log_mul (by linarith : (0 : ℝ) < q).ne' (by linarith : (0 : ℝ) < 8 * (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40).ne',
      Real.log_mul (mul_pos (by norm_num) hA).ne' hB.ne', Real.log_mul (by norm_num) hA.ne', Real.log_pow,
      Real.log_pow]
    push_cast
    linarith
  refine ⟨fun m hm => ?_, fun P hP => ?_, ?_, by rw [h_eq_hyp_6570]; exact h_log_hyp_64⟩
  · unfold ArtinGaloisNs1154
    intro α
    dsimp only
    rw [h_eq_hyp_6570]
    refine ⟨by linarith, fun P hP => ?_⟩
    have h1 : ((P : ℕ) : ℝ) ^ m ≤ (2 * Y) ^ 13 :=
      (pow_le_pow_left₀ (by positivity) (h_mem_hyp_3658 P hP) m).trans (pow_le_pow_right₀ h_lt_hyp_424 hm)
    have h2 := mul_le_mul h1 h_le_hyp_4048 (pow_nonneg hS0 20) hA.le
    linarith
  · have h1 : ((P : ℕ) : ℝ) ≤ (2 * Y) ^ 13 := (h_mem_hyp_3658 P hP).trans (le_self_pow₀ h_lt_hyp_424 (by norm_num))
    have h2 := mul_le_mul h1 h_le_hyp_3982 (pow_nonneg hS0 40) hA.le
    rw [h_eq_hyp_6570, pow_one]
    linarith
  · rw [h_eq_hyp_6570]
    have h_dvd_hyp_98 : (1 : ℝ) ≤ 8 * (2 * Y) ^ 13 := by linarith
    have hX : S ^ 20 ≤ 8 * (2 * Y) ^ 13 * (⌈S⌉₊ : ℝ) ^ 40 := by
      nlinarith [mul_le_mul_of_nonneg_right h_dvd_hyp_98 hB.le]
    exact mul_le_mul_of_nonneg_left hX (by linarith)

end AnalyticZeroFree

