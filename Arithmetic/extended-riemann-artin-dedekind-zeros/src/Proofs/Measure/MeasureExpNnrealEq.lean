module
public import Proofs.Measure.MeasureZmodFilter23
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasurableMeasureZmod20
public import Proofs.Measure.MeasureZmodPrime122

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142.AuxNs3728
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.aux_sym_142

theorem aux_eq_lem_7828 {g : aux_sym_6503} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.aux_sym_2084 i) (hj : μ ∈ g.aux_sym_2084 j) : i = j := by
  have key : ∀ {a b : ℕ}, a < b → μ ∈ g.aux_sym_2084 a → μ ∈ g.aux_sym_2084 b → False := by
    intro a b hab ha hb
    unfold aux_sym_6503.aux_sym_2084 at ha hb
    have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    have h1 : Real.exp (((a : ℝ) + 1) * g.η) ≤ Real.exp ((b : ℝ) * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hab' g.fld_2681.le)
    have h2 := mul_le_mul_of_nonneg_left h1 g.fld_2271.le
    linarith [ha.2, hb.1]
  rcases lt_trichotomy i j with h | h | h
  · exact (key h hi hj).elim
  · exact h
  · exact (key h hj hi).elim

theorem aux_lem_25533 (g : aux_sym_6503) (f : ℕ → ℕ) : g.AuxNs4445 (nnrealFinsetIndicatorDef_6 g f) := by
  refine ⟨fun m i₀ _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · unfold nnrealFinsetIndicatorDef_6
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · by_cases hi : i = i₀
      · subst hi
        rw [Set.indicator_of_mem hμ, Set.indicator_of_mem hμ']
        rfl
      · rw [Set.indicator_of_notMem (fun h => hi (aux_eq_lem_7828 h hμ)),
          Set.indicator_of_notMem (fun h => hi (aux_eq_lem_7828 h hμ'))]
    · rfl
  · unfold nnrealFinsetIndicatorDef_6
    refine Finset.sum_eq_zero fun i hi => ?_
    split_ifs
    · exact Set.indicator_of_notMem (hμ i (Finset.mem_range.1 hi)) _
    · rfl

theorem aux_le_lem_3636 (g : aux_sym_6503) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) : nnrealFinsetIndicatorDef_6 g f j μ ≤ 1 := by
  rw [aux_sym_10207.MeasureZmodNs45.aux_eq_lem_14154]
  unfold aux_sym_305.aux_sym_294
  split_ifs <;> simp

theorem of_nnreal_lem_104 (hW : aux_sym_9833.auxDef_5356) (g : aux_sym_6503) (f : ℕ → ℕ) {n : ℕ} (aux_sym_875 : ∀ i, f i ≤ n) {ϖ : ℝ≥0}
    (ht : ∀ i, f i ≠ 0 → i < g.K ∧ g.aux_sym_2084 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) (P : Nat.Primes)
    (h1 : 1 < 3 * (ϖ : ℝ)) (hP : 4 * (ϖ : ℝ) < ((P : ℕ) : ℝ)) : aux_sym_305.AuxNs3906 (P : ℕ) n ϖ (finsetSumDef_115 g f) := by
  refine ⟨AuxNs4769.measurable_lem_94 g f, AuxNs4769.aux_le_lem_2136 g aux_sym_875, fun μ hμ => ?_, ?_⟩
  · unfold finsetSumDef_115
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with h
    · by_contra aux_sym_8036
      exact hμ ((ht i aux_sym_8036).2 h)
    · rfl
  · rw [hW.1 (P : ℕ)]
    intro μ hμ
    exact ⟨by linarith [hμ.1], by linarith [hμ.2]⟩

theorem aux_le_lem_3846 {Θ a δ r L : ℝ} (hΘ : 100 ≤ Θ) (ha : 1 ≤ a) (hr0 : 0 ≤ r) (hr : r ≤ Θ)
    (hL : L ≤ (r + 1) * Θ) (aux_sym_6035 : 0 ≤ δ) (hδ : δ ≤ 62 * (a ^ 2 * Θ ^ 10)⁻¹) :
    100 * (r + 1) * (δ + √(δ * (r * √L + r * √L + r + 1))) ≤ a⁻¹ := by
  have h_step_23845 : 0 < Θ := by linarith
  have ha0 : 0 < a := by linarith
  set u : ℝ := (a * Θ ^ 4)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hsL : √L ≤ 2 * Θ := by
    rw [show 2 * Θ = √((2 * Θ) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h_step_52467 : 0 ≤ √L := Real.sqrt_nonneg _
  have hB0 : 0 ≤ r * √L + r * √L + r + 1 := by positivity
  have hB : r * √L + r * √L + r + 1 ≤ 5 * Θ ^ 2 := by nlinarith [mul_le_mul hr hsL h_step_52467 h_step_23845.le]
  have h_step_26633 : (Θ ^ 2) * (a ^ 2 * Θ ^ 10)⁻¹ = u ^ 2 := by
    rw [hu]; field_simp
  have h_step_49986 : δ * (r * √L + r * √L + r + 1) ≤ (18 * u) ^ 2 := by
    calc δ * (r * √L + r * √L + r + 1) ≤ 62 * (a ^ 2 * Θ ^ 10)⁻¹ * (5 * Θ ^ 2) :=
          mul_le_mul hδ hB hB0 (by positivity)
      _ = 310 * u ^ 2 := by rw [← h_step_26633]; ring
      _ ≤ (18 * u) ^ 2 := by nlinarith
  have hs : √(δ * (r * √L + r * √L + r + 1)) ≤ 18 * u := by
    rw [show 18 * u = √((18 * u) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt h_step_49986
  have h_step_49754 : 62 ≤ a * Θ ^ 6 := by
    have : (62 : ℝ) ≤ Θ ^ 6 := by nlinarith [pow_le_pow_left₀ (by norm_num) hΘ 6]
    nlinarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ Θ) (n := 6)]
  have h_step_29665 : δ ≤ u := by
    refine hδ.trans ?_
    rw [hu, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    rw [show (a * Θ ^ 4)⁻¹ * (a ^ 2 * Θ ^ 10) = a * Θ ^ 6 by field_simp]
    exact h_step_49754
  have hfin : 100 * (Θ + 1) * (19 * u) ≤ a⁻¹ := by
    rw [hu, show a⁻¹ = (a * Θ ^ 4)⁻¹ * Θ ^ 4 by field_simp]
    have : 100 * (Θ + 1) * 19 ≤ Θ ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hΘ 3]
    nlinarith [inv_pos.2 (by positivity : (0 : ℝ) < a * Θ ^ 4)]
  calc 100 * (r + 1) * (δ + √(δ * (r * √L + r * √L + r + 1))) ≤ 100 * (Θ + 1) * (u + 18 * u) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ = 100 * (Θ + 1) * (19 * u) := by ring
    _ ≤ a⁻¹ := hfin

theorem aux_le_lem_7465 {Θ T m : ℝ} {c k : ℕ} (hΘ : 1 ≤ Θ) (hT : Θ ^ c ≤ T) (hm : 0 < m) (hk : (k : ℝ) * m ≤ c) :
    Θ ^ k ≤ T ^ (1 / m) := by
  have h_step_23845 : 0 ≤ Θ := by linarith
  have h1 : Θ ^ ((k : ℝ) * m) ≤ T := by
    calc Θ ^ ((k : ℝ) * m) ≤ Θ ^ (c : ℝ) := Real.rpow_le_rpow_of_exponent_le hΘ hk
      _ = Θ ^ c := Real.rpow_natCast Θ c
      _ ≤ T := hT
  calc Θ ^ k = (Θ ^ ((k : ℝ) * m)) ^ (1 / m) := by
        rw [← Real.rpow_mul h_step_23845, mul_assoc, mul_one_div_cancel hm.ne', mul_one, Real.rpow_natCast]
    _ ≤ T ^ (1 / m) := Real.rpow_le_rpow (Real.rpow_nonneg h_step_23845 _) h1 (one_div_pos.mpr hm).le

theorem aux_le_lem_8176 {T : ℝ} (hT : 1 ≤ T) {j : ℕ} (hj : j ≤ 6) :
    T ^ (-((1 / 3 : ℝ) ^ j)) ≤ T ^ (-(1 / 729 : ℝ)) := by
  apply Real.rpow_le_rpow_of_exponent_le hT
  have : (1 / 3 : ℝ) ^ 6 ≤ (1 / 3) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
  norm_num at this ⊢
  linarith

theorem aux_le_lem_4355 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    10 * T ^ (-((1 / 3 : ℝ) ^ 5)) ≤ T ^ (-(1 / 400 : ℝ)) := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have aux_sym_4786 : 0 < T := lt_of_lt_of_le one_pos aux_sym_9572
  have h_step_42554 : (10 : ℝ) ≤ T ^ ((5000 : ℕ)⁻¹ : ℝ) := by
    calc (10 : ℝ) = ((10 : ℝ) ^ 5000) ^ ((5000 : ℕ)⁻¹ : ℝ) :=
          (Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)).symm
      _ ≤ T ^ ((5000 : ℕ)⁻¹ : ℝ) := Real.rpow_le_rpow (by positivity) hT (by positivity)
  have h2 : T ^ ((5000 : ℕ)⁻¹ : ℝ) ≤ T ^ (157 / 97200 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  calc 10 * T ^ (-((1 / 3 : ℝ) ^ 5)) ≤ T ^ (157 / 97200 : ℝ) * T ^ (-((1 / 3 : ℝ) ^ 5)) :=
        mul_le_mul_of_nonneg_right (h_step_42554.trans h2) (Real.rpow_nonneg aux_sym_4786.le _)
    _ = T ^ (-(1 / 400 : ℝ)) := by
        rw [← Real.rpow_add aux_sym_4786]
        norm_num

theorem aux_le_lem_6610 {Θ a r s : ℝ} (hΘ : 100 ≤ Θ) (ha : 1 ≤ a) (hr : r ≤ Θ) (hs0 : 0 ≤ s)
    (hs : s ≤ (a ^ 2 * Θ ^ 10)⁻¹) : (r + 1) * (a ^ 2 * Θ ^ 10)⁻¹ + 21 * s ≤ a⁻¹ := by
  have h_step_23845 : 0 < Θ := by linarith
  have ha0 : 0 < a := by linarith
  have aux_sym_10642 : 0 < (a ^ 2 * Θ ^ 10)⁻¹ := by positivity
  have h1 : (r + 1) * (a ^ 2 * Θ ^ 10)⁻¹ + 21 * s ≤ (Θ + 22) * (a ^ 2 * Θ ^ 10)⁻¹ := by nlinarith
  refine h1.trans ?_
  rw [show a⁻¹ = (a * Θ ^ 10) * (a ^ 2 * Θ ^ 10)⁻¹ by field_simp]
  refine mul_le_mul_of_nonneg_right ?_ aux_sym_10642.le
  have h_step_11765 : Θ + 22 ≤ Θ ^ 10 := by
    have : Θ ^ 2 ≤ Θ ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  nlinarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ Θ) (n := 10)]

end aux_sym_10207.aux_sym_142.AuxNs3728
