module
public import Proofs.PolynomialRings.CoreArithmeticNs1676PolynomialRings684

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.BinaryValues.CoreArithmeticNs1676

theorem core_arithmetic_le_lem_6508 {M s : ℝ} (hM : 0 ≤ M) (hs : 1 + M ≤ s) : 1 ≤ s ∧ M ≤ s ^ 6 := by
  have hs1 : 1 ≤ s := by linarith
  refine ⟨hs1, ?_⟩
  calc M ≤ s := by linarith
    _ = s ^ 1 := (pow_one s).symm
    _ ≤ s ^ 6 := pow_le_pow_right₀ hs1 (by norm_num)

theorem core_arithmetic_eq_lem_5652 (γ : ℕ → ℕ → ℝ) (r u v : ℝ) :
    sumDef_454 (polynomialRingsDef_684 r + γ) u v = u ^ 3 * v - r * v ^ 3 + sumDef_454 γ u v := by
  rw [combinatorics_graph_eq_lem_5290, polynomial_rings_eq_lem_4902]

theorem core_arithmetic_eq_lem_4208 {γ : ℕ → ℕ → ℝ} (hγ : CombinatoricsGraphNs552 γ 48) (u v b : ℝ) :
    sumDef_454 γ u (v + b) =
      sumDef_454 γ u v + absDef_358 γ 0 1 u v * b + absDef_358 γ 0 2 u v * b ^ 2 := by
  have h_ne_zero_hyp_410 : absDef_358 γ 0 3 u v = 0 := combinatorics_graph_eq_zero_lem_604 hγ (by norm_num) u v
  have h := sum_mem_lem_150 γ u v 0 b
  rw [add_zero] at h
  rw [h]
  simp [Finset.sum_range_succ, h_ne_zero_hyp_410, combinatorics_graph_eq_lem_3520]

theorem abs_le_lem_2370 {γ : ℕ → ℕ → ℝ} (hγ : CombinatoricsGraphNs552 γ 48) {r e : ℝ} (hr : 0 < r) (he : 0 < e) :
    ∃ K₂ s₁ : ℝ, 1 ≤ K₂ ∧ 1 ≤ s₁ ∧ ∀ s u₀ v₀ u₁ v₁ : ℝ, s₁ ≤ s → PolynomialRingsNs2160 e s u₀ v₀ →
      PolynomialRingsNs2160 e s u₁ v₁ → |sumDef_454 (polynomialRingsDef_684 r + γ) u₀ v₀| ≤ s ^ 27 →
      |sumDef_454 (polynomialRingsDef_684 r + γ) u₁ v₁| ≤ s ^ 27 → 1 ≤ |u₁ - u₀| →
        |u₁ - u₀| ≤ s ^ 12 → |v₁ - v₀| ≤ K₂ * |u₁ - u₀| * s ^ 6 := by
  obtain ⟨K₁, hK₁⟩ := abs_le_lem_94 hγ he r
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 + 1 / e := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by
    have : 0 < 1 / e := by positivity
    linarith
  have hH : CombinatoricsGraphNs552 (polynomialRingsDef_684 r + γ) 54 := (polynomial_rings_eq_lem_5786 r).add (hγ.mono (by norm_num))
  have hcb : 0 ≤ cardSuppSumDef γ := by
    unfold cardSuppSumDef
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 20 * cardSuppSumDef (polynomialRingsDef_684 r + γ) * K ^ 7 := ⟨_, rfl⟩
  have val_fld_5594 : 0 ≤ C := by
    have : 0 ≤ cardSuppSumDef (polynomialRingsDef_684 r + γ) := by
      unfold cardSuppSumDef
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    rw [hC]; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ,
      M = (2 * |K₁| + cardSuppSumDef γ * K ^ 7 + cardSuppSumDef γ * K ^ 7 * (2 * K)) / (e ^ 3 / 2) :=
    ⟨_, rfl⟩
  have h_eq_hyp_1590 : 0 < e ^ 3 / 2 := by positivity
  have prop_fld_1538 : 0 ≤ M := by rw [hM]; positivity
  have h_exp_hyp_50 : M * (e ^ 3 / 2) =
      2 * |K₁| + cardSuppSumDef γ * K ^ 7 + cardSuppSumDef γ * K ^ 7 * (2 * K) := by
    rw [hM]; field_simp
  refine ⟨1 + 2 * (2 + C) / e ^ 3, 1 + M, ?_, by linarith, ?_⟩
  · have : 0 ≤ 2 * (2 + C) / e ^ 3 := by positivity
    linarith
  intro s u₀ v₀ u₁ v₁ hs hb₀ hb₁ h_step_hyp_334 hH₁ polynomial_rings_lt_lem_106 ha
  obtain ⟨hs1, h_lt_hyp_2168⟩ := core_arithmetic_le_lem_6508 prop_fld_1538 hs
  obtain ⟨h_ne_zero_hyp_810, hv₀⟩ := PolynomialRingsNs2160.norm_abs_le_of_card_lem he hs1 hb₀
  obtain ⟨hu₁, hv₁⟩ := PolynomialRingsNs2160.norm_abs_le_of_card_lem he hs1 hb₁
  rw [← hK] at h_ne_zero_hyp_810 hv₀ hu₁ hv₁
  have hφ₀ := hK₁ s u₀ v₀ hs1 hb₀ h_step_hyp_334
  have hφ₁ := hK₁ s u₁ v₁ hs1 hb₁ hH₁
  obtain ⟨h_step_hyp_6840, -, h_step_hyp_35560, -⟩ := id hb₀
  obtain ⟨-, -, h_step_hyp_62704, -⟩ := id hb₁
  have hs0 : 0 < s := by linarith
  have h_lt_hyp_226 : 0 < v₀ := lt_of_lt_of_le (by positivity) h_step_hyp_35560
  have h_lt_hyp_508 : 0 < v₁ := lt_of_lt_of_le (by positivity) h_step_hyp_62704
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = u₁ ^ 3 - r * (v₁ ^ 2 + v₁ * v₀ + v₀ ^ 2) +
      absDef_358 γ 0 1 u₁ v₀ + absDef_358 γ 0 2 u₁ v₀ * (v₁ - v₀) := ⟨_, rfl⟩
  have core_arithmetic_exists_lem_630 : sumDef_454 (polynomialRingsDef_684 r + γ) u₁ v₁ - sumDef_454 (polynomialRingsDef_684 r + γ) u₁ v₀ =
      (v₁ - v₀) * Q := by
    have h := core_arithmetic_eq_lem_4208 hγ u₁ v₀ (v₁ - v₀)
    have e1 : v₀ + (v₁ - v₀) = v₁ := by ring
    rw [e1] at h
    rw [core_arithmetic_eq_lem_5652, core_arithmetic_eq_lem_5652, h, hQ]
    ring
  have h_abs_le_hyp_50 : |absDef_358 γ 0 1 u₁ v₀| ≤ cardSuppSumDef γ * K ^ 7 * s ^ 30 := by
    simpa using abs_le_lem_1038 hγ 0 1 hK1 hs1 hu₁ hv₀
  have h_abs_le_hyp_32 : |absDef_358 γ 0 2 u₁ v₀| ≤ cardSuppSumDef γ * K ^ 7 * s ^ 12 := by
    simpa using abs_le_lem_1038 hγ 0 2 hK1 hs1 hu₁ hv₀
  have hb : |v₁ - v₀| ≤ 2 * K * s ^ 18 := by
    have h0 := abs_le.mp hv₀
    have h1 := abs_le.mp hv₁
    rw [abs_le]
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
  have mvpoly_poly_tot_deg_le_lem_206 : absDef_358 γ 0 2 u₁ v₀ * (v₁ - v₀) ≤
      cardSuppSumDef γ * K ^ 7 * s ^ 12 * (2 * K * s ^ 18) := by
    calc _ ≤ |absDef_358 γ 0 2 u₁ v₀ * (v₁ - v₀)| := le_abs_self _
      _ = |absDef_358 γ 0 2 u₁ v₀| * |v₁ - v₀| := abs_mul _ _
      _ ≤ _ := mul_le_mul h_abs_le_hyp_32 hb (abs_nonneg _) (by positivity)
  have hu3 : e ^ 3 * s ^ 36 ≤ u₀ ^ 3 := by
    have h0 : 0 ≤ e * s ^ 12 := by positivity
    calc e ^ 3 * s ^ 36 = (e * s ^ 12) ^ 3 := by ring
      _ ≤ u₀ ^ 3 := pow_le_pow_left₀ h0 h_step_hyp_6840 3
  have h_eq_hyp_9068 : 0 ≤ r * (v₁ * v₀) := by positivity
  have h_finrank_le_hyp_52 : (2 * |K₁| + cardSuppSumDef γ * K ^ 7 + cardSuppSumDef γ * K ^ 7 * (2 * K)) * s ^ 30 ≤
      e ^ 3 / 2 * s ^ 36 := by
    rw [← h_exp_hyp_50]
    have : 0 ≤ s ^ 30 := by positivity
    calc M * (e ^ 3 / 2) * s ^ 30 = e ^ 3 / 2 * (M * s ^ 30) := by ring
      _ ≤ e ^ 3 / 2 * (s ^ 6 * s ^ 30) := by gcongr
      _ = e ^ 3 / 2 * s ^ 36 := by ring
  have h_abs_le_hyp_54 : K₁ * s ^ 30 ≤ |K₁| * s ^ 30 :=
    mul_le_mul_of_nonneg_right (le_abs_self K₁) (by positivity)
  have h_mem_hyp_1032 : Q ≤ -(e ^ 3 / 2 * s ^ 36) := by
    have a0 := le_abs_self (u₀ ^ 3 - r * v₀ ^ 2)
    have a1 := le_abs_self (u₁ ^ 3 - r * v₁ ^ 2)
    have a2 := le_abs_self (absDef_358 γ 0 1 u₁ v₀)
    rw [hQ]
    linarith
  have h_abs_le_hyp_142 : e ^ 3 / 2 * s ^ 36 ≤ |Q| := by
    have := neg_le_abs Q
    linarith
  have hT := abs_le_lem_1660 (N := 1) (L := 1) (m := 0) hH (by norm_num) hK1 le_rfl hs1
    h_ne_zero_hyp_810 hv₀ (by rw [abs_zero]; positivity) ha
  have e1 : u₀ + (u₁ - u₀) = u₁ := by ring
  have e2 : v₀ + 0 * (u₁ - u₀) = v₀ := by ring
  rw [e1, e2, combinatorics_graph_eq_lem_3412] at hT
  have hT' : |sumDef_454 (polynomialRingsDef_684 r + γ) u₁ v₀ - sumDef_454 (polynomialRingsDef_684 r + γ) u₀ v₀| ≤
      C * |u₁ - u₀| * s ^ 42 := by
    refine hT.trans (le_of_eq ?_)
    rw [hC]
    norm_num
  have h_eq_hyp_3496 : s ^ 27 ≤ |u₁ - u₀| * s ^ 42 := by
    calc s ^ 27 ≤ s ^ 42 := pow_le_pow_right₀ hs1 (by norm_num)
      _ ≤ |u₁ - u₀| * s ^ 42 := le_mul_of_one_le_left (by positivity) polynomial_rings_lt_lem_106
  have h_eq_hyp_9456 : |v₁ - v₀| * (e ^ 3 / 2 * s ^ 36) ≤ (2 + C) * |u₁ - u₀| * s ^ 42 := by
    have hdiff : |(v₁ - v₀) * Q| ≤ s ^ 27 + s ^ 27 + C * |u₁ - u₀| * s ^ 42 := by
      rw [← core_arithmetic_exists_lem_630, abs_le]
      have p1 := abs_le.mp hH₁
      have p0 := abs_le.mp h_step_hyp_334
      have mvpolyPolyIdealDef_116 := abs_le.mp hT'
      constructor <;> linarith [p1.1, p1.2, p0.1, p0.2, mvpolyPolyIdealDef_116.1, mvpolyPolyIdealDef_116.2]
    rw [abs_mul] at hdiff
    calc |v₁ - v₀| * (e ^ 3 / 2 * s ^ 36) ≤ |v₁ - v₀| * |Q| :=
          mul_le_mul_of_nonneg_left h_abs_le_hyp_142 (abs_nonneg _)
      _ ≤ s ^ 27 + s ^ 27 + C * |u₁ - u₀| * s ^ 42 := hdiff
      _ ≤ (2 + C) * |u₁ - u₀| * s ^ 42 := by linarith
  have hY : 0 < e ^ 3 / 2 * s ^ 36 := by positivity
  have hb' : |v₁ - v₀| ≤ 2 * (2 + C) / e ^ 3 * |u₁ - u₀| * s ^ 6 := by
    rw [← le_div_iff₀ hY] at h_eq_hyp_9456
    refine h_eq_hyp_9456.trans (le_of_eq ?_)
    field_simp
  calc |v₁ - v₀| ≤ 2 * (2 + C) / e ^ 3 * |u₁ - u₀| * s ^ 6 := hb'
    _ ≤ (1 + 2 * (2 + C) / e ^ 3) * |u₁ - u₀| * s ^ 6 := by gcongr; linarith

theorem abs_le_lem_148 {γ : ℕ → ℕ → ℝ} (hγ : CombinatoricsGraphNs552 γ 48) {r e : ℝ} (hr : 0 < r) (he : 0 < e) :
    ∃ s₃ : ℝ, 1 ≤ s₃ ∧ ∀ s u v : ℝ, s₃ ≤ s → PolynomialRingsNs2160 e s u v →
      |sumDef_454 (polynomialRingsDef_684 r + γ) u v| ≤ s ^ 27 →
      r * e ^ 2 * s ^ 36 ≤ |absDef_358 (polynomialRingsDef_684 r + γ) 0 1 u v| := by
  obtain ⟨K₁, hK₁⟩ := abs_le_lem_94 hγ he r
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 + 1 / e := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by
    have : 0 < 1 / e := by positivity
    linarith
  have hcb : 0 ≤ cardSuppSumDef γ := by
    unfold cardSuppSumDef
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (|K₁| + cardSuppSumDef γ * K ^ 7) / (r * e ^ 2) := ⟨_, rfl⟩
  have core_arithmetic_eq_of_has_deriv_lem_2 : 0 < r * e ^ 2 := by positivity
  have prop_fld_1538 : 0 ≤ M := by rw [hM]; positivity
  have h_step_hyp_39544 : M * (r * e ^ 2) = |K₁| + cardSuppSumDef γ * K ^ 7 := by
    rw [hM]; field_simp
  refine ⟨1 + M, by linarith, fun s u v hs prod_prop_lem zmodDef_48 => ?_⟩
  obtain ⟨hs1, h_lt_hyp_2168⟩ := core_arithmetic_le_lem_6508 prop_fld_1538 hs
  obtain ⟨hu, core_arithmetic_eq_lem_15176⟩ := PolynomialRingsNs2160.norm_abs_le_of_card_lem he hs1 prod_prop_lem
  rw [← hK] at hu core_arithmetic_eq_lem_15176
  have hφ := hK₁ s u v hs1 prod_prop_lem zmodDef_48
  obtain ⟨-, -, abs_sum_le_lem_246, -⟩ := id prod_prop_lem
  have htc : |absDef_358 γ 0 1 u v| ≤ cardSuppSumDef γ * K ^ 7 * s ^ 30 := by
    simpa using abs_le_lem_1038 hγ 0 1 hK1 hs1 hu core_arithmetic_eq_lem_15176
  have matrix_linear_eq_lem_4296 : e ^ 2 * s ^ 36 ≤ v ^ 2 := by
    have h0 : 0 ≤ e * s ^ 18 := by positivity
    calc e ^ 2 * s ^ 36 = (e * s ^ 18) ^ 2 := by ring
      _ ≤ v ^ 2 := pow_le_pow_left₀ h0 abs_sum_le_lem_246 2
  have h_eq_hyp_322 : (|K₁| + cardSuppSumDef γ * K ^ 7) * s ^ 30 ≤ r * e ^ 2 * s ^ 36 := by
    rw [← h_step_hyp_39544]
    have : 0 ≤ s ^ 30 := by positivity
    calc M * (r * e ^ 2) * s ^ 30 = r * e ^ 2 * (M * s ^ 30) := by ring
      _ ≤ r * e ^ 2 * (s ^ 6 * s ^ 30) := by gcongr
      _ = r * e ^ 2 * s ^ 36 := by ring
  have h_abs_le_hyp_54 : K₁ * s ^ 30 ≤ |K₁| * s ^ 30 :=
    mul_le_mul_of_nonneg_right (le_abs_self K₁) (by positivity)
  have h3 : r * (e ^ 2 * s ^ 36) ≤ r * v ^ 2 := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_4296 hr.le
  have heq : absDef_358 (polynomialRingsDef_684 r + γ) 0 1 u v =
      (u ^ 3 - r * v ^ 2) - 2 * r * v ^ 2 + absDef_358 γ 0 1 u v := by
    rw [combinatorics_graph_eq_lem_1918, polynomial_rings_eq_lem_2168]
    ring
  rw [heq]
  refine le_trans ?_ (neg_le_abs _)
  have h1 := le_abs_self (u ^ 3 - r * v ^ 2)
  have h2 := le_abs_self (absDef_358 γ 0 1 u v)
  linarith

end Arithmetic2.Deduction.BinaryValues.CoreArithmeticNs1676
