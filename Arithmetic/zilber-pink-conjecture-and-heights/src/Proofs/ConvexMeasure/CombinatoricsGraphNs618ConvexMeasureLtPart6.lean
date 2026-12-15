module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2604
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart8
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ConvexMeasureLe
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLtPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure1146
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogLe1206

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

private theorem convex_measure_lt_of_measurable_lem {n j : ℕ} (hj : j ≤ n) {I : Set ℝ} (hI : MeasurableSet I) : ConvexMeasureNs1910 n (core_arithmetic_prop_of_matrix_lem j I) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold core_arithmetic_prop_of_matrix_lem; split_ifs
    · exact measurable_const.indicator hI
    · exact measurable_const
  · unfold core_arithmetic_prop_of_matrix_lem; split_ifs
    · by_cases h : μ ∈ I <;> simp [Set.indicator, h]
    · exact zero_le_one
  · unfold core_arithmetic_prop_of_matrix_lem
    by_cases h1 : m + 1 < j
    · have h2 : m < j := by omega
      simp [h1, h2]
    · by_cases h2 : m < j
      · simp [h1, h2]
      · simp [h1, h2]
  · unfold core_arithmetic_prop_of_matrix_lem; funext μ; simp [show ¬ m < j by omega]

theorem artin_galois_eq_lem_7394 (h : IsLogExpGaloisExistsPred) : IsExpGaloisExistsPred := by
  obtain ⟨C, hC⟩ := h
  intro c₁
  refine ⟨(c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40, ?_⟩
  intro w sc g hW a q _ ha hg polynomial_rings_lt_lem_106 hq h_step_hyp_43328
  have h_cont_hyp_248 : (c₁ + 3) * C + 1 ≤ (c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40 := by nlinarith
  have hT := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨h7, h_eq_hyp_1020, h_le_hyp_8126⟩ := sc.log_le_lem_1206
  have J : ∀ p : Fin g.K × Fin sc.n, w.ArtinGaloisNs814 sc.ω q sc.n (core_arithmetic_prop_of_matrix_lem (p.2 + 1) (g.absDef_114 p.1))
      ((sc.T ^ (c₁ + 3)) ^ C) (g.β * sc.T * (sc.T ^ (c₁ + 3)) ^ C) (sc.T ^ (c₁ + 3))⁻¹
      ((sc.T ^ (c₁ + 3)) ^ 4)⁻¹ (sc.T ^ (c₁ + 3))⁻¹ :=
    fun p => Classical.choice (convex_measure_prop_of_log_exp_lem_4 hC (c₁ + 3) _ (by omega) h_cont_hyp_248 w sc g hW q hq h_step_hyp_43328 p.1 p.2)
  set X := sc.T ^ (c₁ + 3) with h_step_hyp_53260
  set R₀ := X ^ C with h_step_hyp_13840
  set sumDef_210 := sc.T ^ c₁ with h_step_hyp_47030
  have hX : sumDef_210 * sc.T ^ 3 = X := by rw [h_step_hyp_47030, h_step_hyp_53260, pow_add]
  have h_mem_hyp_1064 : 1 ≤ sumDef_210 := one_le_pow₀ val_fld_5822
  have hX1 : 1 ≤ X := one_le_pow₀ val_fld_5822
  have hR : 1 ≤ R₀ := one_le_pow₀ hX1
  obtain ⟨hK, -, hβ, -, hΛ, -, -, -⟩ := hW
  have h_le_hyp_2972 : 1 ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) hβ
  have hK0 : (0 : ℝ) ≤ g.K := Nat.cast_nonneg _
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  obtain ⟨s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := log_le_lem_658 hT hX h_mem_hyp_1064 hR h_le_hyp_2972 hK0 hK core_arithmetic_le_lem_1142 h_le_hyp_8126
  have h_step_hyp_19836 : sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) = X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by
    rw [h_step_hyp_13840, h_step_hyp_53260, pow_add, pow_add, pow_mul, pow_mul, pow_mul]
  have h_mem_hyp_3552 : sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) ≤ (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) h_le_hyp_2972) _
  have h_step_hyp_61750 : g.β * sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) ≤
      (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_le_hyp_2972 (by omega)) (by positivity)
  have h_le_hyp_11338 : (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) ≤ (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) := le_rfl
  have h_le_hyp_4490 : ((g.K * sc.n + 1 : ℕ) : ℝ) = g.K * sc.n + 1 := by push_cast; ring
  have hN1 : (1 : ℝ) ≤ g.K * sc.n + 1 := le_add_of_nonneg_left (mul_nonneg hK0 core_arithmetic_le_lem_1142)
  have hN2 : (g.K : ℝ) * sc.n + 1 ≤ 2 * sc.T ^ 2 := by nlinarith
  have h_norm_le_hyp_38 : ((g.K : ℝ) * sc.n + 1) * (R₀ + 2) ≤ 6 * sc.T ^ 2 * R₀ := by nlinarith
  have h_step_hyp_61424 : 0 < X := by positivity
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * (((g.K : ℝ) * sc.n + 1) * (R₀ + 2)) / X⁻¹) := by
    apply Real.log_nonneg
    rw [div_inv_eq_mul]
    have p2 : (1 : ℝ) ≤ 2 * (((g.K : ℝ) * sc.n + 1) * (R₀ + 2)) :=
      le_trans (by norm_num) (mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hN1 (by linarith))
        (by norm_num : (0 : ℝ) ≤ 2))
    exact one_le_mul_of_one_le_of_one_le p2 hX1
  have h_eq_hyp_8132 : 8 * (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) * ((g.K * sc.n + 1 : ℕ) : ℝ) ^ 3 *
      (((g.K * sc.n + 1 : ℕ) : ℝ) * (g.β * sc.T * R₀) + 2000 * ((g.K * sc.n + 1 : ℕ) : ℝ) *
        (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) *
        Real.log (2 * (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) / X⁻¹)) / (sumDef_210⁻¹ / 10) ^ 3 ≤ sc.ω.Λ := by
    rw [h_le_hyp_4490]
    refine le_trans (convex_measure_le_lem_3846 hT hX h_mem_hyp_1064 hR h_le_hyp_2972 hN1 hN2 (by positivity) h_norm_le_hyp_38 ?_ s2) ?_
    · have : (0 : ℝ) ≤ g.β * sc.T * R₀ := by positivity
      positivity
    · refine le_trans ?_ (le_trans h_step_hyp_61750 (le_trans h_le_hyp_11338 hΛ))
      rw [h_step_hyp_19836]
      have a1 : sc.T ^ 21 ≤ sc.T ^ 40 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
      have a2 : R₀ ^ 3 ≤ R₀ ^ 4 := pow_le_pow_right₀ hR (by norm_num)
      have a3 : X ^ 4 ≤ X ^ 8 := pow_le_pow_right₀ hX1 (by norm_num)
      have : sc.T ^ 21 * R₀ ^ 3 * X ^ 4 ≤ X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by
        calc sc.T ^ 21 * R₀ ^ 3 * X ^ 4 ≤ sc.T ^ 40 * R₀ ^ 4 * X ^ 8 := by gcongr
          _ = X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by ring
      calc g.β * sc.T ^ 21 * R₀ ^ 3 * X ^ 4 = g.β * (sc.T ^ 21 * R₀ ^ 3 * X ^ 4) := by ring
        _ ≤ g.β * (X ^ 8 * R₀ ^ 4 * sc.T ^ 40) := by gcongr
  let cf : Fin g.K × Fin sc.n → ℝ≥0 := fun p =>
    a p.2 (g.β * Real.exp ((((p.1 : ℕ) : ℝ) + 1) * g.η)) - a ((p.2 : ℕ) + 1) (g.β * Real.exp ((((p.1 : ℕ) : ℝ) + 1) * g.η))
  obtain ⟨J₁, -⟩ := CombinatoricsGraphNs232.convex_measure_prop_of_log_card_lem_48 w (Finset.univ : Finset (Fin g.K × Fin sc.n)) (N := g.K * sc.n + 1)
    (by simp) (by omega) (fun p => core_arithmetic_prop_of_matrix_lem ((p.2 : ℕ) + 1) (g.absDef_114 p.1)) cf J (inv_pos.2 h_step_hyp_61424).le
    (fun p _ => convex_measure_lt_of_measurable_lem p.2.2 measurableSet_Ioc) (fun p _ => tsub_le_self.trans (polynomial_rings_lt_lem_106 _ _)) hR
    (by positivity) (inv_pos.2 h_step_hyp_61424) (inv_le_one_of_one_le₀ hX1) (by positivity) rfl h_eq_hyp_8132
  have h_eq_hyp_9734 : (fun m μ => ∑ p ∈ (Finset.univ : Finset (Fin g.K × Fin sc.n)),
      cf p * core_arithmetic_prop_of_matrix_lem ((p.2 : ℕ) + 1) (g.absDef_114 p.1) m μ) = a := by
    funext m μ
    rw [hg.exp_sum_mem_lem_10 ha m μ, Finset.sum_product, Fintype.sum_prod_type]
    simp only [Finset.sum_range]
    rfl
  have J₂ := h_eq_hyp_9734 ▸ J₁
  have h_eq_hyp_2772 : X ^ 4 ≤ (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) := by
    refine le_trans ?_ h_mem_hyp_3552
    rw [h_step_hyp_19836]
    calc X ^ 4 ≤ X ^ 8 * 1 * 1 := by rw [mul_one, mul_one]; exact pow_le_pow_right₀ hX1 (by norm_num)
      _ ≤ X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by gcongr <;> exact one_le_pow₀ (by assumption)
  have h_mem_hyp_4058 : (sc.T ^ (4 * c₁ + 4))⁻¹ = (sumDef_210 ^ 4 * sc.T ^ 4)⁻¹ := by rw [h_step_hyp_47030, ← pow_mul, ← pow_add]; ring_nf
  have hq' : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / q ≤ (X ^ 4)⁻¹ := by
    intro P hP
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
    rw [div_le_iff₀ polynomial_rings_eq_lem_1442, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h_step_hyp_49020 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (sc.computable_exists_lem_38 P hP).2 _
    calc ((P : ℕ) : ℝ) ^ sc.n * X ^ 4 ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) :=
          mul_le_mul h_step_hyp_49020 h_eq_hyp_2772 (by positivity) (by positivity)
      _ ≤ q := hq
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have h_step_hyp_8564 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.prop_fld_2172 P hP
    have hl : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) (sc.computable_exists_lem_38 P hP).2
    exact le_trans (mul_le_mul_of_nonneg_left hl core_arithmetic_le_lem_1142) sc.log_le_fld_60
  have hτ1 : (X ^ 4)⁻¹ ≤ (sc.T ^ (4 * c₁ + 4))⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    rw [h_step_hyp_53260, ← pow_mul]; exact pow_le_pow_right₀ val_fld_5822 (by omega)
  have hτ2 : 2 * (sc.T ^ (4 * c₁ + 4))⁻¹ ≤ 1 := by
    have : (2 : ℝ) ≤ sc.T ^ (4 * c₁ + 4) := le_trans (by linarith) (le_self_pow₀ val_fld_5822 (by omega))
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact this
  obtain ⟨tensorLiouvilleDef_34, -⟩ := CombinatoricsGraphNs232.ArtinGaloisNs814.convex_measure_le_lem_586 w J₂ ha polynomial_rings_lt_lem_106 hτ1 hτ2 hq' hh
  have hk := convex_measure_le_lem_402 hT h_mem_hyp_1064
  rw [← h_mem_hyp_4058] at hk
  rw [h_le_hyp_4490] at tensorLiouvilleDef_34
  refine Exists.elim (CombinatoricsGraphNs232.ArtinGaloisNs814.mono w tensorLiouvilleDef_34 (R' := sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40))
    (B' := g.β * sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40)) (e' := (sc.T ^ c₁)⁻¹) (ε' := (sc.T ^ c₁)⁻¹)
    ?_ ?_ ?_ le_rfl ?_) fun h_step_hyp_52580 _ => ⟨h_step_hyp_52580⟩
  · refine le_trans s1 ?_
    rw [h_step_hyp_19836]
    have val_fld_2864 : (0 : ℝ) ≤ sc.T := by linarith
    have h1 : sc.T ^ 3 ≤ sc.T ^ 40 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
    have h2 : R₀ ≤ R₀ ^ 4 := by simpa using pow_le_pow_right₀ hR (show 1 ≤ 4 by norm_num)
    have h3 : (1 : ℝ) ≤ X ^ 8 := one_le_pow₀ hX1
    have h4 : R₀ ≤ R₀ ^ 4 * X ^ 8 := le_trans h2 (le_mul_of_one_le_right (by positivity) h3)
    calc sc.T ^ 3 * R₀ ≤ sc.T ^ 40 * (R₀ ^ 4 * X ^ 8) := mul_le_mul h1 h4 (by linarith) (pow_nonneg val_fld_2864 _)
      _ = X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by ring
  · refine le_trans s2 ?_
    rw [h_step_hyp_19836]
    have val_fld_2864 : (0 : ℝ) ≤ sc.T := by linarith
    have hβ : 0 ≤ g.β := g.val_fld_5168.le
    have h1 : sc.T ^ 10 ≤ sc.T ^ 40 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
    have h2 : R₀ ^ 2 ≤ R₀ ^ 4 := pow_le_pow_right₀ hR (by norm_num)
    have h3 : X ≤ X ^ 8 := by simpa using pow_le_pow_right₀ hX1 (show 1 ≤ 8 by norm_num)
    have h_le_hyp_668 : 0 ≤ R₀ ^ 2 := by positivity
    have h_step_hyp_61424 : 0 ≤ X := by linarith
    have hA : 0 ≤ g.β * sc.T ^ 40 := mul_nonneg hβ (pow_nonneg val_fld_2864 _)
    have hB : 0 ≤ g.β * sc.T ^ 40 * R₀ ^ 4 := mul_nonneg hA (by positivity)
    calc g.β * sc.T ^ 10 * R₀ ^ 2 * X ≤ g.β * sc.T ^ 40 * R₀ ^ 4 * X ^ 8 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 hβ) h2 h_le_hyp_668 hA) h3 h_step_hyp_61424 hB
      _ = g.β * (X ^ 8 * R₀ ^ 4 * sc.T ^ 40) := by ring
  · linarith
  · linarith

theorem log_card_le_of_galois_lem (h : IsExpGaloisExistsPred) : ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (T' : ℝ), sc.T ≤ T' →
    T'⁻¹ ≤ sc.e → ArtinGaloisNs1314 c sc g T' → (g.β * T') ^ c ≤ sc.G → sc.τ ≤ (T' ^ c)⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], ConvexMeasureNs1910 sc.n a → g.CoreArithmeticNs2604 a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * T') ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T → Nonempty (w.ConvexMeasureNs1206 sc q a) :=
  exp_le_lem_168 h

end AnalyticZeroFree
