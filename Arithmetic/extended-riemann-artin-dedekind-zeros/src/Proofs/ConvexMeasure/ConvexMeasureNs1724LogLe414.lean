module

public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasure1146

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1724

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

theorem log_le_lem_414 (hH : IsExpGaloisExistsPred) (a : ℕ) :
    ∃ cF : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ArtinGaloisNs1314 cF sc g sc.T →
      (g.β * sc.T) ^ cF ≤ sc.G → sc.e = (sc.T ^ a)⁻¹ → g.β⁻¹ ≤ sc.τ →
      ∀ (b : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], ConvexMeasureNs1910 sc.n b → g.CoreArithmeticNs2604 b → (∀ m μ, b m μ ≤ 1) →
        sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ q → Real.log q ≤ sc.T → Nonempty (w.ConvexMeasureNs1206 sc q b) := by
  obtain ⟨cH, hS⟩ := hH a
  refine ⟨cH + 40, ?_⟩
  intro w sc g hW hG he h_mem_hyp_2884 b q _ hb h_mem_hyp_1824 hle prod_prop_lem h_log_hyp_70
  have h_le_hyp_13692 : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  have val_fld_2864 : 0 < sc.T := by linarith
  obtain ⟨-, h_le_hyp_7728, h_step_hyp_61750, hlo, -, -, -, -⟩ := id hW
  have h_le_hyp_2972 : 1 < g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < sc.T) (by omega)).trans_le h_step_hyp_61750
  have h_mem_hyp_3552 : 1 < g.β * sc.T := by nlinarith
  have h_le_hyp_4640 : 0 < g.β * sc.T := by linarith
  have h_step_hyp_51980 : (g.β * sc.T) ^ cH ≤ (g.β * sc.T) ^ (cH + 40) := pow_le_pow_right₀ h_mem_hyp_3552.le (by omega)
  have mvpolyPolyIdealDef_116 : sc.T ^ cH ≤ sc.T ^ (cH + 40) := pow_le_pow_right₀ val_fld_5822 (by omega)
  have h_step_hyp_14712 : sc.T ^ (cH + 40) ≤ (g.β * sc.T) ^ (cH + 40) :=
    pow_le_pow_left₀ val_fld_2864.le (le_mul_of_one_le_left val_fld_2864.le h_le_hyp_2972.le) _
  obtain ⟨P, hP⟩ :=
    Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.artin_galois_eq_of_sum_lem_26]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.computable_exists_lem_38 P hP).2
  have hW' : ArtinGaloisNs1314 cH sc g sc.T := ArtinGaloisNs1314.convex_measure_prop_lem_1146 hW val_fld_5822 (by omega)
  have h_mem_hyp_784 : sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ q :=
    (mul_le_mul_of_nonneg_left h_step_hyp_51980 (pow_nonneg hY _)).trans prod_prop_lem
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have hq' : (q : ℝ) ≤ Real.exp sc.T := (Real.log_le_iff_le_exp polynomial_rings_eq_lem_1442).1 h_log_hyp_70
  obtain ⟨J⟩ := hS w sc g hW' b q hb h_mem_hyp_1824 hle h_mem_hyp_784 hq'
  have hR : sc.T ^ cH ≤ sc.G := mvpolyPolyIdealDef_116.trans (h_step_hyp_14712.trans hG)
  have hB : g.β * sc.T ^ cH ≤ sc.G := by
    refine le_trans ?_ hG
    rw [mul_pow]
    exact mul_le_mul (le_self_pow₀ h_le_hyp_2972.le (by omega)) mvpolyPolyIdealDef_116 (by positivity) (by positivity)
  have matrix_linear_eq_zero_lem_1192 : (sc.T ^ a)⁻¹ ≤ sc.e := he.ge
  have hτ : sc.τ ≤ (sc.T ^ (4 * a + 4))⁻¹ := by
    have h1 := sc.prop_fld_2020
    rw [he] at h1
    have h2 : ((sc.T ^ a)⁻¹ / sc.T) ^ 4 = (sc.T ^ (4 * a + 4))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
      congr 2
      ring
    rwa [h2] at h1
  obtain ⟨J', -⟩ := CombinatoricsGraphNs232.ArtinGaloisNs814.mono w J hR hB matrix_linear_eq_zero_lem_1192 hτ matrix_linear_eq_zero_lem_1192
  refine ⟨{ toArtinGaloisNs814 := J', convex_measure_eq_lem_2594 := hb, le_one := hle, supp := ?_, hat := ?_, log_le_fld_12 := h_log_hyp_70 }⟩
  · intro m μ hμ
    obtain ⟨i, hi, h_step_hyp_31552⟩ : ∃ i < g.K, μ ∈ g.absDef_114 i := by
      by_contra coeff_ne_zero_of_val_lem
      push_neg at coeff_ne_zero_of_val_lem
      exact hμ (h_mem_hyp_1824.2 m μ coeff_ne_zero_of_val_lem)
    obtain ⟨h_step_hyp_22498, h_step_hyp_37794⟩ := h_step_hyp_31552
    have hη := g.val_fld_6058
    have e1 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity)
    have e2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) := by
      gcongr
      exact_mod_cast hi
    refine ⟨by nlinarith, ?_⟩
    calc μ ≤ g.β * Real.exp ((i + 1) * g.η) := h_step_hyp_37794
      _ ≤ g.β * sc.T := by gcongr; exact e2.trans h_le_hyp_7728
      _ < (g.β * sc.T) ^ (cH + 40) := lt_self_pow₀ h_mem_hyp_3552 (by omega)
      _ ≤ sc.lo := hlo
  · have h2 : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ (cH + 40) := pow_le_pow_right₀ h_mem_hyp_3552.le (by omega)
    have h_ne_zero_hyp_1696 : 0 < g.β := by linarith
    have h_step_hyp_48100 : 10 * g.β ≤ (g.β * sc.T) ^ (cH + 40) := by
      refine le_trans ?_ h2
      have h_step_hyp_26376 : (10 : ℝ) ≤ sc.T * sc.T := by nlinarith
      calc 10 * g.β = g.β * 10 := by ring
        _ ≤ g.β * (sc.T * sc.T) := mul_le_mul_of_nonneg_left h_step_hyp_26376 h_ne_zero_hyp_1696.le
        _ ≤ (g.β * g.β) * (sc.T * sc.T) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left h_ne_zero_hyp_1696.le h_le_hyp_2972.le) (by positivity)
        _ = (g.β * sc.T) ^ 2 := by ring
    calc 10 * sc.Y ^ sc.n = g.β⁻¹ * (10 * g.β) * sc.Y ^ sc.n := by field_simp
      _ ≤ g.β⁻¹ * (g.β * sc.T) ^ (cH + 40) * sc.Y ^ sc.n := by gcongr
      _ = g.β⁻¹ * (sc.Y ^ sc.n * (g.β * sc.T) ^ (cH + 40)) := by ring
      _ ≤ sc.τ * q := mul_le_mul h_mem_hyp_2884 prod_prop_lem (by positivity) sc.core_arithmetic_lt_lem_244.le

end ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1724
