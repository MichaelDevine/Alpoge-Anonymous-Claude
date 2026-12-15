module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart97
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1034
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Zmod44
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart45
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticNe
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1452
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734]
  {N : ℕ} [NeZero N] {AlgebraicNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]

namespace ArtinGaloisNs1048

theorem exp_le_of_log_lem_10 {c c' : ℕ} (hc : 2000 * (c' + 100) ≤ c) : (62 + (c' + 7)) * 90 ≤ c := by
  have h1 : 62 + (c' + 7) ≤ c' + 100 := by
    rw [Nat.add_comm 62 (c' + 7), Nat.add_assoc]; exact Nat.add_le_add_left (by norm_num) c'
  have h2 : (62 + (c' + 7)) * 90 ≤ (c' + 100) * 2000 := Nat.mul_le_mul h1 (by norm_num)
  exact h2.trans (by rw [Nat.mul_comm]; exact hc)

theorem convex_measure_le_lem_568 {T β R₀ IsCoreArithmeticLePred110 : ℝ} {c c' : ℕ} (hT : 100 ≤ T) (h_le_hyp_2972 : 1 ≤ β) (h_le_hyp_758 : IsCoreArithmeticLePred110 + 2 ≤ T ^ 62)
    (core_arithmetic_exists_lem_758 : 0 ≤ IsCoreArithmeticLePred110) (h_step_hyp_14068 : 0 ≤ R₀) (h_le_hyp_8592 : R₀ ≤ 3 * β * T ^ 6) (hc : 2000 * (c' + 100) ≤ c) :
    ((IsCoreArithmeticLePred110 + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100)) ^ 90 ≤ (β * T) ^ c := by
  have matrix_linear_eq_lem_5150 : (62 + (c' + 7)) * 90 ≤ c := exp_le_of_log_lem_10 hc
  have core_arithmetic_eq_lem_23628 : 6 ≤ c' + 6 := Nat.le_add_left 6 c'
  have h_ne_zero_hyp_922 : c' ≤ c' + 6 := Nat.le_add_right c' 6
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have h_le_hyp_5008 : 1 ≤ β * T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have h_le_hyp_286 : T ≤ β * T := le_mul_of_one_le_left val_fld_2864.le h_le_hyp_2972
  have h_step_hyp_45552 : β ^ 6 * T ^ 6 = (β * T) ^ 6 := by ring
  have h_le_hyp_15356 : β ≤ β ^ 6 := le_self_pow₀ h_le_hyp_2972 (by norm_num)
  have h_le_hyp_7880 : β ^ 2 ≤ β ^ 6 := pow_le_pow_right₀ h_le_hyp_2972 (by norm_num)
  have val_fld_1694 : 0 < T ^ 6 := by positivity
  have hA : (β * T ^ 2) ^ 2 * T ^ 2 ≤ (β * T) ^ 6 := by
    rw [← h_step_hyp_45552]
    have : (β * T ^ 2) ^ 2 * T ^ 2 = β ^ 2 * T ^ 6 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h_le_hyp_7880 val_fld_1694.le
  have hR : R₀ ≤ 3 * (β * T) ^ 6 := by
    have : 3 * β * T ^ 6 ≤ 3 * (β * T) ^ 6 := by
      rw [← h_step_hyp_45552, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_le_hyp_15356 val_fld_1694.le) (by norm_num)
    exact h_le_hyp_8592.trans this
  have h_val_hyp_146 : (1 : ℝ) ≤ (β * T) ^ 6 := one_le_pow₀ h_le_hyp_5008
  have h_le_hyp_1748 : β * T ≤ (β * T) ^ 6 := le_self_pow₀ h_le_hyp_5008 (by norm_num)
  have h_le_hyp_4154 : (β * T) ^ 6 ≤ (β * T) ^ (c' + 6) := pow_le_pow_right₀ h_le_hyp_5008 core_arithmetic_eq_lem_23628
  have hpc : (β * T) ^ c' ≤ (β * T) ^ (c' + 6) := pow_le_pow_right₀ h_le_hyp_5008 h_ne_zero_hyp_922
  have h_le_hyp_1826 : (β * T) ^ (c' + 7) = (β * T) ^ (c' + 6) * (β * T) := pow_succ _ _
  have hS : ((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100 ≤ (β * T) ^ (c' + 7) := by
    have h_dvd_hyp_98 : 8 * (β * T) ^ (c' + 6) ≤ (β * T) ^ (c' + 6) * (β * T) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [h_le_hyp_1826]; linarith
  have hS0 : 0 ≤ ((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100 := by positivity
  have h_le_hyp_9036 : IsCoreArithmeticLePred110 + 2 ≤ (β * T) ^ 62 := h_le_hyp_758.trans (pow_le_pow_left₀ val_fld_2864.le h_le_hyp_286 62)
  have mvpoly_poly_tot_deg_le_lem_206 : (IsCoreArithmeticLePred110 + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100) ≤
      (β * T) ^ (62 + (c' + 7)) := by
    rw [pow_add]; exact mul_le_mul h_le_hyp_9036 hS hS0 (by positivity)
  calc _ ≤ ((β * T) ^ (62 + (c' + 7))) ^ 90 := pow_le_pow_left₀ (by positivity) mvpoly_poly_tot_deg_le_lem_206 90
    _ = (β * T) ^ ((62 + (c' + 7)) * 90) := (pow_mul _ _ _).symm
    _ ≤ (β * T) ^ c := pow_le_pow_right₀ h_le_hyp_5008 matrix_linear_eq_lem_5150

theorem norm_le_of_poly_log_height_lem {T e τ : ℝ} {c : ℕ} (hT : 100 ≤ T) (he0 : 0 < e) (h_ideal_eq_hyp_18 : e ≤ 1 / T) (he : e ≤ (T ^ c)⁻¹)
    (hτ : τ ≤ (e / T) ^ 4) (hc : 900 ≤ c) : τ / 4 ≤ (T ^ 900)⁻¹ := by
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have h_ideal_le_hyp_20 : 1 / T ≤ 1 := by rw [div_le_one val_fld_2864]; exact val_fld_5822
  have h_le_hyp_7270 : e / T ≤ 1 := (div_le_self he0.le val_fld_5822).trans (h_ideal_eq_hyp_18.trans h_ideal_le_hyp_20)
  have h1 : (e / T) ^ 4 ≤ e / T := pow_le_of_le_one (by positivity) h_le_hyp_7270 (by norm_num)
  have h2 : e / T ≤ e := div_le_self he0.le val_fld_5822
  have h3 : (T ^ c)⁻¹ ≤ (T ^ 900)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 hc)
  linarith

theorem artin_galois_le_lem_2108 {T x : ℝ} (hT : 100 ≤ T) (hx : x ≤ T) : 8 * x * (T ^ 900)⁻¹ ≤ 1 / 2 := by
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have h_le_hyp_10076 : 16 * T ≤ T ^ 900 :=
    calc 16 * T ≤ T * T := mul_le_mul_of_nonneg_right (by linarith) val_fld_2864.le
      _ = T ^ 2 := (_root_.sq T).symm
      _ ≤ T ^ 900 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have hp0 : 0 < T ^ 900 := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ hp0]
  linarith

theorem artin_galois_le_lem_456 {T IsCoreArithmeticLePred110 : ℝ} (hT : 100 ≤ T) (h_le_hyp_1204 : IsCoreArithmeticLePred110 ≤ T ^ 61) : IsCoreArithmeticLePred110 + 2 ≤ T ^ 62 := by
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have h1 : 100 * T ^ 61 ≤ T ^ 62 := by
    rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hT (by positivity)
  have h2 : (1 : ℝ) ≤ T ^ 61 := one_le_pow₀ (by linarith)
  linarith

theorem convex_measure_prop_of_matrix_sum_lem {T IsCoreArithmeticLePred110 : ℝ} (hT : 100 ≤ T) (h_le_hyp_758 : IsCoreArithmeticLePred110 + 2 ≤ T ^ 62) : (IsCoreArithmeticLePred110 + 2) * (T ^ 190)⁻¹ ≤ 1 / 2 := by
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have hp0 : 0 < T ^ 190 := by positivity
  have h_log_le_hyp_420 : 100 ≤ T ^ 128 := hT.trans (le_self_pow₀ val_fld_5822 (by norm_num))
  have hsplit : T ^ 190 = T ^ 62 * T ^ 128 := by rw [← pow_add]
  have h_le_hyp_9790 : 2 * T ^ 62 ≤ T ^ 190 := by
    rw [hsplit]
    calc 2 * T ^ 62 ≤ T ^ 128 * T ^ 62 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = T ^ 62 * T ^ 128 := mul_comm _ _
  rw [← div_eq_mul_inv, div_le_iff₀ hp0]
  linarith

theorem log_abs_le_lem_194 {T x : ℝ} (hT : 100 ≤ T) (hx : 1 + |x| ≤ T ^ 62) : Real.log (1 + |x|) ≤ T ^ 2 := by
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have hpos : 0 < 1 + |x| := by positivity
  calc Real.log (1 + |x|) ≤ Real.log (T ^ 62) := Real.log_le_log hpos hx
    _ = 62 * Real.log T := by rw [Real.log_pow]; norm_num
    _ ≤ 62 * T := by have := Real.log_le_sub_one_of_pos val_fld_2864; linarith
    _ ≤ T * T := mul_le_mul_of_nonneg_right (by linarith) val_fld_2864.le
    _ = T ^ 2 := (_root_.sq T).symm

end ArtinGaloisNs1048

open Classical in
theorem artin_galois_prop_of_inj_lem_36 {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (h_card_lt_hyp : w.ArtinGaloisNs1530 c sc g)
    (MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) (cN : Fin k → ℤ)
    (hinj : Function.Injective cN) (hrange : ∀ v, -((k : ℤ) + 2) ≤ cN v ∧ cN v ≤ -1) (D : ConvexMeasureNs2026.Data2 w.W.M k)
    (hg : ∀ v, D.g v = toF (coreArithmeticDef_198 ((cN v : ℤ) : 𝓞 L))) (hR : ∀ v, D.R v = MatrixLinearNs2022.R₀) (hfin : ∀ v, w.ConvexMeasureReductionNs2 (D.z v))
    (hD : ∀ v, w.height_2 (D.z v) ≤ (g.β * sc.T) ^ c')
    (val_fld_5684 : ∀ v, sc.ω.ConvexMeasureNs2124 (sc.T ^ 190)⁻¹ fun P =>
      ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sc.n), w.IsPrimeZmodPropPred2 P sc.n (sc.τ / 4) E MatrixLinearNs2022.V →
        dist (w.zmodZmodDef P (D.z v)) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n MatrixLinearNs2022.b
          (zmodZmodDef_24 E (none, MatrixLinearNs2022.τ) (some (.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ) (cN v : ZMod ((P : ℕ) ^ sc.n)))) ≤
          g.β * (sc.T ^ 190)⁻¹) :
    ArtinGaloisStruct308 w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) ((g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + MatrixLinearNs2022.R₀) ((g.β * sc.T) ^ c') MatrixLinearNs2022.j MatrixLinearNs2022.τ MatrixLinearNs2022.b k MatrixLinearNs2022.V cN D ∧
      (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ sc.T := by
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨⟨he, -⟩, -, h_le_hyp_7728, h_step_hyp_55652, h_le_hyp_10894, h_mem_hyp_2684, -, -, -⟩ := h_card_lt_hyp.1
  have hω : w.ArtinGaloisNs846 sc.ω := h_card_lt_hyp.2.2.1.artin_galois_le_lem_506
  have h_le_hyp_13716 : w.artinGaloisDef_1328 ^ 10 ≤ sc.T := h_card_lt_hyp.2.2.2
  have norm_le_lem_26 : 2 ≤ c := by omega
  have h_le_hyp_15352 : 62 ≤ c := by omega
  have h_le_hyp_11786 : 200 ≤ c := by omega
  have h_le_hyp_14534 : 900 ≤ c := by omega
  have hc1 : 1 < c := by omega
  have h_ne_zero_hyp_1696 : 0 < g.β := g.val_fld_5168
  have h_le_hyp_2972 : 1 ≤ g.β := (one_le_pow₀ val_fld_5822).trans h_step_hyp_55652
  have h_le_hyp_5008 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have h_le_hyp_13260 : 0 < MatrixLinearNs2022.MatrixLinearNs298 := lt_of_lt_of_le h_ne_zero_hyp_1696 MatrixLinearNs2022.prop_fld_398
  have h_le_hyp_890 : sc.T ^ 60 ≤ k := hk ▸ Nat.le_ceil _
  have h_le_hyp_1204 : (k : ℝ) ≤ sc.T ^ 61 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ sc.T ^ 60)
    have h2 : 100 * sc.T ^ 60 ≤ sc.T ^ 61 := by
      rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hT (by positivity)
    have h3 : (1 : ℝ) ≤ sc.T ^ 60 := one_le_pow₀ val_fld_5822
    rw [hk]; linarith only [h1, h2, h3]
  have prop_fld_1940 : 3 ≤ k := by
    have h1 : sc.T ≤ sc.T ^ 60 := le_self_pow₀ val_fld_5822 (by norm_num)
    have : (3 : ℝ) ≤ k := by linarith only [h1, h_le_hyp_890, hT]
    exact_mod_cast this
  have core_arithmetic_exists_lem_758 : 0 < k := by omega
  have h_le_hyp_758 : (k : ℝ) + 2 ≤ sc.T ^ 62 := ArtinGaloisNs1048.artin_galois_le_lem_456 hT h_le_hyp_1204
  have h_le_hyp_238 : sc.T ^ 62 ≤ (g.β * sc.T) ^ c :=
    (pow_le_pow_left₀ val_fld_2864.le (le_mul_of_one_le_left val_fld_2864.le h_le_hyp_2972) 62).trans (pow_le_pow_right₀ h_le_hyp_5008 h_le_hyp_15352)
  have hhi : 2 * g.β * sc.T ≤ g.β * sc.T ^ 2 := by
    have : 2 * sc.T ≤ sc.T * sc.T := mul_le_mul_of_nonneg_right (by linarith) val_fld_2864.le
    have h := mul_le_mul_of_nonneg_left this h_ne_zero_hyp_1696.le
    rw [_root_.sq]; linarith
  obtain ⟨-, -, -, -, -, h_le_hyp_8592, core_arithmetic_eq_lem_1694, -, -⟩ := AnalyticZeroFree.CoreArithmeticNs3166.core_arithmetic_le_lem_5766 (c := c) (k := k) (hi := 2 * g.β * sc.T)
    h_le_hyp_11786 hT h_step_hyp_55652 h_le_hyp_13260.le MatrixLinearNs2022.prop_fld_672 sc.polynomial_rings_lt_lem_40 he hhi h_le_hyp_890
  have h_exp_hyp_90 : g.β * Real.exp (g.K * g.η) < sc.lo := by
    have h1 : 1 < g.β * sc.T := one_lt_mul_of_le_of_lt h_le_hyp_2972 (by linarith)
    calc g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left h_le_hyp_7728 h_ne_zero_hyp_1696.le
      _ < (g.β * sc.T) ^ c := lt_self_pow₀ h1 hc1
      _ ≤ sc.lo := h_le_hyp_10894
  have mvpoly_poly_supp_mem_lem_114 := AnalyticZeroFree.core_arithmetic_ne_zero_of_exp_lem MatrixLinearNs2022.convex_measure_eq_lem_2594 MatrixLinearNs2022.prop_fld_2110 MatrixLinearNs2022.le_one (h_le_hyp_13120 := sc.lo) h_le_hyp_13260.le h_le_hyp_2972 h_exp_hyp_90
  have h_step_hyp_51922 := AnalyticZeroFree.core_arithmetic_ne_zero_of_exp_lem MatrixLinearNs2022.convex_measure_eq_lem_2594 MatrixLinearNs2022.prop_fld_2110 MatrixLinearNs2022.le_one (h_le_hyp_13120 := g.β * sc.T + 1) (MatrixLinearNs298 := 1) zero_le_one h_le_hyp_2972
    (by have := mul_le_mul_of_nonneg_left h_le_hyp_7728 h_ne_zero_hyp_1696.le; linarith)
  have h_step_hyp_40732 : ∀ α m μ, MatrixLinearNs2022.a α m μ ≠ 0 → μ < g.β * sc.T + 1 := by
    intro α m μ coeff_ne_zero_of_val_lem
    refine (h_step_hyp_51922.2.2 α m μ ?_).2
    show (1 : ℝ).toNNReal * MatrixLinearNs2022.a α m μ ≠ 0
    simpa using coeff_ne_zero_of_val_lem
  have h_step_hyp_61298 : ∀ m μ, (MatrixLinearNs2022.a (none, MatrixLinearNs2022.τ) m μ : ℝ) - MatrixLinearNs2022.a (some (.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ) m μ ≠ 0 →
      (0 ≤ μ ∧ μ ≤ 2 * g.β * sc.T) ∧
        g.β / sc.T ^ 2 ≤ MatrixLinearNs2022.MatrixLinearNs298 * ((MatrixLinearNs2022.a (none, MatrixLinearNs2022.τ) m μ : ℝ) - MatrixLinearNs2022.a (some (.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ) m μ) ∧
        MatrixLinearNs2022.MatrixLinearNs298 * ((MatrixLinearNs2022.a (none, MatrixLinearNs2022.τ) m μ : ℝ) - MatrixLinearNs2022.a (some (.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ) m μ) ≤ μ := by
    intro m μ coeff_ne_zero_of_val_lem
    obtain ⟨h1, h2⟩ := MatrixLinearNs2022.abelian_heights_eq_lem_3072 m μ coeff_ne_zero_of_val_lem
    have hμ : μ < g.β * sc.T + 1 := by
      by_cases ha : MatrixLinearNs2022.a (none, MatrixLinearNs2022.τ) m μ = 0
      · have hb : MatrixLinearNs2022.a (some (.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ) m μ ≠ 0 := by
          intro hb; apply coeff_ne_zero_of_val_lem; rw [ha, hb]; simp
        exact h_step_hyp_40732 _ m μ hb
      · exact h_step_hyp_40732 _ m μ ha
    have : 0 < g.β / sc.T ^ 2 := by positivity
    exact ⟨⟨by linarith, by linarith⟩, h1, h2⟩
  have hsg := AnalyticZeroFree.core_arithmetic_le_lem_4982 (n := sc.n) (i := ((none : Option (σ₀ ⊕ σ₁)), MatrixLinearNs2022.τ))
    (j := (some (Sum.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ)) (MatrixLinearNs540 := g.β * sc.T ^ 2) (lo := 0) (hi := 2 * g.β * sc.T) h_le_hyp_13260 hhi
    core_arithmetic_exists_lem_758 core_arithmetic_eq_lem_1694 MatrixLinearNs2022.int h_step_hyp_61298
  have h_finrank_hyp_70 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ sc.T := by
    have hd : (Fintype.card w.D : ℝ) = Module.finrank ℚ L := by
      exact_mod_cast (Module.finrank_eq_card_basis w.b).symm
    have hg' : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
      rw [Fintype.card_eq_nat_card]; exact IsGalois.card_aut_eq_finrank ℚ L
    rw [Fintype.card_prod, Nat.cast_mul, hg', ← hd, mul_comm]
    exact MatrixLinearNs2022.card
  have prop_fld_806 : (100 : ℝ) ≤ g.β * sc.T ^ 2 := by
    have h1 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ val_fld_5822 (by norm_num)
    have h2 : sc.T ^ 2 ≤ g.β * sc.T ^ 2 := le_mul_of_one_le_left (by positivity) h_le_hyp_2972
    linarith
  have prop_fld_2334 : sc.ω.ConvexMeasureNs2124 (sc.T ^ 190)⁻¹ fun P => Function.Injective fun v => (cN v : ZMod P) := by
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono _ (ConvexMeasureNs10.matrix_linear_eq_lem_1110 _ fun P hP => ?_) (by positivity) fun _ _ h => h
    intro v v' h_eq_hyp_9068
    have h_lt_hyp_416 : sc.lo ≤ (P : ℝ) := (sc.computable_exists_lem_38 P hP).1
    have primeZmodDef_58 : (k : ℝ) + 2 < ((P : ℕ) : ℝ) := by
      have h1 : sc.T ^ 62 < (g.β * sc.T) ^ c + 1 := by linarith
      have : (k : ℝ) + 2 < sc.lo + 1 := by linarith
      have h_le_hyp_9790 : (k : ℝ) + 2 < sc.T ^ 62 + 1 := by linarith
      have hlo : sc.T ^ 62 ≤ sc.lo := h_le_hyp_238.trans h_le_hyp_10894
      have h_le_hyp_2038 : (k : ℝ) + 2 ≤ sc.lo := h_le_hyp_758.trans hlo
      have h_le_hyp_6212 : (k : ℝ) + 2 < (k : ℝ) + 3 := by linarith
      have h_le_hyp_7428 : (k : ℝ) + 3 ≤ sc.T ^ 62 := by
        have h1 : 100 * sc.T ^ 61 ≤ sc.T ^ 62 := by
          rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hT (by positivity)
        have h2 : (1 : ℝ) ≤ sc.T ^ 61 := one_le_pow₀ val_fld_5822
        linarith
      linarith
    have h_lt_hyp_456 : (k : ℤ) + 2 < ((P : ℕ) : ℤ) := by exact_mod_cast primeZmodDef_58
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h_eq_hyp_9068
    have h0 : cN v' - cN v = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd hd ?_
      obtain ⟨a1, a2⟩ := hrange v
      obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := hrange v'
      rw [abs_lt]; constructor <;> omega
    exact hinj (by omega)
  have diff_on_diff_exists_lem_8 : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ sc.T ^ 2 := by
    intro v
    obtain ⟨h1, h2⟩ := hrange v
    have h_eq_hyp_8490 : -((k : ℝ) + 2) ≤ (cN v : ℝ) := by exact_mod_cast h1
    have h2' : (cN v : ℝ) ≤ -1 := by exact_mod_cast h2
    have habs : |(cN v : ℝ)| ≤ k + 2 := by rw [abs_le]; constructor <;> linarith
    have h_le_hyp_7428 : (k : ℝ) + 3 ≤ sc.T ^ 62 := by
      have h1 : 100 * sc.T ^ 61 ≤ sc.T ^ 62 := by
        rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hT (by positivity)
      have h2 : (1 : ℝ) ≤ sc.T ^ 61 := one_le_pow₀ val_fld_5822
      linarith
    exact ArtinGaloisNs1048.log_abs_le_lem_194 hT (by linarith)
  have prop_fld_2202 : w.artinGaloisDef_1328 ≤ sc.T := by
    by_cases h : 1 ≤ w.artinGaloisDef_1328
    · exact (le_self_pow₀ h (by norm_num)).trans h_le_hyp_13716
    · push Not at h; linarith
  have hn : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T := by
    intro P hP
    have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.prop.pos
    calc sc.n * Real.log P ≤ sc.n * Real.log sc.Y :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hP0 (sc.computable_exists_lem_38 P hP).2) (Nat.cast_nonneg _)
      _ ≤ sc.T := sc.log_le_fld_60
  have hV : ∀ α, Loc (MatrixLinearNs2022.V α) := by
    intro α
    cases α with
    | none => exact w.card_eq_lem_284 1 (X := MatrixLinearNs2022.X) (MatrixLinearNs2022.deriv_norm_eventually_lem.1.comp Prod.fst)
    | some γ => exact w.card_eq_lem_284 1 (MatrixLinearNs2022.prop_fld_380 γ).1
  have heq : ∀ τ', τ' ≠ MatrixLinearNs2022.τ → MatrixLinearNs2022.b (none, τ') = MatrixLinearNs2022.b (some (.inr MatrixLinearNs2022.j), τ') := by
    intro τ' h
    show (fun m μ => MatrixLinearNs2022.MatrixLinearNs298.toNNReal * MatrixLinearNs2022.a (none, τ') m μ) =
      fun m μ => MatrixLinearNs2022.MatrixLinearNs298.toNNReal * MatrixLinearNs2022.a (some (.inr MatrixLinearNs2022.j), τ') m μ
    rw [MatrixLinearNs2022.eq τ' h]
  have h_supp_mem_hyp_58 : ∀ v, (D.R v : ℝ) ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + MatrixLinearNs2022.R₀ := by
    intro v
    rw [hR v]; have : 0 ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 := by positivity
    linarith
  have he₁ : g.β * (sc.T ^ 190)⁻¹ ≤ g.β * sc.T ^ 2 :=
    mul_le_mul_of_nonneg_left ((inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822)).trans (one_le_pow₀ val_fld_5822)) h_ne_zero_hyp_1696.le
  have prop_fld_186 : (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + MatrixLinearNs2022.R₀ := by
    have := Nat.cast_nonneg (α := ℝ) MatrixLinearNs2022.R₀; linarith
  have hτ : 0 ≤ sc.τ / 4 := by have := sc.core_arithmetic_lt_lem_244; linarith
  have prop_fld_1744 := ArtinGaloisNs1048.norm_le_of_poly_log_height_lem hT sc.polynomial_rings_lt_lem_40 sc.tot_deg_le_lem_36 he sc.prop_fld_2020 h_le_hyp_14534
  exact ⟨{
    hT := hT
    hn := hn
    hcard := MatrixLinearNs2022.card
    hb := mvpoly_poly_supp_mem_lem_114.1
    prop_fld_806 := prop_fld_806
    val_fld_3706 := fun i m μ => (mvpoly_poly_supp_mem_lem_114.2.1 i m μ).trans MatrixLinearNs2022.prop_fld_672
    he₁ := he₁
    prop_fld_186 := prop_fld_186
    hsupp := mvpoly_poly_supp_mem_lem_114.2.2
    prop_fld_2134 := fun P hP => (sc.computable_exists_lem_38 P hP).1
    hint := hsg.1
    hk := prop_fld_1940
    val_fld_2332 := hsg.2.2
    heq := heq
    hV := hV
    hω := hω
    prop_fld_2202 := prop_fld_2202
    prop_fld_166 := CombinatoricsGraphNs232.zmod_prop_lem_14 norm_le_lem_26 h_card_lt_hyp hω MatrixLinearNs2022
    hτ := hτ
    prop_fld_1744 := prop_fld_1744
    card_fld := ArtinGaloisNs1048.artin_galois_le_lem_2108 hT h_finrank_hyp_70
    hc := hinj
    hneg := hrange
    diff_on_diff_exists_lem_8 := diff_on_diff_exists_lem_8
    prop_fld_2334 := prop_fld_2334
    hg := hg
    hR := h_supp_mem_hyp_58
    hfin := hfin
    hD := hD
    val_fld_5684 := val_fld_5684
    hε := ArtinGaloisNs1048.convex_measure_prop_of_matrix_sum_lem hT h_le_hyp_758
    hΛ := (ArtinGaloisNs1048.convex_measure_le_lem_568 hT h_le_hyp_2972 h_le_hyp_758 (Nat.cast_nonneg k) (Nat.cast_nonneg MatrixLinearNs2022.R₀) h_le_hyp_8592 hc).trans h_mem_hyp_2684 }, h_finrank_hyp_70⟩

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1452
