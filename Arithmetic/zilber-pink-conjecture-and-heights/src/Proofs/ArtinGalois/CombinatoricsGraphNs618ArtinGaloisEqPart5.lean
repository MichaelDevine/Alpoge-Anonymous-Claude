module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExpGalois
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExpSqrt
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogSqrtExists
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogExpPrime
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs2920
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart11
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisPrime
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CardLt12
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ArtinGaloisPrime
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618LogExpExists
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart43
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MonoPart2
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Mono

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem artin_galois_eq_lem_1184 (hL : IsLogExpPrimeExistsPred L) (hP : IsLogExpSqrtExistsPred L) (hR : IsLogSqrtExistsPred L) : IsLogGaloisExistsPred L := by
  obtain ⟨h_step_hyp_60430, h_step_hyp_21106, h_step_hyp_15192⟩ := AnalyticZeroFree.Field.Quantitative.artin_galois_le_of_galois_lem_2 L hP
  obtain ⟨h_step_hyp_5368, h_step_hyp_27266, h_le_hyp_15198⟩ := AnalyticZeroFree.Field.Quantitative.artin_galois_le_of_galois_lem_10 L hL hP hR
  have hκ : 10 ≤ max h_step_hyp_60430 h_step_hyp_5368 := le_trans h_step_hyp_21106 (le_max_left _ _)
  obtain ⟨c, c', hc, h_card_lt_hyp⟩ := log_exp_exists_lem (max h_step_hyp_60430 h_step_hyp_5368) hκ
  have h_ideal_norm_ideal_lt_hyp_12 : 0 < (c' + 1) * max h_step_hyp_60430 h_step_hyp_5368 := Nat.mul_pos (Nat.succ_pos _) (by omega)
  have h_step_hyp_47724 : c' ≤ (c' + 1) * max h_step_hyp_60430 h_step_hyp_5368 :=
    le_trans (by omega : c' ≤ (c' + 1) * 1) (Nat.mul_le_mul_left _ (by omega))
  refine ⟨c, (c' + 1) * max h_step_hyp_60430 h_step_hyp_5368, by omega, ?_⟩
  intro w m ℓ sc sc₁ g Lp abs_eq_lem_1044 hℓ hn hn₁ hω₁ hT₁ he₁ hτ₁ hG₁ h_lt_hyp_32 h_eq_hyp_166 h_eq_hyp_9586 h_step_hyp_34260 h_le_hyp_11870 h_log_hyp_74 h_mem_hyp_1648 h_cont_hyp_6 hη
    vr j₀ wd M a h_step_hyp_868 htop hT
  obtain ⟨h_step_hyp_17826, -, h_step_hyp_2068, -⟩ := h_step_hyp_34260
  have h_zmod_mem_hyp : 1 ≤ m := le_trans h_ideal_norm_ideal_lt_hyp_12 abs_eq_lem_1044
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast h_zmod_mem_hyp
  have matrix_eq_lem_588 : (m : ℝ) ^ c' ≤ (m : ℝ) ^ ((c' + 1) * max h_step_hyp_60430 h_step_hyp_5368) := pow_le_pow_right₀ hm1 h_step_hyp_47724
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have h_step_hyp_6722 : ConvexMeasureNs326 c' sc g := ConvexMeasureNs326.mono h_step_hyp_47724 h_step_hyp_17826
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := (one_le_pow₀ val_fld_5822).trans h_step_hyp_6722.2.2.2.1
  have h_le_hyp_5008 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have hmono : ∀ y x : ℝ, 0 ≤ x → y * (g.β * sc.T) ^ ((c' + 1) * max h_step_hyp_60430 h_step_hyp_5368) ≤ x →
      y * (g.β * sc.T) ^ c' ≤ x := by
    intro y x hx hyx
    rcases le_or_gt y 0 with hy | hy
    · nlinarith [pow_nonneg (le_trans zero_le_one h_le_hyp_5008) c']
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_le_hyp_5008 h_step_hyp_47724) hy.le).trans hyx
  have h_step_hyp_56182 : c' ≤ m := h_step_hyp_47724.trans abs_eq_lem_1044
  have val_fld_128 : g.η ≤ ((m : ℝ) ^ c')⁻¹ := hη.trans (inv_anti₀ (by positivity) matrix_eq_lem_588)
  have h_le_hyp_11252 : (m : ℝ) ^ c' ≤ vr := matrix_eq_lem_588.trans h_step_hyp_868
  have hT' : (m : ℝ) ^ c' ≤ sc.T := matrix_eq_lem_588.trans hT
  obtain ⟨h, k, S, G, zmodDef_324, val_fld_3972, hτ, he, h_step_hyp_38868, h_step_hyp_10972⟩ :=
    h_card_lt_hyp m ℓ sc g Lp h_step_hyp_56182 hℓ hn h_eq_hyp_9586 h_step_hyp_6722 h_log_hyp_74 h_mem_hyp_1648 h_cont_hyp_6 val_fld_128 h_le_hyp_11252 htop hT'
  change ConvexMeasureNs680 (max h_step_hyp_60430 h_step_hyp_5368) sc.ω g Lp m h k ⌊sc.lo⌋₊ ℓ S G wd at zmodDef_324
  have hS1 : (1 : ℝ) ≤ S := zmodDef_324.convex_measure_le_lem_1884
  have hSK : S ^ max h_step_hyp_60430 h_step_hyp_5368 ≤ sc.T ^ ((c' + 1) * max h_step_hyp_60430 h_step_hyp_5368) := by
    calc S ^ max h_step_hyp_60430 h_step_hyp_5368 ≤ (S ^ 3) ^ max h_step_hyp_60430 h_step_hyp_5368 :=
          pow_le_pow_left₀ (by linarith) (le_self_pow₀ hS1 (by norm_num)) _
      _ ≤ ((m : ℝ) ^ c') ^ max h_step_hyp_60430 h_step_hyp_5368 := pow_le_pow_left₀ (by positivity) val_fld_3972 _
      _ = (m : ℝ) ^ (c' * max h_step_hyp_60430 h_step_hyp_5368) := by rw [← pow_mul]
      _ ≤ (m : ℝ) ^ ((c' + 1) * max h_step_hyp_60430 h_step_hyp_5368) := pow_le_pow_right₀ hm1 (Nat.mul_le_mul_right _ (by omega))
      _ ≤ sc.T := hT
      _ ≤ sc.T ^ ((c' + 1) * max h_step_hyp_60430 h_step_hyp_5368) := le_self_pow₀ val_fld_5822 h_ideal_norm_ideal_lt_hyp_12.ne'
  have h_step_hyp_20958 : w.ArtinGaloisNs2920 (max h_step_hyp_60430 h_step_hyp_5368) sc.ω g Lp m h k ⌊sc.lo⌋₊ ℓ S G wd :=
    ⟨zmodDef_324, CombinatoricsGraphNs232.ArtinGaloisNs718.mono w (inv_anti₀ (pow_pos (by linarith) _) hSK) h_step_hyp_2068, h_le_hyp_11870⟩
  have val_fld_3422 := h_step_hyp_20958.mono h_step_hyp_21106 (le_max_left _ _)
  have h_eq_hyp_9368 := h_step_hyp_20958.mono h_step_hyp_27266 (le_max_right _ _)
  have hlo : sc.lo = (⌊sc.lo⌋₊ : ℝ) := h_step_hyp_6722.2.2.2.2.2.2.1
  have h_step_hyp_18690 : sc.Y ≤ 4 * (⌊sc.lo⌋₊ : ℝ) := h_eq_hyp_9586.trans_eq (congrArg (fun t => 4 * t) hlo)
  have h_le_hyp_12986 := zmodDef_324.convex_measure_le_lem_4318
  have matrix_linear_eq_zero_lem_508 : 2 ≤ m := by
    have : (2 : ℝ) ≤ m := le_trans (by norm_num) h_le_hyp_12986
    exact_mod_cast this
  have h_deriv_hyp_20 := zmodDef_324.convex_measure_lt_lem_346
  have h_lt_hyp_344 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) h_le_hyp_12986
  have h_card_lt_hyp_24 : 0 < (m : ℝ) ^ 2 * wd := by positivity
  have h_lt_hyp_2154 : 0 < (m : ℝ) * wd := by positivity
  have hj := ConvexMeasureNs680.exp_le_lem_142 g Lp
  have h_le_hyp_3560 := zmodDef_324.prop_fld_920
  have norm_le_lem_26 : 2 ≤ c := by omega
  have h_step_hyp_42758 : ConvexMeasureNs466 (1 / 20) (convexMeasureDef_154 (200 * ℓ) (1 / 20)) :=
    convex_measure_eq_lem_1098 (by norm_num) (by norm_num) (by linarith)
  have hK : 2 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (g.K * g.η) := by
    have := zmodDef_324.top_le; linarith
  obtain ⟨iA, artinGaloisDef_970, hE⟩ := convex_measure_prop_of_exp_lem (A := 2 ^ h) (m := m) (j₀ := g.convexMeasureDef_266 Lp)
    (M := (m : ℝ) * wd) (a := (m : ℝ) ^ 2 * wd) h_step_hyp_42758 g Nat.one_le_two_pow matrix_linear_eq_zero_lem_508 hj zmodDef_324.convex_measure_le_lem_3180
    zmodDef_324.convex_measure_le_lem_472 zmodDef_324.convex_measure_le_lem_788 hK zmodDef_324.prop_fld_1322
  have h_le_hyp_2940 : IsExpSumIntegralLePred g Lp m h ℓ wd iA artinGaloisDef_970 := hE
  have h_step_hyp_15638 := zmodDef_324.exp_eq_lem_44 h_le_hyp_2940.1
  set A := 2 ^ h with h_step_hyp_60346
  set rr : ℕ → ℝ := fun α => g.β * Real.exp (artinGaloisDef_970 α * g.η) / ((m : ℝ) ^ 2 * wd) with h_eq_hyp_2206
  simp only [M, a]
  have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hpc : (200 : ℝ) ≤ ℓ ^ c := le_trans h_le_hyp_3560 (le_self_pow₀ (by linarith) (by omega))
  have hsr : ∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1 = ∑ α : Fin A, (A : ℝ) * rr α :=
    (convex_measure_prop_of_sum_lem_24 (fun p => rr p.1)).trans (by simp)
  have hcard : ((A * A : ℕ) : ℝ) = ∑ _α : Fin A, (A : ℝ) := by simp
  refine ⟨A * A, fun x => rr (finProdFinEquiv.symm x).1, fun x => (convexMeasureDef_330 h_step_hyp_15638 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt), fun x => iA (finProdFinEquiv.symm x).1, fun x => artinGaloisDef_970 (finProdFinEquiv.symm x).1,
    fun x => convexMeasureDef_184 m A wd (rr (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2, IsConvexMeasureLePred10 m,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h_step_hyp_60346]; positivity
  · exact zmodDef_324.convex_measure_le_lem_2352.trans (val_fld_3972.trans matrix_eq_lem_588)
  · have hk := (log_le_lem_1580 h_step_hyp_15638).1
    have diff_on_diff_exists_lem_8 := zmodDef_324.log_le_lem_662 norm_le_lem_26
    have hlm : 0 < Real.log m := Real.log_pos (by linarith)
    calc (m : ℝ) / ℓ ^ c ≤ m / (2000 * Real.log m) :=
          div_le_div_of_nonneg_left h_lt_hyp_344.le (by positivity) diff_on_diff_exists_lem_8
      _ ≤ IsConvexMeasureLePred10 m := hk
  · exact (log_le_lem_1580 h_step_hyp_15638).2
  · intro x
    obtain ⟨hr1, norm_le_lem_480⟩ := h_step_hyp_15638.submodule_exists_lem_2 _ (finProdFinEquiv.symm x).1.isLt
    refine ⟨by linarith, norm_le_lem_480, ?_, h_step_hyp_15638.tiles _ (finProdFinEquiv.symm x).1.isLt⟩
    rw [convex_measure_eq_lem_5272 h_step_hyp_15638 (finProdFinEquiv.symm x).1.isLt]
    exact convex_measure_le_lem_328 h_step_hyp_15638 _ (finProdFinEquiv.symm x).2.isLt
  · intro x
    exact h_step_hyp_15638.top_eq _ (finProdFinEquiv.symm x).1.isLt
  · intro x i h1 h2
    exact convex_measure_eq_lem_3254 h_step_hyp_15638 (finProdFinEquiv.symm x).1.isLt _ h1 h2
  · intro x i hi
    beta_reduce at hi
    obtain ⟨h1, h2, -⟩ := h_step_hyp_15638.tiles _ (finProdFinEquiv.symm x).1.isLt
    show primeDef_182 g Lp m A k wd (rr (finProdFinEquiv.symm x).1) (artinGaloisDef_970 (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2 i = 0
    unfold primeDef_182
    rw [if_neg (by omega), if_neg (by omega)]
  · intro x
    obtain ⟨-, -, h1, h2, -, -⟩ := h_le_hyp_2940.1 _ (finProdFinEquiv.symm x).1.isLt
    have hee := exp_le_lem_476 g
    have h_le_hyp_1580 : (30 : ℝ) ≤ c := by exact_mod_cast (by omega : 30 ≤ c)
    constructor
    · rw [div_le_iff₀ (by linarith)]
      have h3 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ c)
      have h4 := mul_le_mul_of_nonneg_left h_le_hyp_1580 h_lt_hyp_2154.le
      linarith
    · have h3 := mul_le_mul_of_nonneg_left hee (by linarith : (0 : ℝ) ≤ 1.3 * ((m : ℝ) * wd))
      have h4 := mul_le_mul_of_nonneg_right h_le_hyp_1580 h_lt_hyp_2154.le
      linarith
  · intro x
    exact measurable_mono_eq_lem h_step_hyp_15638 _ _
  · intro x μ hμ
    have hμ' : g.convexMeasureDef_266 Lp ≤ μ := hμ
    obtain ⟨h1, h2⟩ := convex_measure_le_lem_2096 h_step_hyp_15638 (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt hμ'
    refine ⟨h1, h2.trans (min_le_min le_rfl ?_)⟩
    have hμp : 0 < μ := lt_of_lt_of_le hj hμ'
    have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (by omega : 1 ≤ c)
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left h_lt_hyp_2154.le hc1) hμp.le
  · intro x μ μ' hμ hμμ'
    exact convex_measure_le_lem_4036 h_step_hyp_15638 (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt hμ hμμ'
  · intro x μ μ' hμ hμμ'
    exact convex_measure_le_lem_2398 h_step_hyp_15638 (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt hμ hμμ'
  · intro x μ hμ hμ'
    exact convex_measure_le_lem_1286 h_step_hyp_15638 (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt hμ hμ'
  · intro μ hμ
    have hμ' : 2 * g.convexMeasureDef_266 Lp ≤ μ := hμ
    constructor
    · have key : ∀ α : Fin A, (A : ℝ) * rr α * IsConvexMeasureLePred10 m * convexMeasureDef_168 (μ / wd) - 200 * A ≤
          ∑ a : Fin A, rr α * convexMeasureDef_184 m A wd (rr α) a (rr α * μ) := by
        intro α
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun a => convexMeasureDef_184 m A wd (rr α) a (rr α * μ))]
        have h1 := sum_le_lem_1136 h_step_hyp_15638 α.isLt hμ'
        obtain ⟨hr1, norm_le_lem_480⟩ := h_step_hyp_15638.submodule_exists_lem_2 _ α.isLt
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ rr α)
        have h3 := mul_le_mul_of_nonneg_right norm_le_lem_480 (by linarith : (0 : ℝ) ≤ 100 * A)
        linarith only [h2, h3]
      have e1 : (∑ α : Fin A, (A : ℝ) * rr α) * IsConvexMeasureLePred10 m * convexMeasureDef_168 (μ / wd) =
          ∑ α : Fin A, (A : ℝ) * rr α * IsConvexMeasureLePred10 m * convexMeasureDef_168 (μ / wd) := by
        rw [Finset.sum_mul, Finset.sum_mul]
      have e2 : (∑ _α : Fin A, (A : ℝ)) * ℓ ^ c = ∑ _α : Fin A, (A : ℝ) * ℓ ^ c := Finset.sum_mul _ _ _
      calc (∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1) * IsConvexMeasureLePred10 m * convexMeasureDef_168 (μ / wd) - ((A * A : ℕ) : ℝ) * ℓ ^ c
          ≤ ∑ α : Fin A, ((A : ℝ) * rr α * IsConvexMeasureLePred10 m * convexMeasureDef_168 (μ / wd) - 200 * A) := by
            rw [hsr, hcard, e1, e2, Finset.sum_sub_distrib]
            exact sub_le_sub le_rfl (Finset.sum_le_sum fun α _ => by linarith only [mul_le_mul_of_nonneg_left hpc h_ne_zero_hyp_1368])
        _ ≤ ∑ α : Fin A, ∑ a : Fin A, rr α * convexMeasureDef_184 m A wd (rr α) a (rr α * μ) :=
            Finset.sum_le_sum fun α _ => key α
        _ = ∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1 * convexMeasureDef_184 m A wd (rr (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2 (rr (finProdFinEquiv.symm x).1 * μ) :=
            (convex_measure_prop_of_sum_lem_24 (fun p => rr p.1 * convexMeasureDef_184 m A wd (rr p.1) p.2 (rr p.1 * μ))).symm
    · have key : ∀ α : Fin A, ∑ a : Fin A, rr α * (convexMeasureDef_330 h_step_hyp_15638 α a α.isLt).IsSumLePred6 (rr α * μ) ≤
          (A : ℝ) * rr α * IsConvexMeasureLePred10 m * convexMeasureDef_168 (μ / wd) + 200 * A := by
        intro α
        rw [← Finset.mul_sum,
          Fin.sum_univ_eq_sum_range (fun a => (convexMeasureDef_330 h_step_hyp_15638 α a α.isLt).IsSumLePred6 (rr α * μ))]
        have h1 := sum_le_lem_480 h_step_hyp_15638 α.isLt hμ'
        obtain ⟨hr1, norm_le_lem_480⟩ := h_step_hyp_15638.submodule_exists_lem_2 _ α.isLt
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ rr α)
        have h3 := mul_le_mul_of_nonneg_right norm_le_lem_480 (by linarith : (0 : ℝ) ≤ 100 * A)
        linarith only [h2, h3]
      have e1 : (∑ α : Fin A, (A : ℝ) * rr α) * IsConvexMeasureLePred10 m * convexMeasureDef_168 (μ / wd) =
          ∑ α : Fin A, (A : ℝ) * rr α * IsConvexMeasureLePred10 m * convexMeasureDef_168 (μ / wd) := by
        rw [Finset.sum_mul, Finset.sum_mul]
      have e2 : (∑ _α : Fin A, (A : ℝ)) * ℓ ^ c = ∑ _α : Fin A, (A : ℝ) * ℓ ^ c := Finset.sum_mul _ _ _
      calc ∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1 * (convexMeasureDef_330 h_step_hyp_15638 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).IsSumLePred6 (rr (finProdFinEquiv.symm x).1 * μ)
          = ∑ α : Fin A, ∑ a : Fin A, rr α * (convexMeasureDef_330 h_step_hyp_15638 α a α.isLt).IsSumLePred6 (rr α * μ) :=
            convex_measure_prop_of_sum_lem_24 (fun p => rr p.1 * (convexMeasureDef_330 h_step_hyp_15638 p.1 p.2 p.1.isLt).IsSumLePred6 (rr p.1 * μ))
        _ ≤ ∑ α : Fin A, ((A : ℝ) * rr α * IsConvexMeasureLePred10 m * convexMeasureDef_168 (μ / wd) + 200 * A) :=
            Finset.sum_le_sum fun α _ => key α
        _ ≤ (∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1) * IsConvexMeasureLePred10 m * convexMeasureDef_168 (μ / wd) + ((A * A : ℕ) : ℝ) * ℓ ^ c := by
            rw [hsr, hcard, e1, e2, Finset.sum_add_distrib]
            exact add_le_add le_rfl (Finset.sum_le_sum fun α _ => by linarith only [mul_le_mul_of_nonneg_left hpc h_ne_zero_hyp_1368])
  · have key : ∀ α : Fin A, ∑ a : Fin A, rr α * ((convexMeasureDef_330 h_step_hyp_15638 α a α.isLt).n : ℝ) ≤
        4 * ((A : ℝ) * rr α) * IsConvexMeasureLePred10 m + 200 * A := by
      intro α
      rw [← Finset.mul_sum]
      have hn' : ∀ a : Fin A, ((convexMeasureDef_330 h_step_hyp_15638 α a α.isLt).n : ℝ) = convexMeasureDef_130 m A k a := fun a => by
        rw [convex_measure_eq_lem_5272 h_step_hyp_15638]
      simp only [hn']
      rw [Fin.sum_univ_eq_sum_range (fun a => (convexMeasureDef_130 m A k a : ℝ))]
      have h1 := sum_le_lem_1194 h_step_hyp_15638
      obtain ⟨hr1, norm_le_lem_480⟩ := h_step_hyp_15638.submodule_exists_lem_2 _ α.isLt
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ rr α)
      have h3 := mul_le_mul_of_nonneg_right norm_le_lem_480 (by linarith : (0 : ℝ) ≤ 100 * A)
      linarith only [h2, h3]
    have e1 : 4 * (∑ α : Fin A, (A : ℝ) * rr α) * IsConvexMeasureLePred10 m =
        ∑ α : Fin A, 4 * ((A : ℝ) * rr α) * IsConvexMeasureLePred10 m := by
      rw [Finset.mul_sum, Finset.sum_mul]
    have e2 : (∑ _α : Fin A, (A : ℝ)) * ℓ ^ c = ∑ _α : Fin A, (A : ℝ) * ℓ ^ c := Finset.sum_mul _ _ _
    calc ∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1 * ((convexMeasureDef_330 h_step_hyp_15638 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n : ℝ)
        = ∑ α : Fin A, ∑ a : Fin A, rr α * ((convexMeasureDef_330 h_step_hyp_15638 α a α.isLt).n : ℝ) :=
          convex_measure_prop_of_sum_lem_24 (fun p => rr p.1 * ((convexMeasureDef_330 h_step_hyp_15638 p.1 p.2 p.1.isLt).n : ℝ))
      _ ≤ ∑ α : Fin A, (4 * ((A : ℝ) * rr α) * IsConvexMeasureLePred10 m + 200 * A) :=
          Finset.sum_le_sum fun α _ => key α
      _ ≤ 4 * (∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1) * IsConvexMeasureLePred10 m + ((A * A : ℕ) : ℝ) * ℓ ^ c := by
          rw [hsr, hcard, e1, e2, Finset.sum_add_distrib]
          exact add_le_add le_rfl (Finset.sum_le_sum fun α _ => by linarith only [mul_le_mul_of_nonneg_left hpc h_ne_zero_hyp_1368])
  · intro h_ne_hyp_348 h_le_hyp_7382 matrix_linear_exists_lem_1364 _ submoduleDef_162 h_step_hyp_45578 h_log_le_hyp_174 hgq prop_fld_1008 JB
    have h_val_le_hyp_12 := hmono _ _ (Nat.cast_nonneg _) h_step_hyp_45578
    have matrix_linear_le_lem_796 := zmodDef_324.convex_measure_le_lem_1112
    have h_eq_hyp_526 := convex_measure_le_lem_162 h_le_hyp_3560 (le_max_left h_step_hyp_60430 h_step_hyp_5368) hκ hc
    have h_eq_hyp_5378 := convex_measure_le_lem_162 h_le_hyp_3560 (le_max_right h_step_hyp_60430 h_step_hyp_5368) hκ hc
    constructor
    · have h_eq_hyp_6070 : ∀ x : Fin (A * A), ConvexMeasureNs1712 h_step_hyp_60430 sc.ω m ℓ S wd 1 (submoduleDef_162 (convexMeasureDef_330 h_step_hyp_15638 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1) := by
        intro x
        obtain ⟨h1, h2, -⟩ := hgq x
        refine (h_step_hyp_10972 _ (by exact_mod_cast hmono _ _ (by positivity) h1) ?_).mono (le_max_left _ _) matrix_linear_le_lem_796
        have h2' : ((submoduleDef_162 (convexMeasureDef_330 h_step_hyp_15638 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1 : ℕ) : ℝ) ≤ matrix_linear_exists_lem_1364 := by exact_mod_cast h2
        exact (Real.log_le_log (by positivity) h2').trans h_log_le_hyp_174
      have matrix_linear_eq_lem_5150 : ∀ x : Fin (A * A), Real.exp ((200 * ℓ) ^ (h_step_hyp_60430 + 3)) ≤ ((submoduleDef_162 (convexMeasureDef_330 h_step_hyp_15638 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1 : ℕ) : ℝ) := by
        intro x
        obtain ⟨-, -, h3⟩ := hgq x
        have : (200 * ℓ) ^ (h_step_hyp_60430 + 3) ≤ ℓ ^ c := by
          have := pow_nonneg (show (0 : ℝ) ≤ 200 * ℓ by linarith) (h_step_hyp_60430 + 3); linarith
        push_cast
        exact (Real.exp_le_exp.2 this).trans h3
      have h_lin_indep_not_hyp : ∀ x x' : Fin (A * A), (finProdFinEquiv.symm x).2 = (finProdFinEquiv.symm x').2 →
          submoduleDef_162 (convexMeasureDef_330 h_step_hyp_15638 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1 = submoduleDef_162 (convexMeasureDef_330 h_step_hyp_15638 (finProdFinEquiv.symm x').1 (finProdFinEquiv.symm x').2 (finProdFinEquiv.symm x').1.isLt).n + 1 := by
        intro x x' hxx'
        rw [convex_measure_eq_lem_5272 h_step_hyp_15638, convex_measure_eq_lem_5272 h_step_hyp_15638, hxx']
      have hPa := h_step_hyp_15192 w sc.ω h_ne_hyp_348 g Lp m h k ⌊sc.lo⌋₊ ℓ S G wd sc₁ iA artinGaloisDef_970 finProdFinEquiv.symm
        (fun x => submoduleDef_162 (convexMeasureDef_330 h_step_hyp_15638 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1) val_fld_3422 h_le_hyp_2940 hω₁ hn₁ (h_lt_hyp_32.trans hlo) (by rw [h_eq_hyp_166]; exact h_step_hyp_18690)
        (by rw [hT₁]; exact val_fld_3972.trans hT') (by rw [hτ₁]; exact hτ) (by rw [he₁]; exact he) h_eq_hyp_6070 matrix_linear_eq_lem_5150 h_lin_indep_not_hyp prop_fld_1008
      intro X hX
      refine CombinatoricsGraphNs232.ConvexMeasureNs14.mono (w := w) (hPa X hX) (val_fld_3972.trans matrix_eq_lem_588) ?_ le_rfl
      refine add_le_add (le_of_eq (Finset.sum_congr rfl ?_)) ?_
      · intro x _
        beta_reduce
        rw [← h_step_hyp_15638.top_eq _ (finProdFinEquiv.symm x).1.isLt]; push_cast; ring
      · rw [Fintype.card_fin]
        calc ((A * A : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ (h_step_hyp_60430 + 3)
            = ((A * A : ℕ) : ℝ) * ((m : ℝ) ^ 2 * wd) * (4 * (200 * ℓ) ^ (h_step_hyp_60430 + 3)) := by ring
          _ ≤ ((A * A : ℕ) : ℝ) * ((m : ℝ) ^ 2 * wd) * ℓ ^ c :=
            mul_le_mul_of_nonneg_left h_eq_hyp_526 (mul_nonneg (Nat.cast_nonneg _) h_card_lt_hyp_24.le)
    · have h_eq_hyp_6070 := (h_step_hyp_38868 matrix_linear_exists_lem_1364 h_val_le_hyp_12 h_log_le_hyp_174).mono (le_max_right _ _) matrix_linear_le_lem_796
      have hPb := h_le_hyp_15198 w sc.ω h_le_hyp_7382 g Lp m h k ⌊sc.lo⌋₊ ℓ S G wd sc iA artinGaloisDef_970 rr h_step_hyp_15638 finProdFinEquiv.symm matrix_linear_exists_lem_1364 h_eq_hyp_9368 h_le_hyp_2940
        rfl hn hlo h_step_hyp_18690 (val_fld_3972.trans hT') hτ he h_eq_hyp_6070 JB
      intro X hX
      refine CombinatoricsGraphNs232.ConvexMeasureNs14.mono (w := w) (hPb X hX) (val_fld_3972.trans matrix_eq_lem_588) ?_ le_rfl
      rw [Fintype.card_fin]
      have h_step_hyp_61424 : 0 ≤ ((A * A : ℕ) : ℝ) * m * ((m : ℝ) * wd) := by positivity
      have hp0 := pow_nonneg (show (0 : ℝ) ≤ 200 * ℓ by linarith) (h_step_hyp_5368 + 3)
      calc ((A * A : ℕ) : ℝ) * m * ((m : ℝ) * wd) * (200 * ℓ) ^ (h_step_hyp_5368 + 3)
          ≤ ((A * A : ℕ) : ℝ) * m * ((m : ℝ) * wd) * (4 * (200 * ℓ) ^ (h_step_hyp_5368 + 3)) :=
            mul_le_mul_of_nonneg_left (by linarith) h_step_hyp_61424
        _ ≤ ((A * A : ℕ) : ℝ) * m * ((m : ℝ) * wd) * ℓ ^ c := mul_le_mul_of_nonneg_left h_eq_hyp_5378 h_step_hyp_61424

end AnalyticZeroFree.Field.Quantitative
