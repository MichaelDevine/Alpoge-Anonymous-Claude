module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogExpPrime
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExpGalois
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Exit
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MonoPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MonoPart4
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart29
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardZmodNe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart51
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PolynomialRings1234
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableLe40

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

private theorem artin_galois_le_lem_732 {c : ℕ} {T lam lo hi S : ℝ} (hD : CoreArithmeticNs916.Data2 c T lam lo hi S) :
    3 * (Real.sqrt ((100 * T ^ 2)⁻¹ + 1 / S) + 1 / S) ≤ 1 / (2 * T) := by
  have hT := hD.core_arithmetic_le_lem_6122
  have val_fld_2864 : 0 < T := by linarith
  have hA : 0 < 100 * T ^ 2 := by positivity
  have h1 : 1 / S ≤ (100 * T ^ 2)⁻¹ := by rw [one_div]; exact inv_anti₀ hA hD.core_arithmetic_le_lem_6776
  have hu : (100 * T ^ 2)⁻¹ = 1 / 100 * T⁻¹ ^ 2 := by ring
  have core_arithmetic_eq_lem_15176 : 1 / (2 * T) = 1 / 2 * T⁻¹ := by ring
  have matrix_linear_eq_zero_lem_1390 : 0 < T⁻¹ := inv_pos.2 val_fld_2864
  have hi1 : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  rw [hu] at h1 ⊢
  have hsq : Real.sqrt (1 / 100 * T⁻¹ ^ 2 + 1 / S) ≤ 3 / 20 * T⁻¹ := by
    calc Real.sqrt (1 / 100 * T⁻¹ ^ 2 + 1 / S) ≤ Real.sqrt ((3 / 20 * T⁻¹) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [h1, sq_nonneg T⁻¹])
      _ = 3 / 20 * T⁻¹ := Real.sqrt_sq (by positivity)
  rw [core_arithmetic_eq_lem_15176]
  nlinarith [hsq, h1, matrix_linear_eq_zero_lem_1390, hi1]

set_option maxHeartbeats 800000 in
theorem artin_galois_prop_of_galois_lem (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (h : IsLogExpPrimeExistsPred L) :
    IsLogExpGaloisExistsPred L := by
  obtain ⟨coreArithmeticDef_1054, hW⟩ := h
  refine ⟨CoreArithmeticNs916.polynomialRingsDef_1234 (coreArithmeticDef_1054 + 4), ?_⟩
  intro w β T hT h_card_hyp_30 n j lam lo hi Y Y₀ ω q _ h_le_hyp_8126 hjn val_fld_4140 hlo hlh hhi hwi h_step_hyp_7972 h_log_hyp_74 hΛ h_step_hyp_10548 h_step_hyp_43328
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (100 * T ^ 2) ^ (coreArithmeticDef_1054 + 4 + 1) := ⟨_, rfl⟩
  have coeff_ne_zero_of_val_lem : ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have h1 := ω.artin_galois_eq_of_sum_lem_26
    rw [he, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P₀, hP₀⟩ := coeff_ne_zero_of_val_lem
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have hc0 : CoreArithmeticNs916.polynomialRingsDef_1234 (coreArithmeticDef_1054 + 4) ≠ 0 := by have := CoreArithmeticNs916.core_arithmetic_le_lem_3614 (coreArithmeticDef_1054 + 4); omega
  have h_le_hyp_6888 : T ≤ lam := (le_self_pow₀ val_fld_5822 hc0).trans val_fld_4140
  have h_le_hyp_9244 : (1 : ℝ) ≤ lam := by linarith
  have h_log_hyp_438 : lam ≤ lam ^ CoreArithmeticNs916.polynomialRingsDef_1234 (coreArithmeticDef_1054 + 4) := le_self_pow₀ h_le_hyp_9244 hc0
  have h_le_hyp_12556 : (1 : ℝ) ≤ lam ^ CoreArithmeticNs916.polynomialRingsDef_1234 (coreArithmeticDef_1054 + 4) := one_le_pow₀ h_le_hyp_9244
  have h_eq_hyp_9498 := (hwi P₀ hP₀).1
  have h_eq_hyp_6538 := (hwi P₀ hP₀).2
  have h_lt_hyp_2004 : 0 < Y := by
    have h7 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast ω.prop_fld_2172 P₀ hP₀
    linarith
  have h_exp_le_hyp_64 : Y ≤ Real.exp T := by
    rw [← Real.exp_log h_lt_hyp_2004]; exact Real.exp_le_exp.2 h_log_hyp_74
  have hD : CoreArithmeticNs916.Data2 (coreArithmeticDef_1054 + 4) T lam lo hi S := ⟨hT, val_fld_4140, hlo, hlh, hhi, by linarith, hS⟩
  have h_mem_hyp_2086 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_log_hyp_70 : Real.log q ≤ T := (Real.log_le_iff_le_exp h_mem_hyp_2086).2 h_step_hyp_43328
  have h_step_hyp_32994 : 0 ≤ Y ^ n := pow_nonneg h_lt_hyp_2004.le n
  have h_mem_hyp_3346 : ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ^ n ≤ Y ^ n := fun P hP =>
    pow_le_pow_left₀ (Nat.cast_nonneg _) (hwi P hP).2 n
  have h_step_hyp_63368 : ∀ P ∈ ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ T := by
    intro P hP
    have h_lt_hyp_200 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.pos
    rw [← Real.log_pow]
    refine le_trans (Real.log_le_log (pow_pos h_lt_hyp_200 n) ?_) h_log_hyp_70
    calc ((P : ℕ) : ℝ) ^ n ≤ Y ^ n := h_mem_hyp_3346 P hP
      _ ≤ Y ^ n * lam ^ CoreArithmeticNs916.polynomialRingsDef_1234 (coreArithmeticDef_1054 + 4) := le_mul_of_one_le_right h_step_hyp_32994 h_le_hyp_12556
      _ ≤ q := h_step_hyp_10548
  have hS0 : 0 < S := by linarith [hD.artin_galois_le_lem_2186]
  have h_step_hyp_26376 : (1 : ℝ) ≤ 100 * T ^ 2 := by nlinarith
  have h_le_hyp_6890 : T ≤ 100 * T ^ 2 := by nlinarith
  have h_le_hyp_11280 : (100 : ℝ) ≤ 100 * T ^ 2 := by nlinarith
  have hcard : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := CombinatoricsGraphNs232.finrank_card_le_lem_22 w
  have h_step_hyp_40126 : 0 ≤ w.artinGaloisDef_1328 := le_trans (Nat.cast_nonneg _) hcard
  have h_le_hyp_13716 : w.artinGaloisDef_1328 ^ 10 ≤ S := by
    calc w.artinGaloisDef_1328 ^ 10 ≤ T ^ 10 := pow_le_pow_left₀ h_step_hyp_40126 h_card_hyp_30 10
      _ = (T ^ 2) ^ 5 := by ring
      _ ≤ (100 * T ^ 2) ^ 5 := pow_le_pow_left₀ (by positivity) (by nlinarith) 5
      _ ≤ (100 * T ^ 2) ^ (coreArithmeticDef_1054 + 4 + 1) := pow_le_pow_right₀ h_step_hyp_26376 (by omega)
      _ = S := hS.symm
  have hIn : w.ArtinGaloisNs846 ω := h_step_hyp_7972.2.1
  have hreg : w.ConvexMeasureNs2052 ω S ((hi * S) ^ 50) :=
    ⟨⟨by nlinarith [hD.core_arithmetic_le_lem_6776], hD.core_arithmetic_le_lem_6616, hD.log_le_lem_982, hD.core_arithmetic_le_lem_2790.trans hΛ⟩, hIn, h_le_hyp_13716⟩
  have hst : ConvexMeasureShapesNs ω S n (fun (_ : Nat.Primes) (_ : Unit) => core_arithmetic_prop_of_matrix_lem j (Set.Ioc lo hi)) := by
    refine ⟨fun P _ => ⟨fun _ => convex_measure_lt_of_measurable_lem hjn measurableSet_Ioc, fun _ m μ => ?_⟩, by simpa using hD.artin_galois_le_lem_2186,
      fun P hP => (h_step_hyp_63368 P hP).trans hD.core_arithmetic_le_lem_1930⟩
    have h1 : ((core_arithmetic_prop_of_matrix_lem j (Set.Ioc lo hi) m μ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast measurable_le_lem_40 j _ m μ
    linarith [hD.artin_galois_le_lem_2186]
  have h_eq_hyp_5914 : w.ArtinGaloisNs1154 ω S n (fun _ : Unit => q) := fun _ => ⟨by
    calc (Fintype.card w.D : ℝ) * Real.log q ≤ T * T :=
          mul_le_mul (hcard.trans h_card_hyp_30) h_log_hyp_70 (Real.log_natCast_nonneg q) (by linarith)
      _ = T ^ 2 := by ring
      _ ≤ 100 * T ^ 2 := by linarith [sq_nonneg T]
      _ ≤ S := hD.core_arithmetic_le_lem_6776, fun P hP => by
    calc 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 = ((P : ℕ) : ℝ) ^ n * (4 * S ^ 20) := by ring
      _ ≤ Y ^ n * lam ^ CoreArithmeticNs916.polynomialRingsDef_1234 (coreArithmeticDef_1054 + 4) := mul_le_mul (h_mem_hyp_3346 P hP) hD.core_arithmetic_le_lem_328 (by positivity) h_step_hyp_32994
      _ ≤ q := h_step_hyp_10548⟩
  have h_mem_hyp_1064 : (100 * T ^ 2) ^ coreArithmeticDef_1054 ≤ (100 * T ^ 2) ^ (coreArithmeticDef_1054 + 4) := pow_le_pow_right₀ h_step_hyp_26376 (by omega)
  have h_le_hyp_7260 : (hi * S) ^ coreArithmeticDef_1054 ≤ (hi * S) ^ (coreArithmeticDef_1054 + 4) := pow_le_pow_right₀ hD.core_arithmetic_le_lem_1854 (by omega)
  have h_lt_hyp_202 : 0 ≤ hi := by linarith [hD.core_arithmetic_le_lem_5812]
  have h_mem_hyp_342 : w.ConvexMeasureNs74 ω S n (fun (_ : Nat.Primes) (_ : Unit) => core_arithmetic_prop_of_matrix_lem j (Set.Ioc lo hi)) β (fun _ => q)
      (hi * (100 * T ^ 2) ^ coreArithmeticDef_1054) (100 * T ^ 2)⁻¹ := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have hz : (fun (_ : Nat.Primes) (_ : Unit) => core_arithmetic_prop_of_matrix_lem 0 (Set.Ioc lo hi)) = 0 := by
        funext P u
        exact convex_measure_eq_zero_lem_58 _
      rw [hz]
      intro X _
      exact (w.artin_galois_prop_lem_682 ω hS0.le n _).mono (mul_nonneg h_lt_hyp_202 (pow_nonneg (by linarith) _)) (by positivity)
    · have hinv : (T ^ CoreArithmeticNs916.polynomialRingsDef_1234 (coreArithmeticDef_1054 + 4))⁻¹ ≤ 1 := by simpa using inv_anti₀ one_pos (one_le_pow₀ val_fld_5822)
      have h_le_hyp_3710 : (0 : ℝ) ≤ Y₀ := Nat.cast_nonneg _
      have h_lt_hyp_1850 : (Y₀ : ℝ) < ((P₀ : ℕ) : ℝ) := by exact_mod_cast (h_step_hyp_7972.1 P₀ hP₀).1
      have h_le_hyp_5164 : (Y₀ : ℝ) ≤ Y := by linarith
      have h_step_hyp_51022 : lam ^ CoreArithmeticNs916.polynomialRingsDef_1234 (coreArithmeticDef_1054 + 4) ≤ 2 * Y₀ := by
        nlinarith [(h_step_hyp_7972.1 P₀ hP₀).2, mul_le_of_le_one_right h_le_hyp_3710 hinv]
      have hSc : (S ^ (coreArithmeticDef_1054 + 4))⁻¹ ≤ (S ^ coreArithmeticDef_1054)⁻¹ :=
        inv_anti₀ (pow_pos hS0 _) (pow_le_pow_right₀ hD.artin_galois_le_lem_2186    (by omega))
      have h_step_hyp_14172 : w.ArtinGaloisNs718 ω Y₀ (S ^ coreArithmeticDef_1054)⁻¹ := CombinatoricsGraphNs232.ArtinGaloisNs718.mono w (hD.core_arithmetic_le_lem_4678.trans hSc) h_step_hyp_7972
      have h_log_eq_hyp_6 : (n : ℝ) * Real.log (2 * Y₀) ≤ 100 * T ^ 2 :=  by
        have h2p : (0 : ℝ) < 2 * Y₀ := by linarith
        have hl : Real.log (2 * Y₀) ≤ 1 + T := by
          have e := Real.log_le_log h2p (by linarith : (2 : ℝ)     * Y₀ ≤ 2 * Y)
          rw [Real.log_mul (by norm_num) h_lt_hyp_2004.ne'] at e
          linarith [Real.log_two_lt_d9]
        have h_ne_zero_hyp_608 : 0 ≤ Real.log (2 * Y₀) := Real.log_nonneg (by linarith)
        calc (n : ℝ) * Real.log (2 * Y₀) ≤ T * (1 + T) := mul_le_mul h_le_hyp_8126 hl h_ne_zero_hyp_608 (by linarith)
          _ ≤ 100 * T ^ 2 := by nlinarith
      have h_mem_hyp_3916 : (hi * S) ^ (coreArithmeticDef_1054 + 4) ≤ Y₀ := by linarith [hD.core_arithmetic_le_lem_5110]
      have hq' : (Y₀ : ℝ) ^ n * (hi * S) ^ (coreArithmeticDef_1054 + 4) ≤ q :=
        (mul_le_mul (pow_le_pow_left₀ h_le_hyp_3710 h_le_hyp_5164 n) hD.core_arithmetic_le_lem_5276
          (pow_nonneg (by linarith [hD.core_arithmetic_le_lem_1854]) _) h_step_hyp_32994).trans h_step_hyp_10548
      have hq'' : (Y₀ : ℝ) ^ n * (hi * S) ^ coreArithmeticDef_1054 ≤ q :=
        (mul_le_mul_of_nonneg_left h_le_hyp_7260 (pow_nonneg h_le_hyp_3710 n)).trans hq'
      have hr1 : 1 ≤ S * hi / lo := by
        rw [le_div_iff₀ hD.convex_measure_le_lem_4258, one_mul]
        exact hlh.le.trans (le_mul_of_one_le_left h_lt_hyp_202 hD.artin_galois_le_lem_2186)
      have h_eq_hyp_4880 : (S * hi / lo) ^ coreArithmeticDef_1054 ≤ lo :=
        (pow_le_pow_right₀ hr1 (by omega)).trans hD.exp_le_lem_518
      have h_step_hyp_20922 : (q : ℝ) ≤ Real.exp (100 * T ^ 2) := h_step_hyp_43328.trans (Real.exp_le_exp.2 h_le_hyp_6890)
      exact hW w ω β S ((hi * S) ^ 50) (100 * T ^ 2) lo hi Y₀      n j q hreg (h_card_hyp_30.trans h_le_hyp_6890) h_le_hyp_11280
        (h_mem_hyp_1064.trans hD.core_arithmetic_le_lem_1778) h_step_hyp_14172 h_log_eq_hyp_6 hj hjn hD.artin_galois_le_lem_28 h_eq_hyp_4880 hlh (h_le_hyp_7260.trans h_mem_hyp_3916)
        (h_le_hyp_7260.trans (hD.core_arithmetic_le_lem_5276.trans hΛ)) hq'' h_step_hyp_20922
  have he1 : (100 * T ^ 2)⁻¹ ≤ 1 := by simpa using inv_anti₀ one_pos h_step_hyp_26376
  have hB : hi * (100 * T ^ 2) ^ coreArithmeticDef_1054 ≤ (hi * S) ^ 50 :=
    (mul_le_mul_of_nonneg_left h_mem_hyp_1064 h_lt_hyp_202).trans hD.log_le_lem_836
  have h_eq_hyp_3552 := h_mem_hyp_342.exit hreg hst h_eq_hyp_5914 hB (by positivity) he1
  have h_eq_hyp_4374 : ∀ X : towerBound → convexMeasureDef_696 w.D q, MatrixLinearNs1134 X → ∀ P ∈ ω.S, ∃ E : towerBound → ZMod ((P : ℕ) ^ n),
      w.ConvexMeasureNs1418 P n (tau_2 S) E (w.artinGaloisDef_1058 β X) := by
    intro X hX P hP
    have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := hIn (Finset.mem_coe.2 hP)
    obtain ⟨E, hE⟩ := w.prime_exists_lem_16 hSp (n := n) (β := β) hX
    refine ⟨E, hE.mono ?_⟩
    have hf := (h_eq_hyp_5914 ()).2 P hP
    have h_le_hyp_4048 : (0 : ℝ) < S ^ 20 := pow_pos hS0 20
    have h_ne_zero_hyp_1918 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := pow_nonneg (Nat.cast_nonneg _) n
    unfold tau_2
    rw [inv_pow, div_le_iff₀ h_mem_hyp_2086]
    push_cast
    calc ((P : ℕ) : ℝ) ^ n = (S ^ 20)⁻¹ * (S ^ 20 * ((P : ℕ) : ℝ) ^ n) := (inv_mul_cancel_left₀ h_le_hyp_4048.ne' _).symm
      _ ≤ (S ^ 20)⁻¹ * q :=
        mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg h_ne_zero_hyp_1918 h_le_hyp_4048.le]) (inv_nonneg.2 h_le_hyp_4048.le)
  obtain ⟨ζ⟩ := AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ArtinGaloisNs814.artin_galois_nonempty_of_log_zmod_lem (convex_measure_lt_of_measurable_lem hjn measurableSet_Ioc) (ϱ := 1)
    (fun i μ => measurable_le_lem_40 j _ i μ) (S := T) h_step_hyp_63368 hD.norm_le_of_poly_log_height_lem hD.core_arithmetic_le_lem_5620 h_eq_hyp_4374 h_eq_hyp_3552
  have h_sum_hyp_8 := artin_galois_le_lem_732 hD
  have h_le_hyp_8318 := hD.core_arithmetic_le_lem_1436
  have val_fld_2864 : 0 < T := by linarith
  have e2 : 1 / (2 * T) + 1 / (2 * T) = T⁻¹ := by ring
  have hTi : 0 ≤ T⁻¹ := inv_nonneg.2 val_fld_2864.le
  have h_le_hyp_3772 : hi * (100 * T ^ 2) ^ coreArithmeticDef_1054 + S ^ 30 ≤ lam * T ^ CoreArithmeticNs916.polynomialRingsDef_1234 (coreArithmeticDef_1054 + 4) := by
    nlinarith [hD.polynomial_rings_le_lem, mul_le_mul_of_nonneg_left h_mem_hyp_1064 h_lt_hyp_202]
  obtain ⟨ζ', -⟩ := AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ArtinGaloisNs814.mono w ζ hD.core_arithmetic_eventually_lem_2 h_le_hyp_3772
    (by simp only [NNReal.coe_one, mul_one]; linarith) le_rfl (by linarith)
  exact ⟨ζ'⟩

end AnalyticZeroFree.Field.Quantitative
