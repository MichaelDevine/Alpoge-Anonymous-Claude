module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1034
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1322
import Proofs.ArtinGalois.CombinatoricsGraphNs618Smul
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart27
import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMemPart3
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart47
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEq
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart10
import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure192
import Proofs.PolynomialRings.CombinatoricsGraphNs618AlgebraCoreArithmeticEq
import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field

private theorem artin_galois_eq_of_prime_lem_60 (W : AnalyticZeroFree.CombinatoricsGraphNs232) (P : Nat.Primes) (MatrixLinearNs2220 : WittSubspaceNs122) :
    (W.core P).convexMeasureDef_4 (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (W.core P).W') = MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (W.A.res P) := by
  unfold WittSubspaceNs122.mvpoly_poly_eq_lem_14 convexMeasureDef_424
  rw [Core.convex_measure_eq_lem_3386]
  congr 1
  exact (W.core P).F _ (convex_measure_eq_lem_3806 _)

private theorem sum_le_of_prime_zmod_lem_6 (W : AnalyticZeroFree.CombinatoricsGraphNs232) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {ν : Type} [Fintype ν]
    [DecidableEq ν] {n : ℕ} {a : ν → ℕ → ℝ → ℝ≥0} (ha : ∀ i, ConvexMeasureNs1910 n (a i))
    {E : ν → towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 fun o i => E i o) (MatrixLinearNs2220 : WittSubspaceNs122) :
    -(∑ i, Cone.mass_2 P n (a i)) ≤ tensorLiouvilleDef_126 (W.ideal_mem_of_mvpoly_poly_lem P n a E) (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (W.A.res P)) := by
  rw [W.convex_measure_eq_of_zmod_lem_160 P h7, ← artin_galois_eq_of_prime_lem_60 W P MatrixLinearNs2220, ((W.core P).convex_measure_eq_lem_6734 _ _).1]
  exact Cone.sum_le_lem_228 (W.sys P h7) ha hE MatrixLinearNs2220

private theorem artin_galois_eq_of_zmod_lem_30 {σ : Type} [Fintype σ] {_ : DecidableEq σ} {m : ℕ} [NeZero m]
    {E : σ → towerBound → ZMod m} (hE : MatrixLinearNs1134 fun o α => E α o) {i j' : σ} (hij : i ≠ j') (s : ZMod m) :
    MatrixLinearNs1134 fun o α => zmodZmodDef_24 E i j' s α o := by
  have h := PlacedTensorLiouville.Heights.CombinatoricsGraphNs638.core_arithmetic_eq_lem_11714 hE hij (isUnit_one (M := ZMod m)) s
  simpa only [zmodZmodDef_24, one_mul] using h

private theorem artin_galois_eq_lem_8340 {K : Type} [Field K] (W : ConvexMeasureNs210 K) (MatrixLinearNs2220 : WittSubspaceNs122) :
    norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 W) = norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.top W) := by
  have hnt : MatrixLinearNs2220.mvpoly_poly_eq_lem_14 W ⊞₂ MatrixLinearNs2220.top W = 0 := ConvexMeasureNs878.convex_measure_eq_zero_lem_12 (W := W) MatrixLinearNs2220
  have hsq : norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 W) ^ 2 + norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.top W) ^ 2 + 2 * tensorLiouvilleDef_126 (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 W) (MatrixLinearNs2220.top W) = 0 := by
    rw [← convex_measure_le_lem_3988, hnt, convex_measure_iff_lem_362]; ring
  have hip := abs_le_lem_606 (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 W) (MatrixLinearNs2220.top W)
  have IsSumExistsPred28 : -(norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 W) * norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.top W)) ≤ tensorLiouvilleDef_126 (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 W) (MatrixLinearNs2220.top W) := by
    linarith [neg_abs_le (tensorLiouvilleDef_126 (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 W) (MatrixLinearNs2220.top W))]
  have h1 : (norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 W) - norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.top W)) ^ 2 ≤ 0 := by nlinarith
  have h2 : norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 W) - norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.top W) = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h1 (sq_nonneg _))
  linarith

private theorem artin_galois_prop_of_galois_lem_32 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L}
    {y : w.W.M.F} {r : ℕ} (hy : ConvexMeasureNs836 y r) {m : ℕ} (hm : 1 ≤ m) {S : ℝ} (hS : (r : ℝ) ≤ S) :
    ConvexMeasureNs1194 y (1 / (m : ℝ)) S := by
  obtain ⟨h1, h2, h3⟩ := hy
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [h1 a, h1 (1 / (m : ℝ) * ⌈a / (1 / (m : ℝ))⌉)]
    congr 2
    have log_height_le_lem_26 : a / (1 / (m : ℝ)) = a * m := by field_simp
    rw [log_height_le_lem_26]
    apply le_antisymm
    · apply Int.ceil_mono
      have h0 : a * m ≤ (⌈a * m⌉ : ℝ) := Int.le_ceil _
      rw [one_div_mul_eq_div, le_div_iff₀ hm0]
      exact h0
    · apply Int.ceil_le.2
      have hc : ⌈a * m⌉ ≤ ⌈a⌉ * (m : ℤ) := by
        apply Int.ceil_le.2
        push_cast
        exact mul_le_mul_of_nonneg_right (Int.le_ceil a) hm0.le
      have hc' : ((⌈a * m⌉ : ℤ) : ℝ) ≤ (⌈a⌉ : ℝ) * m := by exact_mod_cast hc
      rw [one_div_mul_eq_div, div_le_iff₀ hm0]
      exact hc'
  · refine top_unique ?_
    rw [← h2]
    exact y.anti (neg_le_neg hS)
  · rw [h1 a]
    refine le_bot_iff.1 ?_
    rw [← h3]
    apply y.anti
    have matrix_linear_eq_zero_lem_1486 : (r : ℝ) < a := lt_of_le_of_lt hS ha
    have hca : (r : ℤ) < ⌈a⌉ := by
      rw [← Int.cast_lt (R := ℝ)]
      exact lt_of_lt_of_le (by exact_mod_cast matrix_linear_eq_zero_lem_1486) (Int.le_ceil a)
    have : (r : ℤ) + 1 ≤ ⌈a⌉ := hca
    exact_mod_cast this

private theorem log_le_lem_282 {X S B T c CombinatoricsGraphNs140 CoreArithmeticNs834 m : ℝ} (hX : 100 ≤ X) (hS : S = 200 * X ^ 3) (hB : B ≤ X)
    (hT : T ≤ X) (hc : c ≤ T) (hc0 : 0 ≤ c) (hDz : CombinatoricsGraphNs140 ≤ B) (h_step_hyp_13630 : CoreArithmeticNs834 ≤ c * (T + 1)) (hm1 : 1 ≤ m)
    (hm : m ≤ 17 * X) :
    CombinatoricsGraphNs140 + CoreArithmeticNs834 + c * S * Real.log (2 * S / (1 / m)) ≤ 2 * 10 ^ 6 * X ^ 8 := by
  have h_step_hyp_61424 : 0 ≤ X := by linarith only [hX]
  have hS0 : 0 < S := by rw [hS]; positivity
  have hm0 : 0 < m := by linarith only [hm1]
  have he : 2 * S / (1 / m) = 2 * S * m := by field_simp
  have diff_on_diff_exists_lem_8 : Real.log (2 * S / (1 / m)) ≤ 2 * S * (17 * X) := by
    rw [he]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    have : 2 * S * m ≤ 2 * S * (17 * X) := mul_le_mul_of_nonneg_left hm (by positivity)
    linarith only [this]
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * S / (1 / m)) := by
    rw [he]; apply Real.log_nonneg
    have h_le_hyp_8760 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [hX])
    have h1 : (1 : ℝ) ≤ S := by rw [hS]; linarith only [h_le_hyp_8760]
    nlinarith only [h1, hm1]
  have h_subset_hyp_160 : c ≤ X := hc.trans hT
  have h1 : c * S * Real.log (2 * S / (1 / m)) ≤ X * S * (2 * S * (17 * X)) := by
    have := mul_le_mul_of_nonneg_right h_subset_hyp_160 hS0.le
    exact mul_le_mul this diff_on_diff_exists_lem_8 h_log_le_hyp_998 (by positivity)
  have h2 : X * S * (2 * S * (17 * X)) = 1360000 * X ^ 8 := by rw [hS]; ring
  have val_fld_2864 : 0 ≤ T := hc0.trans hc
  have h3 : CoreArithmeticNs834 ≤ X * (X + 1) := h_step_hyp_13630.trans (mul_le_mul h_subset_hyp_160 (by linarith only [hT]) (by linarith only [val_fld_2864]) h_step_hyp_61424)
  have hX2 : X * (X + 1) + X ≤ X ^ 8 := by
    have a1 : X ^ 3 ≤ X ^ 8 := pow_le_pow_right₀ (by linarith only [hX]) (by norm_num)
    have mvpoly_poly_eq_lem_1986 : 100 * X ≤ X ^ 2 := by nlinarith only [hX]
    have polynomial_rings_eq_lem_4406 : 100 * X ^ 2 ≤ X ^ 3 := by
      have := mul_le_mul_of_nonneg_left mvpoly_poly_eq_lem_1986 h_step_hyp_61424
      nlinarith only [this]
    nlinarith only [a1, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, hX]
  linarith only [h1, h2, h3, hX2, hDz, hB, pow_nonneg h_step_hyp_61424 8]

private theorem artin_galois_le_lem_3514 {X S CoreArithmeticNs2000 T c Λ : ℝ} (hX : 100 ≤ X) (hS : S = 200 * X ^ 3) (val_fld_5822 : 1 ≤ T)
    (hc : c ≤ T) (hc0 : 0 ≤ c) (hΛ : X ^ 90 ≤ Λ) (h_step_hyp_60686 : CoreArithmeticNs2000 ≤ 2 * 10 ^ 6 * X ^ 8) :
    c * CoreArithmeticNs2000 / (T / (4 * S) * Λ) ≤ 1 / 2 := by
  have h_step_hyp_61424 : 0 < X := by linarith only [hX]
  have hS0 : 0 < S := by rw [hS]; positivity
  have h_le_hyp_6862 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have val_fld_2864 : 0 < T := by linarith only [val_fld_5822]
  rw [div_le_iff₀ (by positivity)]
  have e : 1 / 2 * (T / (4 * S) * Λ) = T * Λ / (8 * S) := by field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  have h1 : c * CoreArithmeticNs2000 ≤ T * (2 * 10 ^ 6 * X ^ 8) := by
    calc c * CoreArithmeticNs2000 ≤ c * (2 * 10 ^ 6 * X ^ 8) := mul_le_mul_of_nonneg_left h_step_hyp_60686 hc0
      _ ≤ T * (2 * 10 ^ 6 * X ^ 8) := mul_le_mul_of_nonneg_right hc (by positivity)
  have h2 : T * (2 * 10 ^ 6 * X ^ 8) * (8 * S) = T * (32 * 10 ^ 8 * X ^ 11) := by rw [hS]; ring
  have h3 : (32 * 10 ^ 8 : ℝ) ≤ X ^ 79 := by
    have : (100 : ℝ) ^ 79 ≤ X ^ 79 := pow_le_pow_left₀ (by norm_num) hX 79
    linarith only [this, show (32 * 10 ^ 8 : ℝ) ≤ 100 ^ 79 by norm_num]
  have h4 : 32 * 10 ^ 8 * X ^ 11 ≤ Λ := by
    have : X ^ 90 = X ^ 79 * X ^ 11 := by ring
    nlinarith only [h3, this, hΛ, pow_pos h_step_hyp_61424 11]
  have h5 : c * CoreArithmeticNs2000 * (8 * S) ≤ T * (2 * 10 ^ 6 * X ^ 8) * (8 * S) := mul_le_mul_of_nonneg_right h1 (by positivity)
  nlinarith only [h5, h2, h4, val_fld_2864]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {n : ℕ} {T MatrixLinearNs540 h_le_hyp_13120 τ h_step_hyp_28944 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {convexMeasureDef_462 : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → towerBound → 𝓞 L}
  {cN : Fin k → ℤ} {D : ConvexMeasureNs2026.Data2 w.W.M k}

theorem artin_galois_le_lem_1894 (hI : ArtinGaloisStruct308 w ω n T MatrixLinearNs540 h_le_hyp_13120 τ h_step_hyp_28944 ε e₁ R B j convexMeasureDef_462 b k V cN D) :
    ∀ MatrixLinearNs2220 : WittSubspaceNs122, norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.top w.W) ^ 2 ≤ 3 * T → ∀ v,
      -sumDef_352 n b - 10 * (e₁ + 3) * T ≤ tensorLiouvilleDef_126 (D.z v) (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.W) := by
  let _ : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  intro MatrixLinearNs2220 htop v
  have hT := hI.hT
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith only [hT]
  have prop_fld_1940 : (3 : ℝ) ≤ k := by exact_mod_cast hI.hk
  have h_le_hyp_3762 : ε ≤ 1 / 10 := by
    by_cases hε0 : ε ≤ 0
    · linarith only [hε0]
    · replace hε0 := not_le.1 hε0
      have h5 : (5 : ℝ) * ε ≤ (k + 2) * ε := mul_le_mul_of_nonneg_right (by linarith only [prop_fld_1940]) hε0.le
      linarith only [h5, hI.hε]
  have h_step_hyp_1058 : 1 ≤ MatrixLinearNs540 := by linarith only [hI.prop_fld_806]
  have hR1 : 1 ≤ R := by linarith only [hI.prop_fld_186, show 0 ≤ MatrixLinearNs540 ^ 2 * T ^ 2 by positivity]
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have h_step_hyp_37896 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 Fintype.card_ne_zero
  have h_card_le_hyp_292 : (Fintype.card w.D : ℝ) ≤ T := by nlinarith only [hI.hcard, hD1, h_step_hyp_37896]
  have h_eq_hyp_8870 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [w.finrank_card_le_lem_2, Fintype.card_eq_nat_card]
    exact IsGalois.card_aut_eq_finrank (F := ℚ) (E := L)
  have h_card_hyp_56 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    rw [Fintype.card_prod, h_eq_hyp_8870]; push_cast; linarith only [hI.hcard]
  have hnN : norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.W) = norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.top w.W) := artin_galois_eq_lem_8340 _ MatrixLinearNs2220
  have h_le_hyp_10726 : 0 ≤ norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.W) := convex_measure_eq_zero_lem_728 _
  have h_step_hyp_62606 : norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.W) ^ 2 ≤ 3 * T := by rw [hnN]; exact htop
  have h_step_hyp_11254 : norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.W) ≤ T := by
    have h_le_hyp_5804 : 3 * T ≤ T ^ 2 := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_right (by linarith only [hT]) (by linarith only [hT])
    exact (pow_le_pow_iff_left₀ h_le_hyp_10726 (by linarith only [hT]) two_ne_zero).1 (h_step_hyp_62606.trans h_le_hyp_5804)
  have h_le_hyp_7456 : 1 ≤ MatrixLinearNs540 * T := by nlinarith only [h_step_hyp_1058, val_fld_5822]
  have h_le_hyp_5704 : MatrixLinearNs540 * T ≤ R := by
    have : MatrixLinearNs540 * T ≤ (MatrixLinearNs540 * T) ^ 2 := by
      rw [pow_two]; exact le_mul_of_one_le_left (by linarith only [h_le_hyp_7456]) h_le_hyp_7456
    linarith only [this, hI.prop_fld_186, show (MatrixLinearNs540 * T) ^ 2 = MatrixLinearNs540 ^ 2 * T ^ 2 by ring]
  set X : ℝ := R + B + T + 100 with h_step_hyp_53260
  have hB0 : 0 ≤ B := le_trans (w.sum_le_lem_770 (hI.hfin v)) (hI.hD v)
  have h_le_hyp_9488 : 100 ≤ X := by linarith only [h_step_hyp_53260, hR1, hB0, hT]
  have h_step_hyp_61424 : 0 < X := by linarith only [h_le_hyp_9488]
  have h_le_hyp_286 : T ≤ X := by linarith only [h_step_hyp_53260, hR1, hB0]
  have hBX : B ≤ X := by linarith only [h_step_hyp_53260, hR1, hT]
  set e' : ℝ := 1 / (16 * X) with h_step_hyp_45208
  have he'0 : 0 < e' := by positivity
  have h_le_hyp_1266 : e' ≤ 1 := by
    rw [h_step_hyp_45208, div_le_one (by positivity)]; linarith only [h_le_hyp_9488]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈16 * X⌉₊ := ⟨_, rfl⟩
  have h_eq_hyp_2828 : 16 * X ≤ m := hm ▸ Nat.le_ceil _
  have h_le_hyp_14942 : (m : ℝ) ≤ 17 * X := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 16 * X by positivity)
    rw [← hm] at this; linarith only [this, h_le_hyp_9488]
  have hm1 : 1 ≤ m := by exact_mod_cast (show (1 : ℝ) ≤ m by linarith only [h_eq_hyp_2828, h_le_hyp_9488])
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  set δ : ℝ := 1 / (m : ℝ) with h_step_hyp_59250
  have prop_fld_1244 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / (16 * X) := one_div_le_one_div_of_le (by positivity) h_eq_hyp_2828
  set S : ℝ := 200 * X ^ 3 with h_step_hyp_43226
  have hS0 : 0 < S := by positivity
  have h_le_hyp_8760 : X ≤ X ^ 3 := by
    have : (1 : ℝ) ≤ X ^ 2 := one_le_pow₀ (by linarith only [h_le_hyp_9488])
    nlinarith only [this, h_step_hyp_61424]
  have h_eq_hyp_6110 := artin_galois_prop_lem_1686 w MatrixLinearNs2220 val_fld_5822 he'0 h_le_hyp_1266 h_step_hyp_11254
  obtain ⟨y, polynomial_rings_eq_lem_7266, h_step_hyp_32508, h_step_hyp_13630, hdy, -⟩ := w.abs_le_lem_1328 h_eq_hyp_6110 prop_fld_1244
  have hyS : 10 * T ^ 2 / e' + 2 * δ ≤ S := by
    have h1 : 10 * T ^ 2 / e' = 160 * X * T ^ 2 := by rw [h_step_hyp_45208]; field_simp; ring
    have h2 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) h_le_hyp_286 2
    have h3 : δ ≤ 1 := hδ1.trans (by rw [div_le_one (by positivity)]; linarith only [h_le_hyp_9488])
    have h4 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [h_le_hyp_9488])
    rw [h1, h_step_hyp_43226]
    nlinarith only [h2, h3, h4, h_step_hyp_61424]
  have h_step_hyp_33860 : ConvexMeasureNs1194 y δ S := convex_measure_prop_lem_192 h_step_hyp_32508 hyS
  have h_norm_le_hyp_160 : ConvexMeasureNs1194 (D.z v) δ S := by
    rw [h_step_hyp_59250]
    refine artin_galois_prop_of_galois_lem_32 (D.int v) hm1 ?_
    linarith only [hI.hR v, h_step_hyp_53260, hB0, hT, h_le_hyp_8760, h_step_hyp_43226]
  have h_le_hyp_6056 : δ ≤ S := by
    have h3 : δ ≤ 1 := hδ1.trans (by rw [div_le_one (by positivity)]; linarith only [h_le_hyp_9488])
    have h4 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [h_le_hyp_9488])
    linarith only [h3, h4, h_step_hyp_43226]
  obtain ⟨-, h_step_hyp_30604, -⟩ := w.artin_galois_le_of_log_sum_lem_2 prop_fld_1244 h_le_hyp_6056 (hI.hfin v) polynomial_rings_eq_lem_7266 h_norm_le_hyp_160 h_step_hyp_33860
  have hK0 : 0 < T / (4 * S) := by positivity
  have artin_galois_eq_lem_782 := w.artin_galois_lt_of_card_sum_lem_2 hI.hω (fun q => w.artinGaloisDef_154 q (D.z v) y S)
    (fun q => (ArtinGaloisNs1720.artin_galois_le_lem_2682 w q (hI.hfin v) polynomial_rings_eq_lem_7266 hS0).1) h_step_hyp_30604 hK0
  have h_step_hyp_60686 : w.height_2 (D.z v) + w.height_2 y + w.artinGaloisDef_1328 * S * Real.log (2 * S / δ) ≤ 2 * 10 ^ 6 * X ^ 8 := by
    have h_step_hyp_40126 : 0 ≤ w.artinGaloisDef_1328 := le_trans (by linarith only [hD1]) w.finrank_card_le_lem_22
    exact log_le_lem_282 (m := (m : ℝ)) h_le_hyp_9488 h_step_hyp_43226 hBX h_le_hyp_286 hI.prop_fld_2202 h_step_hyp_40126 (hI.hD v)
      (h_step_hyp_13630.trans (le_of_eq (by ring))) (by exact_mod_cast hm1) h_le_hyp_14942
  have h_step_hyp_48318 : X ^ 90 ≤ ω.Λ := by
    refine le_trans (pow_le_pow_left₀ h_step_hyp_61424.le ?_ 90) hI.hΛ
    nlinarith only [h_step_hyp_61424, prop_fld_1940]
  have h_step_hyp_34028 := artin_galois_le_lem_3514 h_le_hyp_9488 h_step_hyp_43226 val_fld_5822 h_card_le_hyp_292 (by linarith only [hD1]) h_step_hyp_48318 h_step_hyp_60686
  obtain ⟨P, h_step_hyp_36616, h_step_hyp_29938, h_step_hyp_25376⟩ :=
    ConvexMeasureNs10.ConvexMeasureNs2124.exists ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω (hI.val_fld_5684 v) artin_galois_eq_lem_782) (by linarith only [h_step_hyp_34028, h_le_hyp_3762])
  have h_mem_hyp_2072 : P ∈ w.IsMultiplicativeSpectrumPoint := hI.hω (Finset.mem_coe.2 h_step_hyp_36616)
  obtain ⟨E, hE⟩ := hI.prop_fld_166 P h_step_hyp_36616
  have h7 := ω.prop_fld_2172 P h_step_hyp_36616
  have hd := h_step_hyp_29938 E hE
  have h_le_hyp_7030 : 0 ≤ e₁ := le_trans dist_nonneg hd
  have coeff_ne_zero_of_val_lem : ((none, convexMeasureDef_462) : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr j), convexMeasureDef_462) := by simp
  have hU : MatrixLinearNs1134 fun o i =>
      zmodZmodDef_24 E (none, convexMeasureDef_462) (some (.inr j), convexMeasureDef_462) ((cN v : ℤ) : ZMod ((P : ℕ) ^ n)) i o := by
    convert artin_galois_eq_of_zmod_lem_30 hE.1 coeff_ne_zero_of_val_lem ((cN v : ℤ) : ZMod ((P : ℕ) ^ n))
  obtain ⟨PolynomialRingsNs2010, hLc⟩ : ∃ PolynomialRingsNs2010 : (w.A.res P).M.F, PolynomialRingsNs2010 = w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n b
      (zmodZmodDef_24 E (none, convexMeasureDef_462) (some (.inr j), convexMeasureDef_462) ((cN v : ℤ) : ZMod ((P : ℕ) ^ n))) := ⟨_, rfl⟩
  have h_finrank_le_hyp_120 : dist (w.zmodZmodDef P (D.z v)) PolynomialRingsNs2010 ≤ e₁ := by rw [hLc]; exact hd
  have h_sum_hyp_258 : ∑ i, Cone.mass_2 P n (b i) = sumDef_352 n b :=
    (convex_measure_eq_of_prime_lem_50 w.matrix_linear_mem_lem_64 b hI.hb (fun i m' μ h =>
      ⟨(hI.hsupp i m' μ h).1, lt_of_lt_of_le (hI.hsupp i m' μ h).2 (hI.prop_fld_2134 P h_step_hyp_36616)⟩)).2
  have h_le_hyp_1672 : -sumDef_352 n b ≤ tensorLiouvilleDef_126 PolynomialRingsNs2010 (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (w.A.res P)) := by
    rw [hLc, ← h_sum_hyp_258]; exact sum_le_of_prime_zmod_lem_6 w.combinatoricsGraphDef_32 P h7 hI.hb hU MatrixLinearNs2220
  have prop_fld_1452 : norm_integral_eq_of_measurable_lem PolynomialRingsNs2010 ≤ MatrixLinearNs540 * T := by
    have hsq : Real.sqrt (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * n * Real.log P) ≤ T := by
      have h_ne_zero_hyp_608 : 0 ≤ (n : ℝ) * Real.log P :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
      have mvpoly_poly_tot_deg_le_lem_206 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) * n * Real.log P ≤ T * T := by
        rw [mul_assoc]
        exact mul_le_mul h_card_hyp_56 (hI.hn P h_step_hyp_36616) h_ne_zero_hyp_608 (by linarith only [hT])
      calc Real.sqrt _ ≤ Real.sqrt (T * T) := Real.sqrt_le_sqrt mvpoly_poly_tot_deg_le_lem_206
        _ = T := Real.sqrt_mul_self (by linarith only [hT])
    have hnl := w.combinatoricsGraphDef_32.log_card_le_lem_150 P h7 hI.hb (ϱ := MatrixLinearNs540.toNNReal)
      (fun i μ _ => by simpa using Real.toNNReal_le_toNNReal (hI.val_fld_3706 i 0 μ)) hU
    have h_eq_hyp_1950 : ((MatrixLinearNs540.toNNReal : ℝ≥0) : ℝ) = MatrixLinearNs540 := Real.coe_toNNReal _ (by linarith only [h_step_hyp_1058])
    rw [h_eq_hyp_1950] at hnl
    rw [hLc]
    exact hnl.trans (mul_le_mul_of_nonneg_left hsq (by linarith only [h_step_hyp_1058]))
  have h_step_hyp_25994 : norm_integral_eq_of_measurable_lem (w.zmodZmodDef P (D.z v)) = norm_integral_eq_of_measurable_lem (D.z v) := (w.artin_galois_eq_lem_10470 h_mem_hyp_2072 (D.z v)).2
  have h_eq_hyp_6500 : norm_integral_eq_of_measurable_lem (D.z v) ≤ 2 * X := by
    have h1 := dist_triangle (w.zmodZmodDef P (D.z v)) PolynomialRingsNs2010 0
    have e1 : norm_integral_eq_of_measurable_lem (w.zmodZmodDef P (D.z v)) = dist (w.zmodZmodDef P (D.z v)) 0 := rfl
    have e2 : norm_integral_eq_of_measurable_lem PolynomialRingsNs2010 = dist PolynomialRingsNs2010 0 := rfl
    have val_fld_3706 : MatrixLinearNs540 ≤ MatrixLinearNs540 * T := le_mul_of_one_le_right (by linarith only [h_step_hyp_1058]) val_fld_5822
    linarith only [h1, e1, e2, h_finrank_le_hyp_120, prop_fld_1452, h_step_hyp_25994, hI.he₁, h_le_hyp_5704, val_fld_3706, h_step_hyp_53260, hB0, hT]
  have h_step_hyp_39338 : w.zmodZmodDef P (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.W) = MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (w.A.res P) := by
    unfold WittSubspaceNs122.mvpoly_poly_eq_lem_14
    rw [w.artin_galois_eq_lem_4642 h_mem_hyp_2072, w.artin_galois_eq_lem_8236 h_mem_hyp_2072]
  have h_le_hyp_10590 : norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (w.A.res P)) = norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.W) := by
    rw [← h_step_hyp_39338]; exact (w.artin_galois_eq_lem_10470 h_mem_hyp_2072 _).2
  have supp_coeff_le_of_mvpoly_poly_lem_80 := ArtinGaloisNs1720.artin_galois_le_lem_2682 w (w.convexMeasureDef_482 P h_mem_hyp_2072) (hI.hfin v) polynomial_rings_eq_lem_7266 hS0
  have h_mem_hyp_4052 : dist (D.z v) y ^ 2 ≤ dist (w.zmodZmodDef P (D.z v)) (w.zmodZmodDef P y) ^ 2 +
      8 * S * w.artinGaloisDef_154 (w.convexMeasureDef_482 P h_mem_hyp_2072) (D.z v) y S := by
    rw [w.artin_galois_eq_of_prime_lem_52 h_mem_hyp_2072, w.artin_galois_eq_of_prime_lem_52 h_mem_hyp_2072]; exact supp_coeff_le_of_mvpoly_poly_lem_80.2.2
  have hcol : w.artinGaloisDef_154 (w.convexMeasureDef_482 P h_mem_hyp_2072) (D.z v) y S < T / (4 * S) := h_step_hyp_25376 h_mem_hyp_2072
  have hC : 4 * S * w.artinGaloisDef_154 (w.convexMeasureDef_482 P h_mem_hyp_2072) (D.z v) y S < T := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * S)).1 hcol
    linarith only [this]
  have matrix_linear_le_lem_506 := abs_le_lem_16 (D.z v) y
  have matrixLinearDef_1088 := abs_le_lem_16 (w.zmodZmodDef P (D.z v)) (w.zmodZmodDef P y)
  rw [h_step_hyp_25994, (w.artin_galois_eq_lem_10470 h_mem_hyp_2072 y).2] at matrixLinearDef_1088
  have h_step_hyp_48284 : tensorLiouvilleDef_126 (w.zmodZmodDef P (D.z v)) (w.zmodZmodDef P y) ≤ tensorLiouvilleDef_126 (D.z v) y + T := by
    linarith only [h_mem_hyp_4052, matrix_linear_le_lem_506, matrixLinearDef_1088, hC]
  have hdist : dist y (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.W) ≤ 3 / (16 * X) := by
    have : 3 / (16 * X) = 1 / (16 * X) + 2 * (1 / (16 * X)) := by ring
    rw [this]; linarith only [hdy, hδ1, h_step_hyp_45208]
  have hdr : dist (w.zmodZmodDef P y) (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (w.A.res P)) ≤ dist y (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.W) := by
    rw [← h_step_hyp_39338]; exact w.artin_galois_le_of_prime_lem_32 P _ _
  have hA : norm_integral_eq_of_measurable_lem (D.z v) * dist y (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.W) ≤ 3 / 8 := by
    have := mul_le_mul h_eq_hyp_6500 hdist dist_nonneg (by linarith only [h_step_hyp_61424])
    have e : 2 * X * (3 / (16 * X)) = 3 / 8 := by field_simp; ring
    linarith only [this, e]
  have hA' : norm_integral_eq_of_measurable_lem (w.zmodZmodDef P (D.z v)) * dist (w.zmodZmodDef P y) (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (w.A.res P)) ≤ 3 / 8 := by
    rw [h_step_hyp_25994]; exact (mul_le_mul_of_nonneg_left hdr (convex_measure_eq_zero_lem_728 _)).trans hA
  have h_step_hyp_55504 : norm_integral_eq_of_measurable_lem (D.z v) * dist (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.W) y ≤ 3 / 8 := by rw [dist_comm]; exact hA
  have hB' : norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (w.A.res P)) * dist (w.zmodZmodDef P (D.z v)) PolynomialRingsNs2010 ≤ e₁ * T := by
    rw [h_le_hyp_10590, mul_comm]; exact mul_le_mul h_finrank_le_hyp_120 h_step_hyp_11254 h_le_hyp_10726 h_le_hyp_7030
  have h2 := abs_le_lem_896 (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (w.A.res P)) (w.zmodZmodDef P (D.z v)) PolynomialRingsNs2010
  rw [convex_measure_eq_lem_500 (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (w.A.res P)) (w.zmodZmodDef P (D.z v)), convex_measure_eq_lem_500 (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (w.A.res P)) PolynomialRingsNs2010] at h2
  have h4 := abs_le_lem_896 (w.zmodZmodDef P (D.z v)) (w.zmodZmodDef P y) (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (w.A.res P))
  have h5 := abs_le_lem_896 (D.z v) (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.W) y
  have h2' := (abs_le.1 h2).1
  have h_eq_hyp_1048 := (abs_le.1 h4).1
  have h_step_hyp_6076 := (abs_le.1 h5).1
  have h_step_hyp_45116 : e₁ * T + T + 1 ≤ 10 * (e₁ + 3) * T := by nlinarith only [h_le_hyp_7030, val_fld_5822]
  linarith only [h_le_hyp_1672, h2', h_eq_hyp_1048, h_step_hyp_6076, h_step_hyp_48284, hA', h_step_hyp_55504, hB', h_step_hyp_45116]

end AnalyticZeroFree.Field.Quantitative
