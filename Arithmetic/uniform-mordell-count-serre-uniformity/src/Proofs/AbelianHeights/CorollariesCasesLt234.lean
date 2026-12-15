module
public import Proofs.AbelianHeights.CorollariesPointsAbelianHeightsLt

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

namespace AbelianHeightsNs412

section Cases

variable {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
  {w : HeightOneSpectrum (𝓞 L)} {W : WeierstrassCurve F} {p : ℕ}

omit [Algebra F L] in
private lemma val_lt_lem_234 {a b : L} (ha : w.valuation L a ≤ 1) (hb : w.valuation L b ≤ 1)
    (h : w.valuation L (a * b) < 1) : w.valuation L a < 1 ∨ w.valuation L b < 1 := by
  by_contra hc
  simp only [not_or, not_lt] at hc
  have e1 := le_antisymm ha hc.1
  have e2 := le_antisymm hb hc.2
  rw [map_mul, e1, e2, one_mul] at h
  exact lt_irrefl _ h

omit [Algebra F L] in
private lemma convex_measure_eq_lem_3854 {a b c r s : L} (h1 : w.valuation L (c - r * a) < w.valuation L b)
    (h2 : w.valuation L (r - s) < 1) (ha : w.valuation L a ≤ w.valuation L b)
    (hb : w.valuation L b ≠ 0) : w.valuation L (c - s * a) < w.valuation L b := by
  have e : c - s * a = (c - r * a) + (r - s) * a := by ring
  rw [e]
  refine Valuation.map_add_lt _ h1 ?_
  rw [map_mul]
  calc w.valuation L (r - s) * w.valuation L a
        ≤ w.valuation L (r - s) * w.valuation L b := mul_le_mul' le_rfl ha
    _ < 1 * w.valuation L b := mul_lt_mul_of_pos_right h2 (zero_lt_iff.2 hb)
    _ = w.valuation L b := one_mul _

private lemma val_lt_lem_10 {σ : L ≃ₐ[F] L} (hσ : IsValPrimeSpectrumLtPred w σ) {z r : L}
    (hz : w.valuation L z ≤ 1) (hr : σ z = r * z) : w.valuation L (z * (r - 1)) < 1 := by
  have := hσ z hz
  rwa [hr, show r * z - z = z * (r - 1) by ring] at this

omit [Algebra F L] in
private lemma val_lt_lem_50 {u a : L} (hu : w.valuation L u = 1)
    (h : w.valuation L (u * a) < 1) : w.valuation L a < 1 := by
  rwa [map_mul, hu, one_mul] at h

omit [Algebra F L] in
private lemma val_le_lem_210 {a b : L} (ha : w.valuation L a ≤ 1) (hb : w.valuation L b ≤ 1) :
    w.valuation L (a - b) ≤ 1 ∧ w.valuation L (a + b) ≤ 1 :=
  ⟨le_trans (Valuation.map_sub _ _ _) (max_le ha hb),
    le_trans (Valuation.map_add _ _ _) (max_le ha hb)⟩

private lemma abelian_heights_prop_of_val_lem_4 (hI : PrimeSpectrumPrimeValStruct14) (matrix_eq_zero_lem_168 : PrimeSpectrumPrimeValStruct22)
    (hG : WittSubspaceNs820 w (W.baseChange L) p) {σ : L ≃ₐ[F] L} (hσ : IsValPrimeSpectrumLtPred w σ)
    (P₀ : (W.baseChange L).toAffine.Point) (hP₀ : p • P₀ = 0) (h_ne_zero_hyp_1286 : P₀ ≠ 0)
    (h_step_hyp_40824 : w.valuation L (absDef_580 _ P₀) ^ 6 = w.valuation L (W.baseChange L).Δ)
    (S : (W.baseChange L).toAffine.Point) (hS : p • S = 0) (h_sum_hyp_82 : (abelianHeightsDef_76 W σ S).xRep ≠ S.xRep)
    (h1 : w.valuation L (absDef_580 _ (abelianHeightsDef_76 W σ P₀) / absDef_580 _ P₀ - 1) < 1)
    (hχ : w.valuation L (absDef_188 _ (abelianHeightsDef_76 W σ P₀) / absDef_188 _ P₀ - 1) < 1 ∨
      w.valuation L (absDef_188 _ (abelianHeightsDef_76 W σ P₀) / absDef_188 _ P₀ + 1) < 1) : False := by
  have h_le_hyp_10234 : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using hG.hΔ
  have hS0 : S ≠ 0 := by rintro rfl; exact h_sum_hyp_82 (by rw [map_zero])
  have h_ne_zero_hyp_610 : abelianHeightsDef_76 W σ S ≠ 0 := abelian_heights_ne_zero_lem_172 W σ hS0
  have h_log_height_hyp_40 : p • abelianHeightsDef_76 W σ S = 0 := by rw [← map_nsmul, hS, map_zero]
  have h_mem_hyp_3916 := val_eq_lem_386 hI matrix_eq_zero_lem_168 hG P₀ hP₀ h_ne_zero_hyp_1286
  have h_ne_zero_hyp_416 : w.valuation L (absDef_580 _ P₀) ≠ 0 := by
    intro h; rw [h, zero_pow (by norm_num)] at h_step_hyp_40824; exact h_le_hyp_10234 h_step_hyp_40824.symm
  have h_lt_hyp_1032 : w.valuation L (absDef_188 _ P₀) ≠ 0 := by
    intro h; rw [h, zero_pow (by norm_num)] at h_mem_hyp_3916; exact h_le_hyp_10234 h_mem_hyp_3916.symm
  have h_lt_hyp_2120 : w.valuation L (absDef_580 _ S) ≤ w.valuation L (absDef_580 _ P₀) :=
    le_of_pow_le_pow_left₀ (n := 6) (by norm_num) zero_le
      (by rw [h_step_hyp_40824]; exact (val_le_lem_106 hI hG S hS).1)
  have h_step_hyp_60828 : w.valuation L (absDef_188 _ S) ≤ w.valuation L (absDef_188 _ P₀) :=
    le_of_pow_le_pow_left₀ (n := 4) (by norm_num) zero_le
      (by rw [h_mem_hyp_3916]; exact (val_le_lem_106 hI hG S hS).2)
  have hX := convex_measure_eq_lem_3854 (val_lt_lem_154 hI hG hσ P₀ h_step_hyp_40824 S hS) h1 h_lt_hyp_2120 h_ne_zero_hyp_416
  rw [one_mul] at hX
  have h_step_hyp_45552 : w.valuation L (absDef_580 _ (abelianHeightsDef_76 W σ S) - absDef_580 _ S) ^ 6 <
      w.valuation L (W.baseChange L).Δ := by
    rw [← h_step_hyp_40824]; exact pow_lt_pow_left₀ hX zero_le (by norm_num)
  rcases hχ with hc | hc
  · have hY := convex_measure_eq_lem_3854 (val_lt_lem_274 hI matrix_eq_zero_lem_168 hG hσ P₀ hP₀ h_ne_zero_hyp_1286 S hS) hc h_step_hyp_60828 h_lt_hyp_1032
    rw [one_mul] at hY
    have h_val_hyp_214 : w.valuation L (absDef_188 _ (abelianHeightsDef_76 W σ S) - absDef_188 _ S) ^ 4 <
        w.valuation L (W.baseChange L).Δ := by
      rw [← h_mem_hyp_3916]; exact pow_lt_pow_left₀ hY zero_le (by norm_num)
    exact h_sum_hyp_82 (by rw [abelian_heights_eq_of_val_lem matrix_eq_zero_lem_168 hG _ _ h_log_height_hyp_40 hS h_ne_zero_hyp_610 hS0 h_step_hyp_45552 h_val_hyp_214])
  · have hY := convex_measure_eq_lem_3854 (s := -1) (val_lt_lem_274 hI matrix_eq_zero_lem_168 hG hσ P₀ hP₀ h_ne_zero_hyp_1286 S hS)
      (by rwa [sub_neg_eq_add]) h_step_hyp_60828 h_lt_hyp_1032
    have e : absDef_188 _ (abelianHeightsDef_76 W σ S) - (-1) * absDef_188 _ S =
        absDef_188 _ (abelianHeightsDef_76 W σ S) - absDef_188 _ (-S) := by
      rw [(abelian_heights_eq_lem_2244 _ S).2]; ring
    rw [e] at hY
    have h_val_hyp_214 : w.valuation L (absDef_188 _ (abelianHeightsDef_76 W σ S) - absDef_188 _ (-S)) ^ 4 <
        w.valuation L (W.baseChange L).Δ := by
      rw [← h_mem_hyp_3916]; exact pow_lt_pow_left₀ hY zero_le (by norm_num)
    have h_le_hyp_8950 : w.valuation L (absDef_580 _ (abelianHeightsDef_76 W σ S) - absDef_580 _ (-S)) ^ 6 <
        w.valuation L (W.baseChange L).Δ := by rw [(abelian_heights_eq_lem_2244 _ S).1]; exact h_step_hyp_45552
    have := abelian_heights_eq_of_val_lem matrix_eq_zero_lem_168 hG _ _ h_log_height_hyp_40 (by rw [smul_neg, hS, neg_zero]) h_ne_zero_hyp_610
      (neg_ne_zero.2 hS0) h_le_hyp_8950 h_val_hyp_214
    exact h_sum_hyp_82 (by rw [this, Affine.Point.xRep_neg])

end Cases

section h_step_hyp_48488

variable {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
  {w : HeightOneSpectrum (𝓞 L)} {W : WeierstrassCurve F} {p : ℕ}

private lemma abelian_heights_prop_of_val_lem_2 (hG : WittSubspaceNs820 w (W.baseChange L) p) {σ : L ≃ₐ[F] L}
    (hσ : IsValPrimeSpectrumLtPred w σ) {h_poly_hyp_58 η α χ : L} (h_ne_zero_hyp_416 : h_poly_hyp_58 ≠ 0) (h_lt_hyp_1032 : η ≠ 0)
    (h_step_hyp_40824 : w.valuation L h_poly_hyp_58 ^ 6 = w.valuation L (W.baseChange L).Δ)
    (h_mem_hyp_3916 : w.valuation L η ^ 4 = w.valuation L (W.baseChange L).Δ)
    (h_eq_hyp_7724 : σ h_poly_hyp_58 = α * h_poly_hyp_58) (h_step_hyp_5032 : σ η = χ * η)
    (matrix_linear_eq_lem_7668 : w.valuation L (α - 1) < 1 →
      (w.valuation L (χ - 1) < 1 ∨ w.valuation L (χ + 1) < 1) → False)
    (ξ : L) (hξ : IsPrimitiveRoot ξ 12) :
    (w.valuation L (α + 1) < 1 ∧ w.valuation L (χ ^ 2 + 1) < 1 ∧
      w.valuation L (W.baseChange L).c₄ ^ 3 = w.valuation L (W.baseChange L).Δ ∧
      w.valuation L (jInv (W.baseChange L) - 1728) < 1) ∨
    (∃ θ : L, θ ^ 2 + θ + 1 = 0 ∧ w.valuation L (α - θ) < 1 ∧
      (w.valuation L (χ - 1) < 1 ∨ w.valuation L (χ + 1) < 1) ∧
      w.valuation L (W.baseChange L).c₆ ^ 2 = w.valuation L (W.baseChange L).Δ ∧
      w.valuation L (jInv (W.baseChange L)) < 1) := by
  obtain ⟨-, -, -, h_eq_hyp_1426, h_step_hyp_53056, -⟩ := abelian_heights_eq_lem_2446 W σ
  set E := W.baseChange L with hE
  have hΔ := hG.hΔ
  have h_le_hyp_10234 : w.valuation L E.Δ ≠ 0 := by simpa using hΔ
  have h_val_ne_zero_hyp_12 : w.valuation L h_poly_hyp_58 ≠ 0 := by simpa using h_ne_zero_hyp_416
  have h_val_ne_zero_hyp_16 : w.valuation L η ≠ 0 := by simpa using h_lt_hyp_1032
  obtain ⟨h2, h3, -⟩ := val_eq_lem_218 w p hG.core_arithmetic_eq_lem_23628
  have h_val_hyp_62 : w.valuation L (σ h_poly_hyp_58) = w.valuation L h_poly_hyp_58 :=
    (pow_left_inj₀ zero_le zero_le (n := 6) (by norm_num)).1
      (by rw [h_step_hyp_40824]; exact val_eq_lem_104 W hσ hΔ h_step_hyp_40824)
  have h_val_hyp_282 : w.valuation L (σ η) = w.valuation L η :=
    (pow_left_inj₀ zero_le zero_le (n := 4) (by norm_num)).1
      (by rw [h_mem_hyp_3916]; exact val_eq_lem_104 W hσ hΔ h_mem_hyp_3916)
  have h_padic_val_hyp : w.valuation L α = 1 := by
    rw [h_eq_hyp_7724, map_mul] at h_val_hyp_62
    calc w.valuation L α = w.valuation L α * w.valuation L h_poly_hyp_58 / w.valuation L h_poly_hyp_58 := by
          rw [mul_div_assoc, div_self h_val_ne_zero_hyp_12, mul_one]
      _ = 1 := by rw [h_val_hyp_62, div_self h_val_ne_zero_hyp_12]
  have h_step_hyp_5984 : w.valuation L χ = 1 := by
    rw [h_step_hyp_5032, map_mul] at h_val_hyp_282
    calc w.valuation L χ = w.valuation L χ * w.valuation L η / w.valuation L η := by
          rw [mul_div_assoc, div_self h_val_ne_zero_hyp_16, mul_one]
      _ = 1 := by rw [h_val_hyp_282, div_self h_val_ne_zero_hyp_16]
  have h_le_hyp_8654 : χ ≠ 0 := by intro h; rw [h, map_zero] at h_step_hyp_5984; exact zero_ne_one h_step_hyp_5984
  have h_val_hyp_302 : w.valuation L (χ ^ 2) = 1 := by rw [map_pow, h_step_hyp_5984, one_pow]
  have h_step_hyp_12192 : w.valuation L (1728 : L) = 1 := by
    rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2, h3]
    simp
  have h_det_lt_hyp_2 : w.valuation L (h_poly_hyp_58 ^ 3 / η ^ 2) = 1 := by
    have : w.valuation L h_poly_hyp_58 ^ 3 = w.valuation L η ^ 2 :=
      (pow_left_inj₀ zero_le zero_le (n := 2) (by norm_num)).1
        (by rw [← pow_mul, ← pow_mul]; norm_num; rw [h_step_hyp_40824, h_mem_hyp_3916])
    rw [map_div₀, map_pow, map_pow, this, div_self (pow_ne_zero _ h_val_ne_zero_hyp_16)]
  have hrel : E.c₄ ^ 3 / E.Δ - E.c₆ ^ 2 / E.Δ = 1728 := by
    rw [div_sub_div_same, ← E.c_relation, mul_div_assoc, div_self hΔ, mul_one]
  have h_step_hyp_5540 : w.valuation L (E.c₄ ^ 3 / E.Δ) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ hG.hc zero_le
  have h_step_hyp_7498 : w.valuation L (E.c₆ ^ 2 / E.Δ) ≤ 1 := by
    have e : E.c₆ ^ 2 / E.Δ = E.c₄ ^ 3 / E.Δ - 1728 := by rw [← hrel]; ring
    rw [e]; exact (val_le_lem_210 h_step_hyp_5540 h_step_hyp_12192.le).1
  have hunit : w.valuation L (E.Δ / η ^ 4) = 1 := by
    rw [map_div₀, map_pow, h_mem_hyp_3916, div_self h_le_hyp_10234]
  have h_compact_hyp_6 : w.valuation L (E.c₄ * h_poly_hyp_58 / η ^ 2) ^ 3 = w.valuation L (E.c₄ ^ 3 / E.Δ) := by
    rw [← map_pow, show (E.c₄ * h_poly_hyp_58 / η ^ 2) ^ 3 =
        E.c₄ ^ 3 / E.Δ * (E.Δ / η ^ 4) * (h_poly_hyp_58 ^ 3 / η ^ 2) by field_simp,
      map_mul, map_mul, h_det_lt_hyp_2, hunit, mul_one, mul_one]
  have h_step_hyp_3686 : w.valuation L (E.c₆ / η ^ 2) ^ 2 = w.valuation L (E.c₆ ^ 2 / E.Δ) := by
    rw [← map_pow, show (E.c₆ / η ^ 2) ^ 2 = E.c₆ ^ 2 / E.Δ * (E.Δ / η ^ 4) by field_simp,
      map_mul, hunit, mul_one]
  have h_val_hyp_322 : w.valuation L (E.c₄ * h_poly_hyp_58 / η ^ 2) ≤ 1 :=
    le_of_pow_le_pow_left₀ (n := 3) (by norm_num) zero_le (by rw [h_compact_hyp_6, one_pow]; exact h_step_hyp_5540)
  have h_val_hyp_20 : w.valuation L (E.c₆ / η ^ 2) ≤ 1 :=
    le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le (by rw [h_step_hyp_3686, one_pow]; exact h_step_hyp_7498)
  have polynomial_rings_eq_lem_5864 : w.valuation L (α ^ 3 - χ ^ 2) < 1 := by
    have hr : σ (h_poly_hyp_58 ^ 3 / η ^ 2) = α ^ 3 / χ ^ 2 * (h_poly_hyp_58 ^ 3 / η ^ 2) := by
      rw [map_div₀, map_pow, map_pow, h_eq_hyp_7724, h_step_hyp_5032]; field_simp
    have := val_lt_lem_50 h_det_lt_hyp_2 (val_lt_lem_10 hσ h_det_lt_hyp_2.le hr)
    rw [show α ^ 3 - χ ^ 2 = χ ^ 2 * (α ^ 3 / χ ^ 2 - 1) by field_simp, map_mul, h_val_hyp_302, one_mul]
    exact this
  have hb : w.valuation L (E.c₆ / η ^ 2 * (1 - χ ^ 2)) < 1 := by
    have hr : σ (E.c₆ / η ^ 2) = 1 / χ ^ 2 * (E.c₆ / η ^ 2) := by
      rw [map_div₀, map_pow, h_step_hyp_5032, h_step_hyp_53056]; field_simp
    have := val_lt_lem_10 hσ h_val_hyp_20 hr
    rw [show E.c₆ / η ^ 2 * (1 - χ ^ 2) = χ ^ 2 * (E.c₆ / η ^ 2 * (1 / χ ^ 2 - 1)) by
      field_simp, map_mul, h_val_hyp_302, one_mul]
    exact this
  have hc : w.valuation L (E.c₄ * h_poly_hyp_58 / η ^ 2 * (α - χ ^ 2)) < 1 := by
    have hr : σ (E.c₄ * h_poly_hyp_58 / η ^ 2) = α / χ ^ 2 * (E.c₄ * h_poly_hyp_58 / η ^ 2) := by
      rw [map_div₀, map_mul, map_pow, h_eq_hyp_7724, h_step_hyp_5032, h_eq_hyp_1426]; field_simp
    have := val_lt_lem_10 hσ h_val_hyp_322 hr
    rw [show E.c₄ * h_poly_hyp_58 / η ^ 2 * (α - χ ^ 2) =
        χ ^ 2 * (E.c₄ * h_poly_hyp_58 / η ^ 2 * (α / χ ^ 2 - 1)) by field_simp, map_mul, h_val_hyp_302, one_mul]
    exact this
  have h_eq_hyp_5816 := val_le_lem_210 h_padic_val_hyp.le (le_of_eq (map_one _))
  have h_eq_hyp_8518 := val_le_lem_210 h_step_hyp_5984.le (le_of_eq (map_one _))
  have h_step_hyp_56164 : jInv E = E.c₄ ^ 3 / E.Δ := rfl
  rcases lt_or_eq_of_le h_step_hyp_7498 with hK | hK
  · have hJ1 : w.valuation L (E.c₄ ^ 3 / E.Δ) = 1 := by
      refine le_antisymm h_step_hyp_5540 (not_lt.1 fun matrix_eq_zero_lem_168 => ?_)
      have := Valuation.map_sub_lt _ matrix_eq_zero_lem_168 hK
      rw [hrel, h_step_hyp_12192] at this
      exact lt_irrefl _ this
    have h_val_hyp_122 : w.valuation L (E.c₄ * h_poly_hyp_58 / η ^ 2) = 1 :=
      (pow_left_inj₀ zero_le zero_le (n := 3) (by norm_num)).1 (by rw [h_compact_hyp_6, hJ1, one_pow])
    have hc' := val_lt_lem_50 h_val_hyp_122 hc
    have h_step_hyp_36580 : w.valuation L (α * ((α - 1) * (α + 1))) < 1 := by
      rw [show α * ((α - 1) * (α + 1)) = (α ^ 3 - χ ^ 2) - (α - χ ^ 2) by ring]
      exact Valuation.map_sub_lt _ polynomial_rings_eq_lem_5864 hc'
    have h_step_hyp_14074 : w.valuation L (χ ^ 2 - α) < 1 := by rwa [Valuation.map_sub_swap]
    rcases val_lt_lem_234 h_eq_hyp_5816.1 h_eq_hyp_5816.2 (val_lt_lem_50 h_padic_val_hyp h_step_hyp_36580) with hm | hp1
    · exfalso
      refine matrix_linear_eq_lem_7668 hm (val_lt_lem_234 h_eq_hyp_8518.1 h_eq_hyp_8518.2 ?_)
      rw [show (χ - 1) * (χ + 1) = (χ ^ 2 - α) + (α - 1) by ring]
      exact Valuation.map_add_lt _ h_step_hyp_14074 hm
    · left
      refine ⟨hp1, ?_, ?_, ?_⟩
      · rw [show χ ^ 2 + 1 = (χ ^ 2 - α) + (α + 1) by ring]
        exact Valuation.map_add_lt _ h_step_hyp_14074 hp1
      · rw [map_div₀, map_pow, div_eq_one_iff_eq h_le_hyp_10234] at hJ1; exact hJ1
      · rw [h_step_hyp_56164, show E.c₄ ^ 3 / E.Δ - 1728 = E.c₆ ^ 2 / E.Δ by rw [← hrel]; ring]
        exact hK
  · have h_val_hyp_136 : w.valuation L (E.c₆ / η ^ 2) = 1 :=
      (pow_left_inj₀ zero_le zero_le (n := 2) (by norm_num)).1 (by rw [h_step_hyp_3686, hK, one_pow])
    have hb' := val_lt_lem_50 h_val_hyp_136 hb
    have h_val_hyp_250 : w.valuation L (χ - 1) < 1 ∨ w.valuation L (χ + 1) < 1 := by
      refine val_lt_lem_234 h_eq_hyp_8518.1 h_eq_hyp_8518.2 ?_
      rw [show (χ - 1) * (χ + 1) = -(1 - χ ^ 2) by ring, Valuation.map_neg]
      exact hb'
    have hα1 : ¬ w.valuation L (α - 1) < 1 := fun h => matrix_linear_eq_lem_7668 h h_val_hyp_250
    have h_val_hyp_286 : w.valuation L (E.c₄ ^ 3 / E.Δ) < 1 := by
      refine lt_of_le_of_ne h_step_hyp_5540 fun hJ1 => hα1 ?_
      have h_val_hyp_122 : w.valuation L (E.c₄ * h_poly_hyp_58 / η ^ 2) = 1 :=
        (pow_left_inj₀ zero_le zero_le (n := 3) (by norm_num)).1 (by rw [h_compact_hyp_6, hJ1, one_pow])
      have hc' := val_lt_lem_50 h_val_hyp_122 hc
      rw [show α - 1 = (α - χ ^ 2) - (1 - χ ^ 2) by ring]
      exact Valuation.map_sub_lt _ hc' hb'
    have h_val_hyp_150 : w.valuation L (α - 1) = 1 := le_antisymm h_eq_hyp_5816.1 (not_lt.1 hα1)
    have h31 : w.valuation L ((α - 1) * (α ^ 2 + α + 1)) < 1 := by
      rw [show (α - 1) * (α ^ 2 + α + 1) = (α ^ 3 - χ ^ 2) - (1 - χ ^ 2) by ring]
      exact Valuation.map_sub_lt _ polynomial_rings_eq_lem_5864 hb'
    have hq := val_lt_lem_50 h_val_hyp_150 h31
    set θ₁ := ξ ^ 4 with hθ₁
    have h_step_hyp_19684 : θ₁ ^ 3 = 1 := by rw [hθ₁, ← pow_mul]; exact hξ.pow_eq_one
    have h_ne_zero_hyp_1202 : θ₁ ≠ 1 := hξ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have hθ : θ₁ ^ 2 + θ₁ + 1 = 0 := by
      have : (θ₁ - 1) * (θ₁ ^ 2 + θ₁ + 1) = 0 := by rw [← sub_eq_zero.2 h_step_hyp_19684]; ring
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h_ne_zero_hyp_1202)
    have h_step_hyp_25660 : w.valuation L θ₁ = 1 :=
      (pow_left_inj₀ zero_le zero_le (n := 3) (by norm_num)).1
        (by rw [← map_pow, h_step_hyp_19684, map_one, one_pow])
    have h_val_hyp_292 : w.valuation L (θ₁ ^ 2) = 1 := by rw [map_pow, h_step_hyp_25660, one_pow]
    have hf : w.valuation L ((α - θ₁) * (α - θ₁ ^ 2)) < 1 := by
      rw [show (α - θ₁) * (α - θ₁ ^ 2) = α ^ 2 + α + 1 + (θ₁ - 1 - α) * (θ₁ ^ 2 + θ₁ + 1) by
        ring, hθ, mul_zero, add_zero]
      exact hq
    have hJ' : w.valuation L (jInv E) < 1 := by rw [h_step_hyp_56164]; exact h_val_hyp_286
    have hK' : w.valuation L E.c₆ ^ 2 = w.valuation L E.Δ := by
      rw [map_div₀, map_pow, div_eq_one_iff_eq h_le_hyp_10234] at hK; exact hK
    right
    rcases val_lt_lem_234 (val_le_lem_210 h_padic_val_hyp.le h_step_hyp_25660.le).1 (val_le_lem_210 h_padic_val_hyp.le h_val_hyp_292.le).1 hf with
      h | h
    · exact ⟨θ₁, hθ, h, h_val_hyp_250, hK', hJ'⟩
    · exact ⟨θ₁ ^ 2, by linear_combination (θ₁ ^ 2 - θ₁ + 1) * hθ, h, h_val_hyp_250, hK', hJ'⟩

lemma val_prop_lem_18 (hI : PrimeSpectrumPrimeValStruct14) (matrix_eq_zero_lem_168 : PrimeSpectrumPrimeValStruct22)
    (hG : WittSubspaceNs820 w (W.baseChange L) p) {σ : L ≃ₐ[F] L} (hσ : IsValPrimeSpectrumLtPred w σ)
    (P₀ : (W.baseChange L).toAffine.Point) (hP₀ : p • P₀ = 0) (h_ne_zero_hyp_1286 : P₀ ≠ 0)
    (h_step_hyp_40824 : w.valuation L (absDef_580 _ P₀) ^ 6 = w.valuation L (W.baseChange L).Δ)
    (S : (W.baseChange L).toAffine.Point) (hS : p • S = 0) (h_sum_hyp_82 : (abelianHeightsDef_76 W σ S).xRep ≠ S.xRep)
    (ξ : L) (hξ : IsPrimitiveRoot ξ 12) :
    (w.valuation L (absDef_580 _ (abelianHeightsDef_76 W σ P₀) / absDef_580 _ P₀ + 1) < 1 ∧
      w.valuation L ((absDef_188 _ (abelianHeightsDef_76 W σ P₀) / absDef_188 _ P₀) ^ 2 + 1) < 1 ∧
      w.valuation L (W.baseChange L).c₄ ^ 3 = w.valuation L (W.baseChange L).Δ ∧
      w.valuation L (jInv (W.baseChange L) - 1728) < 1) ∨
    (∃ θ : L, θ ^ 2 + θ + 1 = 0 ∧
      w.valuation L (absDef_580 _ (abelianHeightsDef_76 W σ P₀) / absDef_580 _ P₀ - θ) < 1 ∧
      (w.valuation L (absDef_188 _ (abelianHeightsDef_76 W σ P₀) / absDef_188 _ P₀ - 1) < 1 ∨
        w.valuation L (absDef_188 _ (abelianHeightsDef_76 W σ P₀) / absDef_188 _ P₀ + 1) < 1) ∧
      w.valuation L (W.baseChange L).c₆ ^ 2 = w.valuation L (W.baseChange L).Δ ∧
      w.valuation L (jInv (W.baseChange L)) < 1) := by
  have h_le_hyp_10234 : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using hG.hΔ
  have h_mem_hyp_3916 := val_eq_lem_386 hI matrix_eq_zero_lem_168 hG P₀ hP₀ h_ne_zero_hyp_1286
  have h_ne_zero_hyp_416 : absDef_580 _ P₀ ≠ 0 := by
    intro h; rw [h, map_zero, zero_pow (by norm_num)] at h_step_hyp_40824; exact h_le_hyp_10234 h_step_hyp_40824.symm
  have h_lt_hyp_1032 : absDef_188 _ P₀ ≠ 0 := by
    intro h; rw [h, map_zero, zero_pow (by norm_num)] at h_mem_hyp_3916; exact h_le_hyp_10234 h_mem_hyp_3916.symm
  refine abelian_heights_prop_of_val_lem_2 hG hσ h_ne_zero_hyp_416 h_lt_hyp_1032 h_step_hyp_40824 h_mem_hyp_3916 ?_ ?_
    (abelian_heights_prop_of_val_lem_4 hI matrix_eq_zero_lem_168 hG hσ P₀ hP₀ h_ne_zero_hyp_1286 h_step_hyp_40824 S hS h_sum_hyp_82) ξ hξ
  · rw [div_mul_cancel₀ _ h_ne_zero_hyp_416, (abelian_heights_eq_lem_1210 W σ P₀).1]
  · rw [div_mul_cancel₀ _ h_lt_hyp_1032, (abelian_heights_eq_lem_1210 W σ P₀).2]

end h_step_hyp_48488

end AbelianHeightsNs412

end Corollaries
