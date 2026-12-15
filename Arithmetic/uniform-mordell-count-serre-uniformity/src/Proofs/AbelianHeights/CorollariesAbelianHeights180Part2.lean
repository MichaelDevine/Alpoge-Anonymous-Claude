module
public import Proofs.AbelianHeights.CorollariesMvpolyPoly606
import Proofs.WittSubspace.PolynomialRingsNs260WittSubspaceInf

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module PowerSeries Height

private def abelianHeightsDef_180 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private lemma abelian_heights_lt_lem_156 (k : ℕ) : 0 < abelianHeightsDef_180 k := by
  unfold abelianHeightsDef_180
  positivity

private lemma log_le_lem_1628 (k : ℕ) : log (abelianHeightsDef_180 k : ℝ) = 2 ^ k * log 2 := by
  unfold abelianHeightsDef_180
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  push_cast
  ring

private lemma abelian_heights_le_lem_110 {k p : ℕ} (hp : abelianHeightsDef_180 k ≤ p) : 2 ^ k * log 2 ≤ log p := by
  have hpos : (0 : ℝ) < (abelianHeightsDef_180 k : ℝ) := by exact_mod_cast abelian_heights_lt_lem_156 k
  have hle : (abelianHeightsDef_180 k : ℝ) ≤ p := by exact_mod_cast hp
  rw [← log_le_lem_1628]
  exact Real.log_le_log hpos hle

private lemma log_le_lem_654 {p : ℕ} (hp : abelianHeightsDef_344 ≤ p) : (10 : ℝ) ^ 45 ≤ log p := by
  have hp' : abelianHeightsDef_180 160 ≤ p := hp
  have h1 := abelian_heights_le_lem_110 hp'
  have h2 : (10 : ℝ) ^ 45 ≤ 2 ^ 160 * log 2 := by
    have := Real.log_two_gt_d9
    nlinarith
  linarith

private lemma abelian_heights_eq_lem_1604 (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (x : F) : ht (algebraMap F L x) = ht x := by
  have _ : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  have abelianHeightsDef_556 : (algebraMap F L ∘ ![x, 1]) = ![algebraMap F L x, 1] := by
    funext i
    fin_cases i <;> simp
  have diff_on_diff_exists_lem_8 : logHeight₁ (algebraMap F L x) = finrank F L * logHeight₁ x := by
    rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight, ← abelianHeightsDef_556, Arithmetic2.PolynomialRingsNs260.log_height_finrank_eq_lem_34]
  have hk : (0 : ℝ) < finrank F L := Nat.cast_pos.mpr Module.finrank_pos
  rw [ht, ht, diff_on_diff_exists_lem_8, ← Module.finrank_mul_finrank ℚ F L]
  push_cast
  field_simp

private lemma abelian_heights_eq_lem_2240 {F L : Type} [Field F] [Field L] [Algebra F L]
    (W : WeierstrassCurve F) : jInv (W.baseChange L) = algebraMap F L (jInv W) := by
  rw [jInv, jInv, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ,
    map_div₀, map_pow]

private lemma val_eq_of_prime_spectrum_lem_46 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (core_arithmetic_eq_lem_23628 : w.valuation L (6 : L) = 1) :
    w.valuation L (1728 : L) = 1 := by
  have h_val_le_hyp_16 : w.valuation L (2 : L) ≤ 1 := by
    have h := w.valuation_le_one (K := L) (2 : 𝓞 L)
    exact_mod_cast h
  have h_le_hyp_12092 : w.valuation L (3 : L) ≤ 1 := by
    have h := w.valuation_le_one (K := L) (3 : 𝓞 L)
    exact_mod_cast h
  have h23 : w.valuation L (2 : L) * w.valuation L (3 : L) = 1 := by
    rw [← map_mul]
    norm_num
    exact core_arithmetic_eq_lem_23628
  have h2 : w.valuation L (2 : L) = 1 := by
    refine le_antisymm h_val_le_hyp_16 ?_
    by_contra hlt
    rw [not_le] at hlt
    have : w.valuation L (2 : L) * w.valuation L (3 : L) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' h_le_hyp_12092) hlt
    rw [h23] at this
    exact lt_irrefl _ this
  have : (1728 : L) = 6 ^ 3 * 2 ^ 3 := by norm_num
  rw [this, map_mul, map_pow, map_pow, core_arithmetic_eq_lem_23628, h2]
  simp

private lemma abelian_heights_eq_of_prime_spectrum_val_lem {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (j : L) (j₀ : ℤ) (core_arithmetic_eq_lem_23628 : w.valuation L (6 : L) = 1) (hj0 : j₀ = 0 ∨ j₀ = 1728)
    (h_eq_hyp_3334 : w.valuation L (j - j₀) < 1) : valPrimeSpectrumDef_6 w (j * (j - 1728)) = valPrimeSpectrumDef_6 w (j - j₀) := by
  have h1728 := val_eq_of_prime_spectrum_lem_46 w core_arithmetic_eq_lem_23628
  rcases hj0 with rfl | rfl
  · have polynomial_rings_eq_lem_148 : w.valuation L j < 1 := by simpa using h_eq_hyp_3334
    have hsub : w.valuation L (j - 1728) =    1 := by
      rw [(w.valuation L).map_sub_swap,
        (w.valuation L).map_sub_eq_of_lt_left (by rw [h1728]; exact polynomial_rings_eq_lem_148), h1728]
    simp only [valPrimeSpectrumDef_6, map_mul, hsub, mul_one, Int.cast_zero, sub_zero]
  · have polynomial_rings_eq_lem_148 : w.valuation L (j - 1728) < 1 := by simpa using h_eq_hyp_3334
    have hj : w.valuation L j = 1 := by
      have : j = 1728 + (j - 1728) := by ring
      rw [this, (w.valuation L).map_add_eq_of_lt_left  (by rw [h1728]; exact polynomial_rings_eq_lem_148), h1728]
    simp only [valPrimeSpectrumDef_6, map_mul, hj, one_mul]
    push_cast
    rfl

private lemma abelian_heights_le_of_prime_spectrum_val_lem_16 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {z s : L} (M : ℕ) (hz : z ≠ 0)
    (h : w.valuation L z ≤ w.valuation L s ^ M) : (M : ℤ) * valPrimeSpectrumDef_6 w s ≤ valPrimeSpectrumDef_6 w z := by
  have h_step_hyp_30824 : w.valuation L z ≠ 0 := by simpa using hz
  have hvs : w.valuation L s ^ M ≠ 0 := by
    intro h0
    exact h_step_hyp_30824 (le_antisymm (h0 ▸ h) zero_le)
  have diff_on_diff_exists_lem_8 := (WithZero.log_le_log h_step_hyp_30824 hvs).mpr h
  rw [WithZero.log_pow, nsmul_eq_mul] at diff_on_diff_exists_lem_8
  simp only [valPrimeSpectrumDef_6]
  linarith

private lemma abelian_heights_prop_of_mvpoly_poly_lem_106 {L : Type} [Field L] [NumberField L] (h_le_hyp_5670 : PrimeSpectrumLogHeightIdealNormStruct)
    (h_step_hyp_61088 : MvpolyPolyPrimeSpectrumStruct6) (p M : ℕ) (H : ℝ) (P : MvPolynomial (Fin 2) ℚ) (j j' : L)
    (S : Finset (HeightOneSpectrum (𝓞 L)))
    (hS : ∀ w ∈ S, ∃ (j₀ : ℤ) (u : L) (φ : L⟦X⟧), IsAbelianHeightsExistsPred16 p j₀ u ∧ IsMvpolyPolyCoeffEqZeroPred2 (j₀ : L) u φ ∧
      w.valuation L (6 : L) = 1 ∧ w.valuation L (j - j₀) < 1 ∧
      (∀ μ, w.valuation L (coeff μ φ) ≤ 1) ∧
      ∀ μ, w.valuation L (j' - j₀ - (trunc μ φ).eval (j - j₀)) ≤ w.valuation L (j - j₀) ^ μ)
    (hP : IsCoeffAbsMvpolyExistsPred H P) (h_mem_hyp_1406 : MvpolyPolyMvpolyStruct10 p M P)
    (coeff_ne_zero_of_val_lem : MvPolynomial.aeval ![j, j'] P ≠ 0) :
    (M : ℝ) * ∑ w ∈ S, (valPrimeSpectrumDef_6 w (j * (j - 1728)) : ℝ) * log (Ideal.absNorm w.asIdeal) ≤
      logHeight₁ (MvPolynomial.aeval ![j, j'] P) := by
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun w hw => ?_) (h_le_hyp_5670 L _ S coeff_ne_zero_of_val_lem)
  obtain ⟨j₀, u, φ, h_step_hyp_6248, h_step_hyp_44144, core_arithmetic_eq_lem_23628, h_eq_hyp_3334, hint, hcong⟩ := hS w hw
  have hj0 : j₀ = 0 ∨ j₀ = 1728 := by
    obtain ⟨a, b, θ, h | h⟩ := h_step_hyp_6248
    · exact Or.inr h.1
    · exact Or.inl h.1
  have log_height_le_lem_26 := h_mem_hyp_1406 L j₀ u φ h_step_hyp_6248 h_step_hyp_44144
  have zmodDef_48 := h_step_hyp_61088 L w P H M j₀ φ j j' hP log_height_le_lem_26 hint h_eq_hyp_3334 hcong
  have h_step_hyp_30152 := abelian_heights_le_of_prime_spectrum_val_lem_16 w M coeff_ne_zero_of_val_lem zmodDef_48
  rw [abelian_heights_eq_of_prime_spectrum_val_lem w j j₀ core_arithmetic_eq_lem_23628 hj0 h_eq_hyp_3334]
  have hN : 0 ≤ log (Ideal.absNorm w.asIdeal : ℝ) := log_natCast_nonneg _
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hN
  refine le_trans ?_ (le_max_left _ _)
  exact_mod_cast h_step_hyp_30152

private lemma log_le_lem_250 (h l : ℝ) (hl : (10 : ℝ) ^ 45 ≤ l) (hh : 0 ≤ h) :
    (10 ^ 11 * l + 2 * Real.log (99999 + 1) + 99999 * (h + (h + 100 * l))) / 10 ^ 9 ≤
      h / 5000 + l ^ 3 := by
  have diff_on_diff_exists_lem_8 : Real.log (99999 + 1) ≤ 99999 + 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have h_step_hyp_6604 : (102 : ℝ) ≤ l := le_trans (by norm_num) hl
  have hll : 102 * l ≤ l * l := by nlinarith
  have h_log_le_hyp_540 : l * l ≤ l ^ 3 := by nlinarith
  have e1 : 10 ^ 11 * l + 2 * Real.log (99999 + 1) + 99999 * (h + (h + 100 * l)) ≤
      199998 * h + 100009999900 * l + 200000 := by
    norm_num at diff_on_diff_exists_lem_8 ⊢
    linarith
  have e2 : (h / 5000 + l ^ 3) * 10 ^ 9 = 200000 * h + 1000000000 * l ^ 3 := by ring
  rw [div_le_iff₀ (by norm_num), e2]
  linarith

private lemma log_le_lem_390 (h l : ℝ) (hl : (10 : ℝ) ^ 45 ≤ l) (hh : 0 ≤ h) :
    (10 ^ 33 * l + 2 * Real.log (2 * 10 ^ 8 + 1) + 2 * 10 ^ 8 * (h + (h + 100 * l))) /
      (3 * 10 ^ 15) ≤ h / 5000 + l ^ 3 := by
  have diff_on_diff_exists_lem_8 : Real.log (2 * 10 ^ 8 + 1) ≤ 2 * 10 ^ 8 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * 10 ^ 8 + 1 by norm_num)
    linarith
  have h_ne_zero_hyp_608 : 0 ≤ l := le_trans (by positivity) hl
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : (10 : ℝ) ^ 90 ≤ l ^ 2 := by
    calc (10 : ℝ) ^ 90 = ((10 : ℝ) ^ 45) ^ 2 := by norm_num
      _ ≤ l ^ 2 := pow_le_pow_left₀ (by positivity) hl 2
  have h_log_le_hyp_540 : (10 : ℝ) ^ 90 * l ≤ l ^ 3 := by
    have e : l ^ 3 = l ^ 2 * l := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right polynomial_rings_mem_of_mvpoly_poly_lem_170 h_ne_zero_hyp_608
  rw [div_le_iff₀ (by positivity)]
  have e1 : (h / 5000 + l ^ 3) * (3 * 10 ^ 15) = 6 * 10 ^ 11 * h + 3 * 10 ^ 15 * l ^ 3 := by ring
  have e2 : (2 * 10 ^ 8 : ℝ) * (h + (h + 100 * l)) = 4 * 10 ^ 8 * h + 2 * 10 ^ 10 * l := by ring
  rw [e1, e2]
  have h_le_hyp_3688 : (1 : ℝ) ≤ l := le_trans (by norm_num) hl
  linarith

private lemma log_le_lem_904 (l : ℝ) (hl : (10 : ℝ) ^ 45 ≤ l) :
    (2 * (2 * 10 ^ 8) : ℝ) * (Real.log (4 * (2 * 10 ^ 8 + 1) ^ 2) + 10 ^ 33 * l) ≤ l ^ 3 := by
  have h_ne_zero_hyp_608 : 0 ≤ l := le_trans (by positivity) hl
  have diff_on_diff_exists_lem_8 : Real.log (4 * (2 * 10 ^ 8 + 1) ^ 2) ≤ 10 ^ 33 * l := by
    have h1 := Real.log_le_sub_one_of_pos (x := 4 * (2 * 10 ^ 8 + 1) ^ 2) (by norm_num)
    have h2 : (4 * (2 * 10 ^ 8 + 1) ^ 2 - 1 : ℝ) ≤ 10 ^ 33 * 10 ^ 45 := by norm_num
    have h3 : (10 : ℝ) ^ 33 * 10 ^ 45 ≤ 10 ^ 33 * l := by gcongr
    linarith
  have hll : (10 : ℝ) ^ 90 ≤ l * l := by
    have := mul_le_mul hl hl (by positivity) h_ne_zero_hyp_608
    have e : (10 : ℝ) ^ 45 * 10 ^ 45 = 10 ^ 90 := by norm_num
    linarith
  calc (2 * (2 * 10 ^ 8) : ℝ) * (Real.log (4 * (2 * 10 ^ 8 + 1) ^ 2) + 10 ^ 33 * l)
      ≤ (2 * (2 * 10 ^ 8) : ℝ) * (10 ^ 33 * l + 10 ^ 33 * l) := by gcongr
    _ ≤ 10 ^ 90 * l := by nlinarith
    _ ≤ (l * l) * l := by gcongr
    _ = l ^ 3 := by ring

private lemma val_eq_of_prime_spectrum_lem_54 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (h : w.valuation L (6 * p : L) = 1) :
    w.valuation L (6 : L) = 1 := by
  have core_arithmetic_eq_lem_23628 : w.valuation L (6 : L) ≤ 1 := by
    have := w.valuation_le_one (K := L) (6 : 𝓞 L)
    exact_mod_cast this
  have hp : w.valuation L (p : L) ≤ 1 := by
    have := w.valuation_le_one (K := L) (p : 𝓞 L)
    exact_mod_cast this
  rw [map_mul] at h
  refine le_antisymm core_arithmetic_eq_lem_23628 ?_
  by_contra hlt
  rw [not_le] at hlt
  have := mul_lt_one_of_lt_of_le hlt hp
  rw [h] at this
  exact lt_irrefl _ this

@[expose] public section

theorem abelian_heights_le_lem_1026 : IsAbelianHeightsEqPred986 := by
  intro h_eq_hyp_4530 hAC h_mem_hyp_2742 h_mem_hyp_2498 h_step_hyp_4916 h_le_hyp_5670 h_le_hyp_6798 h_eq_hyp_54 h_step_hyp_36448 h_step_hyp_61088 hCB h_step_hyp_39844 val_fld_6544 h_step_hyp_3308 h_step_hyp_13192 h_log_le_hyp_294 F L _ _ _ _ _ W p T S ξ
    hΔ hp hpc hξ hT hS
  by_cases h_step_hyp_47216 : ht (jInv W) ≤ log p ^ 3
  · exact Or.inl h_step_hyp_47216
  right
  have hl := log_le_lem_654 hpc
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have prop_fld_1748 : 5 ≤ p := by
    by_contra hlt
    have h4 : (p : ℝ) ≤ 4 := by exact_mod_cast (by omega : p ≤ 4)
    have h1 : log (p : ℝ) ≤ log 4 := Real.log_le_log (by linarith) h4
    have h2 : log (4 : ℝ) ≤ 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h3 : (4 : ℝ) < 10 ^ 45 := by norm_num
    linarith
  obtain ⟨B, hB0, h_step_hyp_20692, hBc, h_step_hyp_31994⟩ := h_step_hyp_36448 hAC h_le_hyp_6798 h_eq_hyp_54 p hp hpc
  obtain ⟨A, combinatoricsGraphDef_90, h_step_hyp_34548, hAv, hAB⟩ := val_fld_6544 hAC h_mem_hyp_2742 h_mem_hyp_2498 h_le_hyp_6798 h_eq_hyp_54 hCB h_step_hyp_39844 p B hp hpc hB0 h_step_hyp_20692
  clear hpc
  have combinatorics_graph_ne_zero_lem_98 : 0 ≤ log (p : ℝ) := by linarith [show (0 : ℝ) < 10 ^ 45 by positivity]
  have hpos : 0 ≤ ht (jInv W) := by
    have : 0 ≤ log (p : ℝ) ^ 3 := by positivity
    linarith [not_le.mp h_step_hyp_47216]
  have h_step_hyp_38906 : jInv (W.baseChange L) = algebraMap F L (jInv W) := abelian_heights_eq_lem_2240 W
  have h_witt_ne_zero_hyp : (W.baseChange L).Δ ≠ 0 := by
    change (W.map (algebraMap F L)).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).mpr hΔ
  have h_step_hyp_59622 : ht (algebraMap F L (jInv W)) = ht (jInv W) := abelian_heights_eq_lem_1604 F L (jInv W)
  have h_step_hyp_41228 : ht (abelianHeightsDef_226 (W.baseChange L) p T) ≤ ht (jInv W) + 100 * log p := by
    have := h_eq_hyp_4530 L (W.baseChange L) p T h_witt_ne_zero_hyp hp prop_fld_1748 hT
    rwa [h_step_hyp_38906, h_step_hyp_59622] at this
  have hS' : ∀ w ∈ S, ∃ (j₀ : ℤ) (u : L) (φ : L⟦X⟧), IsAbelianHeightsExistsPred16 p j₀ u ∧
      IsMvpolyPolyCoeffEqZeroPred2 (j₀ : L) u φ ∧ w.valuation L (6 : L) = 1 ∧
      w.valuation L (algebraMap F L (jInv W) - j₀) < 1 ∧
      (∀ μ, w.valuation L (coeff μ φ) ≤ 1) ∧
      ∀ μ, w.valuation L (abelianHeightsDef_226 (W.baseChange L) p T - j₀ -
        (trunc μ φ).eval (algebraMap F L (jInv W) - j₀)) ≤
          w.valuation L (algebraMap F L (jInv W) - j₀) ^ μ := by
    intro w hw
    obtain ⟨j₀, u, φ, hm, ha, hc, hμ⟩ := h_step_hyp_4916 F L W p T w ξ hΔ hp prop_fld_1748 hT hξ (hS w hw)
    rw [h_step_hyp_38906] at hc hμ
    exact ⟨j₀, u, φ, hm, ha, val_eq_of_prime_spectrum_lem_54 w p (hS w hw).1, hc, fun μ => (hμ μ).1,
      fun μ => (hμ μ).2⟩
  have hsum : (∑ w ∈ S, (valPrimeSpectrumDef_6 w (algebraMap F L (jInv W * (jInv W - 1728))) : ℝ) *
      log (Ideal.absNorm w.asIdeal)) = ∑ w ∈ S, (valPrimeSpectrumDef_6 w (algebraMap F L (jInv W) *
        (algebraMap F L (jInv W) - 1728)) : ℝ) * log (Ideal.absNorm w.asIdeal) := by
    simp only [map_mul, map_sub, map_ofNat]
  rw [hsum]
  have IsPolyCoeffNatDegLePred6 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_mem_hyp_3830 : ∀ (P : MvPolynomial (Fin 2) ℚ) (M D : ℕ) (H : ℝ), 0 < M → 1 ≤ H →
      (∀ i, P.degreeOf i ≤ D) → IsCoeffAbsMvpolyExistsPred H P → MvpolyPolyMvpolyStruct10 p M P →
      MvPolynomial.aeval ![algebraMap F L (jInv W), abelianHeightsDef_226 (W.baseChange L) p T] P ≠ 0 →
      (∑ w ∈ S, (valPrimeSpectrumDef_6 w (algebraMap F L (jInv W) * (algebraMap F L (jInv W) - 1728)) : ℝ) *
        log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤
          (Real.log H + 2 * Real.log (D + 1) +
            D * (ht (jInv W) + (ht (jInv W) + 100 * log p))) / M := by
    intro P M D H hM hH h_eq_hyp_4996 hPc h_step_hyp_25710 coeff_ne_zero_of_val_lem
    have linear_recurrence_eq_lem_486 := abelian_heights_prop_of_mvpoly_poly_lem_106 h_le_hyp_5670 h_step_hyp_61088 p M H P _ _ S hS' hPc h_step_hyp_25710 coeff_ne_zero_of_val_lem
    have linear_recurrence_eq_lem_500 := h_log_le_hyp_294 L P D H (algebraMap F L (jInv W)) (abelianHeightsDef_226 (W.baseChange L) p T) hH h_eq_hyp_4996 hPc
    rw [h_step_hyp_59622] at linear_recurrence_eq_lem_500
    have linear_recurrence_eq_lem_320 : logHeight₁ (MvPolynomial.aeval
        ![algebraMap F L (jInv W), abelianHeightsDef_226 (W.baseChange L) p T] P) =
        finrank ℚ L * ht (MvPolynomial.aeval
          ![algebraMap F L (jInv W), abelianHeightsDef_226 (W.baseChange L) p T] P) := by
      unfold ht
      field_simp
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have hD0 : (0 : ℝ) ≤ D := by positivity
    have linear_recurrence_eq_lem_844 : ht (MvPolynomial.aeval
        ![algebraMap F L (jInv W), abelianHeightsDef_226 (W.baseChange L) p T] P) ≤
        Real.log H + 2 * Real.log (D + 1) + D * (ht (jInv W) + (ht (jInv W) + 100 * log p)) :=
      linear_recurrence_eq_lem_500.trans (by nlinarith [h_step_hyp_41228])
    rw [div_le_div_iff₀ IsPolyCoeffNatDegLePred6 hMr]
    nlinarith [mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_844 IsPolyCoeffNatDegLePred6.le]
  have h_step_hyp_16512 : ∀ i, B.degreeOf i ≤ 99999 := fun i => by have := h_step_hyp_20692 i; omega
  have h_le_hyp_1782 : (1 : ℝ) ≤ (p : ℝ) ^ 10 ^ 11 := one_le_pow₀ hp1
  have h_step_hyp_49376 : (1 : ℝ) ≤ (p : ℝ) ^ 10 ^ 33 := one_le_pow₀ hp1
  by_cases h_step_hyp_42790 : MvPolynomial.aeval ![algebraMap F L (jInv W), abelianHeightsDef_226 (W.baseChange L) p T] B = 0
  · by_cases h_step_hyp_17798 : MvPolynomial.aeval
        ![algebraMap F L (jInv W), abelianHeightsDef_226 (W.baseChange L) p T] A = 0
    · exfalso
      have h_mem_hyp_4314 : IsCoeffAbsMvpolyExistsPred ((p : ℝ) ^ 10 ^ 33) B := fun m => by
        obtain ⟨z, hz, hzb⟩ := hBc m
        exact ⟨z, hz, hzb.trans (pow_le_pow_right₀ hp1 (by norm_num))⟩
      obtain ⟨f, core_arithmetic_eq_zero_lem_46, matrix_eq_lem_1888, hfz⟩ := h_step_hyp_13192 A B (2 * 10 ^ 8) ((p : ℝ) ^ 10 ^ 33) h_step_hyp_49376 hAB combinatoricsGraphDef_90
        (fun i => (h_step_hyp_16512 i).trans (by norm_num)) h_step_hyp_34548 h_mem_hyp_4314
      have h_step_hyp_20038 := hfz L _ _ h_step_hyp_17798 h_step_hyp_42790
      have h_mem_hyp_1680 : Polynomial.aeval (jInv W) f = 0 := by
        apply (algebraMap F L).injective
        rw [← Polynomial.aeval_algebraMap_apply, map_zero]
        exact h_step_hyp_20038
      have witt_subspace_prop_of_mvpoly_poly_lem_138 := h_step_hyp_3308 F f (jInv W) core_arithmetic_eq_zero_lem_46 h_mem_hyp_1680
      obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr core_arithmetic_eq_zero_lem_46
      have h_lt_hyp_1232 : 0 < ∑ i ∈ f.support, |(f.coeff i : ℝ)| := by
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun k _ => abs_nonneg _) hi)
        exact abs_pos.mpr (by exact_mod_cast Polynomial.mem_support_iff.mp hi)
      have diff_on_diff_exists_lem_8 := Real.log_le_log h_lt_hyp_1232 matrix_eq_lem_1888
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at diff_on_diff_exists_lem_8
      push_cast at diff_on_diff_exists_lem_8
      have := log_le_lem_904 (log p) hl
      norm_num at this diff_on_diff_exists_lem_8
      linarith [not_le.mp h_step_hyp_47216]
    · refine (h_mem_hyp_3830 A (3 * 10 ^ 15) (2 * 10 ^ 8) _ (by norm_num) h_step_hyp_49376 combinatoricsGraphDef_90 h_step_hyp_34548 hAv h_step_hyp_17798).trans ?_
      rw [Real.log_pow]
      push_cast
      have := log_le_lem_390 (ht (jInv W)) (log p) hl hpos
      linarith
  · refine (h_mem_hyp_3830 B (10 ^ 9) 99999 _ (by norm_num) h_le_hyp_1782 h_step_hyp_16512 hBc h_step_hyp_31994 h_step_hyp_42790).trans ?_
    rw [Real.log_pow]
    push_cast
    have := log_le_lem_250 (ht (jInv W)) (log p) hl hpos
    linarith

end

end Corollaries
