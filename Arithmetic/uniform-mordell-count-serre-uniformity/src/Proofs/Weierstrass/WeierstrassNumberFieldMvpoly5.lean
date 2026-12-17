module
public import Proofs.NumberField.NumberFieldMvpolyPoly105
import Proofs.NumberField.NumberFieldPlaceFinrankEq3

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module PowerSeries Height

private def auxDef_2559 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private lemma aux_lt_lem_1333 (k : ℕ) : 0 < auxDef_2559 k := by
  unfold auxDef_2559
  positivity

private lemma log_eq_lem_109 (k : ℕ) : log (auxDef_2559 k : ℝ) = 2 ^ k * log 2 := by
  unfold auxDef_2559
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  push_cast
  ring

private lemma log_le_lem_68 {k p : ℕ} (hp : auxDef_2559 k ≤ p) : 2 ^ k * log 2 ≤ log p := by
  have hpos : (0 : ℝ) < (auxDef_2559 k : ℝ) := by exact_mod_cast aux_lt_lem_1333 k
  have hle : (auxDef_2559 k : ℝ) ≤ p := by exact_mod_cast hp
  rw [← log_eq_lem_109]
  exact Real.log_le_log hpos hle

private lemma log_le_lem_332 {p : ℕ} (hp : auxDef_5059 ≤ p) : (10 : ℝ) ^ 45 ≤ log p := by
  have hp' : auxDef_2559 160 ≤ p := hp
  have h1 := log_le_lem_68 hp'
  have h2 : (10 : ℝ) ^ 45 ≤ 2 ^ 160 * log 2 := by
    have := Real.log_two_gt_d9
    nlinarith
  linarith

private lemma alg_hom_eq_of_number_field_lem_4 (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (x : F) : ht (algebraMap F L x) = ht x := by
  have _ : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  have aux_sym_7047 : (algebraMap F L ∘ ![x, 1]) = ![algebraMap F L x, 1] := by
    funext i
    fin_cases i <;> simp
  have aux_sym_5417 : logHeight₁ (algebraMap F L x) = finrank F L * logHeight₁ x := by
    rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight, ← aux_sym_7047, aux_sym_5167.AuxStruct51.finrank_alg_hom_eq_lem_5]
  have hk : (0 : ℝ) < finrank F L := Nat.cast_pos.mpr Module.finrank_pos
  rw [ht, ht, aux_sym_5417, ← Module.finrank_mul_finrank ℚ F L]
  push_cast
  field_simp

private lemma aux_eq_lem_11570 {F L : Type} [Field F] [Field L] [Algebra F L]
    (W : WeierstrassCurve F) : aux_sym_4971 (W.baseChange L) = algebraMap F L (aux_sym_4971 W) := by
  rw [aux_sym_4971, aux_sym_4971, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ,
    map_div₀, map_pow]

private lemma eq_of_number_field_lem_42 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (aux_sym_10106 : w.valuation L (6 : L) = 1) :
    w.valuation L (1728 : L) = 1 := by
  have h_step_31538 : w.valuation L (2 : L) ≤ 1 := by
    have h := w.valuation_le_one (K := L) (2 : 𝓞 L)
    exact_mod_cast h
  have h_step_43518 : w.valuation L (3 : L) ≤ 1 := by
    have h := w.valuation_le_one (K := L) (3 : 𝓞 L)
    exact_mod_cast h
  have h23 : w.valuation L (2 : L) * w.valuation L (3 : L) = 1 := by
    rw [← map_mul]
    norm_num
    exact aux_sym_10106
  have h2 : w.valuation L (2 : L) = 1 := by
    refine le_antisymm h_step_31538 ?_
    by_contra hlt
    rw [not_le] at hlt
    have : w.valuation L (2 : L) * w.valuation L (3 : L) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' h_step_43518) hlt
    rw [h23] at this
    exact lt_irrefl _ this
  have : (1728 : L) = 6 ^ 3 * 2 ^ 3 := by norm_num
  rw [this, map_mul, map_pow, map_pow, aux_sym_10106, h2]
  simp

private lemma eq_of_number_field_lem_7 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (j : L) (j₀ : ℤ) (aux_sym_10106 : w.valuation L (6 : L) = 1) (hj0 : j₀ = 0 ∨ j₀ = 1728)
    (h_step_18966 : w.valuation L (j - j₀) < 1) : aux_sym_7900 w (j * (j - 1728)) = aux_sym_7900 w (j - j₀) := by
  have h1728 := eq_of_number_field_lem_42 w aux_sym_10106
  rcases hj0 with rfl | rfl
  · have aux_sym_446 : w.valuation L j < 1 := by simpa using h_step_18966
    have hsub : w.valuation L (j - 1728) =    1 := by
      rw [(w.valuation L).map_sub_swap,
        (w.valuation L).map_sub_eq_of_lt_left (by rw [h1728]; exact aux_sym_446), h1728]
    simp only [aux_sym_7900, map_mul, hsub, mul_one, Int.cast_zero, sub_zero]
  · have aux_sym_446 : w.valuation L (j - 1728) < 1 := by simpa using h_step_18966
    have hj : w.valuation L j = 1 := by
      have : j = 1728 + (j - 1728) := by ring
      rw [this, (w.valuation L).map_add_eq_of_lt_left  (by rw [h1728]; exact aux_sym_446), h1728]
    simp only [aux_sym_7900, map_mul, hj, one_mul]
    push_cast
    rfl

private lemma le_of_number_field_lem_107 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {z s : L} (M : ℕ) (hz : z ≠ 0)
    (h : w.valuation L z ≤ w.valuation L s ^ M) : (M : ℤ) * aux_sym_7900 w s ≤ aux_sym_7900 w z := by
  have h_step_27208 : w.valuation L z ≠ 0 := by simpa using hz
  have hvs : w.valuation L s ^ M ≠ 0 := by
    intro h0
    exact h_step_27208 (le_antisymm (h0 ▸ h) zero_le)
  have aux_sym_5417 := (WithZero.log_le_log h_step_27208 hvs).mpr h
  rw [WithZero.log_pow, nsmul_eq_mul] at aux_sym_5417
  simp only [aux_sym_7900]
  linarith

private lemma mvpoly_ideal_le_of_number_field_lem {L : Type} [Field L] [NumberField L] (h_step_20369 : numberFieldIdealLogDef_4)
    (h_step_54047 : numberFieldMvpolyPowerSeriesDef_3) (p M : ℕ) (H : ℝ) (P : MvPolynomial (Fin 2) ℚ) (j j' : L)
    (S : Finset (HeightOneSpectrum (𝓞 L)))
    (hS : ∀ w ∈ S, ∃ (j₀ : ℤ) (u : L) (φ : L⟦X⟧), auxDef_1142 p j₀ u ∧ auxDef_9398 (j₀ : L) u φ ∧
      w.valuation L (6 : L) = 1 ∧ w.valuation L (j - j₀) < 1 ∧
      (∀ μ, w.valuation L (coeff μ φ) ≤ 1) ∧
      ∀ μ, w.valuation L (j' - j₀ - (trunc μ φ).eval (j - j₀)) ≤ w.valuation L (j - j₀) ^ μ)
    (hP : mvpolyCoeffDef_11 H P) (h_step_17180 : mvpolyPowerSeriesAevalDef_2 p M P)
    (aux_sym_8036 : MvPolynomial.aeval ![j, j'] P ≠ 0) :
    (M : ℝ) * ∑ w ∈ S, (aux_sym_7900 w (j * (j - 1728)) : ℝ) * log (Ideal.absNorm w.asIdeal) ≤
      logHeight₁ (MvPolynomial.aeval ![j, j'] P) := by
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun w hw => ?_) (h_step_20369 L _ S aux_sym_8036)
  obtain ⟨j₀, u, φ, h_step_5457, h_step_38998, aux_sym_10106, h_step_18966, hint, hcong⟩ := hS w hw
  have hj0 : j₀ = 0 ∨ j₀ = 1728 := by
    obtain ⟨a, b, θ, h | h⟩ := h_step_5457
    · exact Or.inr h.1
    · exact Or.inl h.1
  have aux_sym_2075 := h_step_17180 L j₀ u φ h_step_5457 h_step_38998
  have aux_sym_1515 := h_step_54047 L w P H M j₀ φ j j' hP aux_sym_2075 hint h_step_18966 hcong
  have h_step_26621 := le_of_number_field_lem_107 w M aux_sym_8036 aux_sym_1515
  rw [eq_of_number_field_lem_7 w j j₀ aux_sym_10106 hj0 h_step_18966]
  have hN : 0 ≤ log (Ideal.absNorm w.asIdeal : ℝ) := log_natCast_nonneg _
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hN
  refine le_trans ?_ (le_max_left _ _)
  exact_mod_cast h_step_26621

private lemma log_le_lem_129 (h l : ℝ) (hl : (10 : ℝ) ^ 45 ≤ l) (hh : 0 ≤ h) :
    (10 ^ 11 * l + 2 * Real.log (99999 + 1) + 99999 * (h + (h + 100 * l))) / 10 ^ 9 ≤
      h / 5000 + l ^ 3 := by
  have aux_sym_5417 : Real.log (99999 + 1) ≤ 99999 + 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have h_step_5762 : (102 : ℝ) ≤ l := le_trans (by norm_num) hl
  have hll : 102 * l ≤ l * l := by nlinarith
  have h_step_27671 : l * l ≤ l ^ 3 := by nlinarith
  have e1 : 10 ^ 11 * l + 2 * Real.log (99999 + 1) + 99999 * (h + (h + 100 * l)) ≤
      199998 * h + 100009999900 * l + 200000 := by
    norm_num at aux_sym_5417 ⊢
    linarith
  have e2 : (h / 5000 + l ^ 3) * 10 ^ 9 = 200000 * h + 1000000000 * l ^ 3 := by ring
  rw [div_le_iff₀ (by norm_num), e2]
  linarith

private lemma log_le_lem_200 (h l : ℝ) (hl : (10 : ℝ) ^ 45 ≤ l) (hh : 0 ≤ h) :
    (10 ^ 33 * l + 2 * Real.log (2 * 10 ^ 8 + 1) + 2 * 10 ^ 8 * (h + (h + 100 * l))) /
      (3 * 10 ^ 15) ≤ h / 5000 + l ^ 3 := by
  have aux_sym_5417 : Real.log (2 * 10 ^ 8 + 1) ≤ 2 * 10 ^ 8 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * 10 ^ 8 + 1 by norm_num)
    linarith
  have h_step_17229 : 0 ≤ l := le_trans (by positivity) hl
  have aux_sym_7560 : (10 : ℝ) ^ 90 ≤ l ^ 2 := by
    calc (10 : ℝ) ^ 90 = ((10 : ℝ) ^ 45) ^ 2 := by norm_num
      _ ≤ l ^ 2 := pow_le_pow_left₀ (by positivity) hl 2
  have h_step_27671 : (10 : ℝ) ^ 90 * l ≤ l ^ 3 := by
    have e : l ^ 3 = l ^ 2 * l := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right aux_sym_7560 h_step_17229
  rw [div_le_iff₀ (by positivity)]
  have e1 : (h / 5000 + l ^ 3) * (3 * 10 ^ 15) = 6 * 10 ^ 11 * h + 3 * 10 ^ 15 * l ^ 3 := by ring
  have e2 : (2 * 10 ^ 8 : ℝ) * (h + (h + 100 * l)) = 4 * 10 ^ 8 * h + 2 * 10 ^ 10 * l := by ring
  rw [e1, e2]
  have h_step_13364 : (1 : ℝ) ≤ l := le_trans (by norm_num) hl
  linarith

private lemma log_le_lem_472 (l : ℝ) (hl : (10 : ℝ) ^ 45 ≤ l) :
    (2 * (2 * 10 ^ 8) : ℝ) * (Real.log (4 * (2 * 10 ^ 8 + 1) ^ 2) + 10 ^ 33 * l) ≤ l ^ 3 := by
  have h_step_17229 : 0 ≤ l := le_trans (by positivity) hl
  have aux_sym_5417 : Real.log (4 * (2 * 10 ^ 8 + 1) ^ 2) ≤ 10 ^ 33 * l := by
    have h1 := Real.log_le_sub_one_of_pos (x := 4 * (2 * 10 ^ 8 + 1) ^ 2) (by norm_num)
    have h2 : (4 * (2 * 10 ^ 8 + 1) ^ 2 - 1 : ℝ) ≤ 10 ^ 33 * 10 ^ 45 := by norm_num
    have h3 : (10 : ℝ) ^ 33 * 10 ^ 45 ≤ 10 ^ 33 * l := by gcongr
    linarith
  have hll : (10 : ℝ) ^ 90 ≤ l * l := by
    have := mul_le_mul hl hl (by positivity) h_step_17229
    have e : (10 : ℝ) ^ 45 * 10 ^ 45 = 10 ^ 90 := by norm_num
    linarith
  calc (2 * (2 * 10 ^ 8) : ℝ) * (Real.log (4 * (2 * 10 ^ 8 + 1) ^ 2) + 10 ^ 33 * l)
      ≤ (2 * (2 * 10 ^ 8) : ℝ) * (10 ^ 33 * l + 10 ^ 33 * l) := by gcongr
    _ ≤ 10 ^ 90 * l := by nlinarith
    _ ≤ (l * l) * l := by gcongr
    _ = l ^ 3 := by ring

private lemma eq_of_number_field_lem_45 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (h : w.valuation L (6 * p : L) = 1) :
    w.valuation L (6 : L) = 1 := by
  have aux_sym_10106 : w.valuation L (6 : L) ≤ 1 := by
    have := w.valuation_le_one (K := L) (6 : 𝓞 L)
    exact_mod_cast this
  have hp : w.valuation L (p : L) ≤ 1 := by
    have := w.valuation_le_one (K := L) (p : 𝓞 L)
    exact_mod_cast this
  rw [map_mul] at h
  refine le_antisymm aux_sym_10106 ?_
  by_contra hlt
  rw [not_le] at hlt
  have := mul_lt_one_of_lt_of_le hlt hp
  rw [h] at this
  exact lt_irrefl _ this

@[expose] public section

theorem aux_lem_28712 : auxDef_12051 := by
  intro h_step_26224 hAC h_step_35558 h_step_32240 h_step_4319 h_step_20369 h_step_24403 h_step_484 h_step_32164 h_step_54047 hCB h_step_35176 aux_sym_10652 h_step_2868 h_step_11635 h_step_15213 F L _ _ _ _ _ W p T S ξ
    hΔ hp hpc hξ hT hS
  by_cases h_step_41736 : ht (aux_sym_4971 W) ≤ log p ^ 3
  · exact Or.inl h_step_41736
  right
  have hl := log_le_lem_332 hpc
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have aux_sym_8215 : 5 ≤ p := by
    by_contra hlt
    have h4 : (p : ℝ) ≤ 4 := by exact_mod_cast (by omega : p ≤ 4)
    have h1 : log (p : ℝ) ≤ log 4 := Real.log_le_log (by linarith) h4
    have h2 : log (4 : ℝ) ≤ 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h3 : (4 : ℝ) < 10 ^ 45 := by norm_num
    linarith
  obtain ⟨B, hB0, h_step_18310, hBc, h_step_28211⟩ := h_step_32164 hAC h_step_24403 h_step_484 p hp hpc
  obtain ⟨A, aux_sym_1012, h_step_30459, hAv, hAB⟩ := aux_sym_10652 hAC h_step_35558 h_step_32240 h_step_24403 h_step_484 hCB h_step_35176 p B hp hpc hB0 h_step_18310
  clear hpc
  have aux_sym_2101 : 0 ≤ log (p : ℝ) := by linarith [show (0 : ℝ) < 10 ^ 45 by positivity]
  have hpos : 0 ≤ ht (aux_sym_4971 W) := by
    have : 0 ≤ log (p : ℝ) ^ 3 := by positivity
    linarith [not_le.mp h_step_41736]
  have h_step_34372 : aux_sym_4971 (W.baseChange L) = algebraMap F L (aux_sym_4971 W) := aux_eq_lem_11570 W
  have h_step_39509 : (W.baseChange L).Δ ≠ 0 := by
    change (W.map (algebraMap F L)).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).mpr hΔ
  have h_step_52762 : ht (algebraMap F L (aux_sym_4971 W)) = ht (aux_sym_4971 W) := alg_hom_eq_of_number_field_lem_4 F L (aux_sym_4971 W)
  have h_step_36397 : ht (weierstrassFinsetSumDef_2 (W.baseChange L) p T) ≤ ht (aux_sym_4971 W) + 100 * log p := by
    have := h_step_26224 L (W.baseChange L) p T h_step_39509 hp aux_sym_8215 hT
    rwa [h_step_34372, h_step_52762] at this
  have hS' : ∀ w ∈ S, ∃ (j₀ : ℤ) (u : L) (φ : L⟦X⟧), auxDef_1142 p j₀ u ∧
      auxDef_9398 (j₀ : L) u φ ∧ w.valuation L (6 : L) = 1 ∧
      w.valuation L (algebraMap F L (aux_sym_4971 W) - j₀) < 1 ∧
      (∀ μ, w.valuation L (coeff μ φ) ≤ 1) ∧
      ∀ μ, w.valuation L (weierstrassFinsetSumDef_2 (W.baseChange L) p T - j₀ -
        (trunc μ φ).eval (algebraMap F L (aux_sym_4971 W) - j₀)) ≤
          w.valuation L (algebraMap F L (aux_sym_4971 W) - j₀) ^ μ := by
    intro w hw
    obtain ⟨j₀, u, φ, hm, ha, hc, hμ⟩ := h_step_4319 F L W p T w ξ hΔ hp aux_sym_8215 hT hξ (hS w hw)
    rw [h_step_34372] at hc hμ
    exact ⟨j₀, u, φ, hm, ha, eq_of_number_field_lem_45 w p (hS w hw).1, hc, fun μ => (hμ μ).1,
      fun μ => (hμ μ).2⟩
  have hsum : (∑ w ∈ S, (aux_sym_7900 w (algebraMap F L (aux_sym_4971 W * (aux_sym_4971 W - 1728))) : ℝ) *
      log (Ideal.absNorm w.asIdeal)) = ∑ w ∈ S, (aux_sym_7900 w (algebraMap F L (aux_sym_4971 W) *
        (algebraMap F L (aux_sym_4971 W) - 1728)) : ℝ) * log (Ideal.absNorm w.asIdeal) := by
    simp only [map_mul, map_sub, map_ofNat]
  rw [hsum]
  have aux_sym_8921 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_step_49023 : ∀ (P : MvPolynomial (Fin 2) ℚ) (M D : ℕ) (H : ℝ), 0 < M → 1 ≤ H →
      (∀ i, P.degreeOf i ≤ D) → mvpolyCoeffDef_11 H P → mvpolyPowerSeriesAevalDef_2 p M P →
      MvPolynomial.aeval ![algebraMap F L (aux_sym_4971 W), weierstrassFinsetSumDef_2 (W.baseChange L) p T] P ≠ 0 →
      (∑ w ∈ S, (aux_sym_7900 w (algebraMap F L (aux_sym_4971 W) * (algebraMap F L (aux_sym_4971 W) - 1728)) : ℝ) *
        log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤
          (Real.log H + 2 * Real.log (D + 1) +
            D * (ht (aux_sym_4971 W) + (ht (aux_sym_4971 W) + 100 * log p))) / M := by
    intro P M D H hM hH h_step_28935 hPc h_step_22719 aux_sym_8036
    have aux_sym_5336 := mvpoly_ideal_le_of_number_field_lem h_step_20369 h_step_54047 p M H P _ _ S hS' hPc h_step_22719 aux_sym_8036
    have aux_sym_5555 := h_step_15213 L P D H (algebraMap F L (aux_sym_4971 W)) (weierstrassFinsetSumDef_2 (W.baseChange L) p T) hH h_step_28935 hPc
    rw [h_step_52762] at aux_sym_5555
    have aux_sym_3657 : logHeight₁ (MvPolynomial.aeval
        ![algebraMap F L (aux_sym_4971 W), weierstrassFinsetSumDef_2 (W.baseChange L) p T] P) =
        finrank ℚ L * ht (MvPolynomial.aeval
          ![algebraMap F L (aux_sym_4971 W), weierstrassFinsetSumDef_2 (W.baseChange L) p T] P) := by
      unfold ht
      field_simp
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have hD0 : (0 : ℝ) ≤ D := by positivity
    have aux_sym_9236 : ht (MvPolynomial.aeval
        ![algebraMap F L (aux_sym_4971 W), weierstrassFinsetSumDef_2 (W.baseChange L) p T] P) ≤
        Real.log H + 2 * Real.log (D + 1) + D * (ht (aux_sym_4971 W) + (ht (aux_sym_4971 W) + 100 * log p)) :=
      aux_sym_5555.trans (by nlinarith [h_step_36397])
    rw [div_le_div_iff₀ aux_sym_8921 hMr]
    nlinarith [mul_le_mul_of_nonneg_left aux_sym_9236 aux_sym_8921.le]
  have h_step_14542 : ∀ i, B.degreeOf i ≤ 99999 := fun i => by have := h_step_18310 i; omega
  have h_step_6656 : (1 : ℝ) ≤ (p : ℝ) ^ 10 ^ 11 := one_le_pow₀ hp1
  have h_step_43708 : (1 : ℝ) ≤ (p : ℝ) ^ 10 ^ 33 := one_le_pow₀ hp1
  by_cases h_step_37778 : MvPolynomial.aeval ![algebraMap F L (aux_sym_4971 W), weierstrassFinsetSumDef_2 (W.baseChange L) p T] B = 0
  · by_cases h_step_15700 : MvPolynomial.aeval
        ![algebraMap F L (aux_sym_4971 W), weierstrassFinsetSumDef_2 (W.baseChange L) p T] A = 0
    · exfalso
      have h_step_55322 : mvpolyCoeffDef_11 ((p : ℝ) ^ 10 ^ 33) B := fun m => by
        obtain ⟨z, hz, hzb⟩ := hBc m
        exact ⟨z, hz, hzb.trans (pow_le_pow_right₀ hp1 (by norm_num))⟩
      obtain ⟨f, aux_sym_706, aux_sym_6822, hfz⟩ := h_step_11635 A B (2 * 10 ^ 8) ((p : ℝ) ^ 10 ^ 33) h_step_43708 hAB aux_sym_1012
        (fun i => (h_step_14542 i).trans (by norm_num)) h_step_30459 h_step_55322
      have h_step_17731 := hfz L _ _ h_step_15700 h_step_37778
      have h_step_20863 : Polynomial.aeval (aux_sym_4971 W) f = 0 := by
        apply (algebraMap F L).injective
        rw [← Polynomial.aeval_algebraMap_apply, map_zero]
        exact h_step_17731
      have aux_sym_5102 := h_step_2868 F f (aux_sym_4971 W) aux_sym_706 h_step_20863
      obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr aux_sym_706
      have h_step_30092 : 0 < ∑ i ∈ f.support, |(f.coeff i : ℝ)| := by
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun k _ => abs_nonneg _) hi)
        exact abs_pos.mpr (by exact_mod_cast Polynomial.mem_support_iff.mp hi)
      have aux_sym_5417 := Real.log_le_log h_step_30092 aux_sym_6822
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at aux_sym_5417
      push_cast at aux_sym_5417
      have := log_le_lem_472 (log p) hl
      norm_num at this aux_sym_5417
      linarith [not_le.mp h_step_41736]
    · refine (h_step_49023 A (3 * 10 ^ 15) (2 * 10 ^ 8) _ (by norm_num) h_step_43708 aux_sym_1012 h_step_30459 hAv h_step_15700).trans ?_
      rw [Real.log_pow]
      push_cast
      have := log_le_lem_200 (ht (aux_sym_4971 W)) (log p) hl hpos
      linarith
  · refine (h_step_49023 B (10 ^ 9) 99999 _ (by norm_num) h_step_6656 h_step_14542 hBc h_step_28211 h_step_37778).trans ?_
    rw [Real.log_pow]
    push_cast
    have := log_le_lem_129 (ht (aux_sym_4971 W)) (log p) hl hpos
    linarith

end

end AuxNs3019
