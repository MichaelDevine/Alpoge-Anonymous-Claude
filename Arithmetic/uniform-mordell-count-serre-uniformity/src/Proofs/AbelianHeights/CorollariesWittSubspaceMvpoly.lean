module
public import Proofs.AbelianHeights.CorollariesDetPrimeZmod
public import Proofs.AbelianHeights.AbelianHeightsLiftNsLiftNeZeroPrime

@[expose] public section

namespace Corollaries

open AbcStatement AbelianHeightsLiftNs IsDedekindDomain NumberField Real Module
open scoped Classical

private theorem witt_subspace_prop_of_mvpoly_poly_lem_206 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (p : ℕ)
    (hp : 13 ≤ p) (x y : F) (L : Type) [Field L] [NumberField L] [Algebra F L] (r : Fin 2 → L)
    (hr : ∀ i, r i ≠ 0) (hx : algebraMap F L x = r 0 + r 1) (hy : algebraMap F L y = r 0 * r 1)
    (hloc : ∀ (P : HeightOneSpectrum (𝓞 L)) (i : Fin 2),
        (0 ≤ valPrimeSpectrumDef_6 P (algebraMap F L (jInv W)) → valPrimeSpectrumDef_6 P (r i) ≤ 12 * (p - 1) * valPrimeSpectrumDef_6 P (6 : L)) ∧
        (valPrimeSpectrumDef_6 P (algebraMap F L (jInv W)) < 0 →
          valPrimeSpectrumDef_6 P (r i) ≤ (p - 1) * valPrimeSpectrumDef_6 P (algebraMap F L (jInv W)) ∨
          p * valPrimeSpectrumDef_6 P (r i) = -(p - 1) * valPrimeSpectrumDef_6 P (algebraMap F L (jInv W))))
    (h1 : ∀ w : HeightOneSpectrum (𝓞 F), 1 < w.valuation F (jInv W) → w.valuation F (p : F) = 1 →
      ¬ (w.valuation F x < 1 ∧ w.valuation F y < 1))
    (h2 : ∀ w : HeightOneSpectrum (𝓞 F), 1 < w.valuation F (jInv W) → w.valuation F (p : F) < 1 →
      -((p : ℤ) ^ 2 - 1) * valPrimeSpectrumDef_6 w (jInv W) ≤ 12 * valPrimeSpectrumDef_6 w (p : F) ∨
        ¬ (w.valuation F x < 1 ∧ w.valuation F y < 1))
    (w : HeightOneSpectrum (𝓞 F)) :
    valPrimeSpectrumDef_6 w y + ((p : ℤ) - 2) * max 0 (-valPrimeSpectrumDef_6 w (jInv W)) ≤
      24 * p * valPrimeSpectrumDef_6 w ((6 : ℕ) : F) + valPrimeSpectrumDef_6 w (p : F) := by
  obtain ⟨P, e, he, h_eq_hyp_998⟩ := val_lt_of_prime_spectrum_lem_4 (L := L) w
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, map_zero] at hy
    exact mul_ne_zero (hr 0) (hr 1) hy.symm
  have hpz : (13 : ℤ) ≤ p := by exact_mod_cast hp
  have h_norm_hyp_18 : (0 : ℤ) < e := by exact_mod_cast he
  have core_arithmetic_eq_lem_23628 : 0 ≤ valPrimeSpectrumDef_6 w ((6 : ℕ) : F) := abelian_heights_le_lem_142 w 6
  have hpo : 0 ≤ valPrimeSpectrumDef_6 w (p : F) := abelian_heights_le_lem_142 w p
  set O := valPrimeSpectrumDef_6 w (jInv W) with hO
  set a := valPrimeSpectrumDef_6 P (r 0) with ha
  set b := valPrimeSpectrumDef_6 P (r 1) with hb
  have hab : (e : ℤ) * valPrimeSpectrumDef_6 w y = a + b := by
    rw [← (h_eq_hyp_998 y).2, hy, abelian_heights_eq_lem_828 P (hr 0) (hr 1)]
  have h_step_hyp_2880 : valPrimeSpectrumDef_6 P (algebraMap F L (jInv W)) = e * O := (h_eq_hyp_998 _).2
  have h_step_hyp_21638 : valPrimeSpectrumDef_6 P (6 : L) = e * valPrimeSpectrumDef_6 w ((6 : ℕ) : F) := by
    rw [← (h_eq_hyp_998 _).2, map_natCast]
    norm_num
  rcases le_or_gt 0 O with h_mem_hyp_552 | h_mem_hyp_552
  · have hj0 : 0 ≤ valPrimeSpectrumDef_6 P (algebraMap F L (jInv W)) := by rw [h_step_hyp_2880]; positivity
    have ha' := (hloc P 0).1 hj0
    have hb' := (hloc P 1).1 hj0
    rw [h_step_hyp_21638, ← ha] at ha'
    rw [h_step_hyp_21638, ← hb] at hb'
    have hm : max 0 (-O) = 0 := max_eq_left (by linarith)
    rw [hm, mul_zero, add_zero]
    have key : (e : ℤ) * valPrimeSpectrumDef_6 w y ≤ e * (24 * (p - 1) * valPrimeSpectrumDef_6 w ((6 : ℕ) : F)) := by
      rw [hab]; nlinarith
    have := le_of_mul_le_mul_left key h_norm_hyp_18
    nlinarith
  · have h_step_hyp_4050 : valPrimeSpectrumDef_6 P (algebraMap F L (jInv W)) < 0 := by
      rw [h_step_hyp_2880]; exact mul_neg_of_pos_of_neg h_norm_hyp_18 h_mem_hyp_552
    have ha' := (hloc P 0).2 h_step_hyp_4050
    have hb' := (hloc P 1).2 h_step_hyp_4050
    rw [h_step_hyp_2880, ← ha] at ha'
    rw [h_step_hyp_2880, ← hb] at hb'
    set E := (e : ℤ) * O with hE
    have hm : max 0 (-O) = -O := max_eq_right (by linarith)
    rw [hm]
    have h_mem_hyp_2528 : (e : ℤ) * O < 0 := mul_neg_of_pos_of_neg h_norm_hyp_18 h_mem_hyp_552
    have h_step_hyp_47216 : (p * a = -(p - 1) * (e * O) ∧ p * b = -(p - 1) * (e * O)) →
        w.valuation F x < 1 ∧ w.valuation F y < 1 := by
      rintro ⟨h0, h_eq_hyp_8490⟩
      have hpa : 0 < a := by nlinarith
      have hpb : 0 < b := by nlinarith
      have v0 := (val_iff_lem_368 P (hr 0)).1 hpa
      have v1 := (val_iff_lem_368 P (hr 1)).1 hpb
      refine ⟨?_, ?_⟩
      · have hxv : P.valuation L (algebraMap F L x) < 1 := by
          rw [hx]; exact Valuation.map_add_lt _ v0 v1
        rw [(h_eq_hyp_998 x).1] at hxv
        exact (pow_lt_one_iff he.ne').mp hxv
      · have : 0 < valPrimeSpectrumDef_6 w y := by
          have : 0 < (e : ℤ) * valPrimeSpectrumDef_6 w y := by rw [hab]; linarith
          exact pos_of_mul_pos_right this h_norm_hyp_18.le
        exact (val_iff_lem_368 w hy0).1 this
    have h_ne_hyp_74 : 1 < w.valuation F (jInv W) := (val_iff_of_prime_spectrum_lem_24 w _).1 h_mem_hyp_552
    have canon : ¬ (p * a = -(p - 1) * (e * O) ∧ p * b = -(p - 1) * (e * O)) →
        valPrimeSpectrumDef_6 w y + (p - 2) * -O ≤ 24 * p * valPrimeSpectrumDef_6 w ((6 : ℕ) : F) + valPrimeSpectrumDef_6 w (p : F) := by
      intro hnot
      have key : (p : ℤ) * (e * valPrimeSpectrumDef_6 w y) ≤ p * ((p - 2) * (e * O)) := by
        rw [hab]
        have hp0 : (0 : ℤ) ≤ p := by linarith
        rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
        · have s : a + b ≤ (p - 2) * E := by nlinarith
          exact mul_le_mul_of_nonneg_left s hp0
        · nlinarith [mul_le_mul_of_nonneg_left ha' hp0]
        · nlinarith [mul_le_mul_of_nonneg_left hb' hp0]
        · exact absurd ⟨ha', hb'⟩ hnot
      have linear_recurrence_eq_lem_500 := le_of_mul_le_mul_left key (by linarith)
      have linear_recurrence_eq_lem_320 : (e : ℤ) * valPrimeSpectrumDef_6 w y ≤ e * ((p - 2) * O) := by linarith
      have := le_of_mul_le_mul_left linear_recurrence_eq_lem_320 h_norm_hyp_18
      nlinarith
    rcases (val_le_lem_128 w p).lt_or_eq with core_arithmetic_eq_lem_15176 | core_arithmetic_eq_lem_15176
    · rcases h2 w h_ne_hyp_74 core_arithmetic_eq_lem_15176 with h_step_hyp_30152 | hnc
      ·
        have matrixLinearDef_800 : a ≤ -(e * O) := by
          rcases ha' with ha' | ha'
          · nlinarith
          · nlinarith
        have coreArithmeticDef_352 : b ≤ -(e * O) := by
          rcases hb' with hb' | hb'
          · nlinarith
          · nlinarith
        have linear_recurrence_eq_lem_320 : (e : ℤ) * valPrimeSpectrumDef_6 w y ≤ e * (-2 * O) := by rw [hab]; linarith
        have linear_recurrence_eq_lem_844 := le_of_mul_le_mul_left linear_recurrence_eq_lem_320 h_norm_hyp_18
        have linear_recurrence_eq_lem_372 : 12 * ((p : ℤ) * -O) ≤ 12 * valPrimeSpectrumDef_6 w (p : F) := by nlinarith
        nlinarith
      · exact canon (fun h => hnc (h_step_hyp_47216 h))
    · exact canon (fun h => h1 w h_ne_hyp_74 core_arithmetic_eq_lem_15176 (h_step_hyp_47216 h))
private theorem norm_le_lem_838 {F : Type} [Field F] (p : ℕ) (j x y : F)
    (hy : y ≠ 0)
    (φ : F →+* ℂ)
    (h3 : ∀ r : ℂ, r ^ 2 - φ x * r + φ y = 0 → -log (max 1 ‖φ j‖) - 24 * log p - 1000 ≤ log ‖r‖)
    (h4 : log (max 1 ‖φ j‖) ≤ 8 * log p ^ 20 ∨ ∃ r : ℂ, r ^ 2 - φ x * r + φ y = 0 ∧
      ((p : ℝ) - 1) * (log (max 1 ‖φ j‖) - 10) ≤ log ‖r‖ + 20 * log p) :
    ((p : ℝ) - 2) * log (max 1 ‖φ j‖) - (8 * p * log p ^ 20 + 10 * p + 48 * log p + 2000) ≤
      log ‖φ y‖ := by
  have matrix_eq_zero_lem_168 : 0 ≤ log (max 1 ‖φ j‖) := Real.log_nonneg (le_max_left _ _)
  have hL : 0 ≤ log (p : ℝ) := Real.log_natCast_nonneg p
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hB : 0 ≤ 8 * (p : ℝ) * log p ^ 20 := by positivity
  have h_step_hyp_10300 : φ y ≠ 0 := (map_ne_zero φ).2 hy
  have split : ∀ s : ℂ, s ^ 2 - φ x * s + φ y = 0 →
      log ‖φ y‖ = log ‖s‖ + log ‖φ x - s‖ ∧ (φ x - s) ^ 2 - φ x * (φ x - s) + φ y = 0 := by
    intro s hs
    have e1 : φ y = s * (φ x - s) := by linear_combination hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [zero_mul] at e1
      exact h_step_hyp_10300 e1
    have hs1 : φ x - s ≠ 0 := by
      intro h
      rw [h, mul_zero] at e1
      exact h_step_hyp_10300 e1
    refine ⟨?_, by linear_combination hs⟩
    rw [e1, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hs0) (norm_ne_zero_iff.2 hs1)]
  rcases h4 with h_step_hyp_47216 | ⟨s, hs, h_eq_hyp_6070⟩
  · obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 - φ x * s + φ y = 0 := by
      obtain ⟨d, hd⟩ := IsAlgClosed.exists_eq_mul_self (discrim (1 : ℂ) (-φ x) (φ y))
      obtain ⟨s, hs⟩ := exists_quadratic_eq_zero (one_ne_zero) ⟨d, hd⟩
      exact ⟨s, by linear_combination hs⟩
    obtain ⟨e, hs'⟩ := split s hs
    have a1 := h3 s hs
    have a2 := h3 _ hs'
    have : (p : ℝ) * log (max 1 ‖φ j‖) ≤ p * (8 * log p ^ 20) :=
      mul_le_mul_of_nonneg_left h_step_hyp_47216 hp0
    nlinarith
  · obtain ⟨e, hs'⟩ := split s hs
    have a2 := h3 _ hs'
    nlinarith

private theorem inf_place_log_abs_eq_lem {t : ℝ} (ht : 0 ≤ t) : log (max 1 t) = log⁺ t := by
  rcases le_total t 1 with h | h
  · rw [max_eq_left h, Real.log_one, Real.posLog, max_eq_left (Real.log_nonpos ht h)]
  · rw [max_eq_right h, Real.posLog, max_eq_right (Real.log_nonneg h)]

private theorem mvpoly_poly_inf_place_exists_lem {F : Type} [Field F] (v : InfinitePlace F)
    (n : ℕ) :
    v (n : F) = n := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

private theorem prime_spectrum_ideal_norm_eq_of_sum_lem_2 {F : Type} [Field F] [NumberField F] {n : ℕ} (hn : n ≠ 0) :
    ∑ᶠ w : HeightOneSpectrum (𝓞 F), (valPrimeSpectrumDef_6 w (n : F) : ℝ) * log (Ideal.absNorm w.asIdeal) =
      finrank ℚ F * log n := by
  rw [← prime_spectrum_ideal_norm_prop_of_inf_place_sum_lem (by exact_mod_cast hn : (n : F) ≠ 0)]
  simp_rw [mvpoly_poly_inf_place_exists_lem]
  rw [← Finset.sum_mul, inf_place_finrank_eq_of_sum_lem]

private theorem log_height_finrank_le_of_prime_spectrum_inf_place_lem {F : Type} [Field F] [NumberField F] (j y : F) (hy : y ≠ 0)
    (c' k : ℤ)
    (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) (B : ℝ)
    (hfin : ∀ w : HeightOneSpectrum (𝓞 F),
      valPrimeSpectrumDef_6 w y + c' * max 0 (-valPrimeSpectrumDef_6 w j) ≤ k * valPrimeSpectrumDef_6 w (m : F) + valPrimeSpectrumDef_6 w (n : F))
    (hinf : ∀ v : InfinitePlace F, (c' : ℝ) * log⁺ (v j) - B ≤ log (v y)) :
    (c' : ℝ) * Height.logHeight₁ j ≤ finrank ℚ F * (B + k * log m + log n) := by
  have val_fld_4070 : ∀ w : HeightOneSpectrum (𝓞 F), 0 ≤ log (Ideal.absNorm w.asIdeal : ℝ) :=
    fun w => Real.log_natCast_nonneg _
  have fin := (((prime_spectrum_supp_eq_lem_2 y).union (prime_spectrum_supp_eq_lem_2 j)).union
    ((prime_spectrum_supp_eq_lem_2 (m : F)).union (prime_spectrum_supp_eq_lem_2 (n : F))))
  set S := fin.toFinset with hS
  have out : ∀ (z : F) (w : HeightOneSpectrum (𝓞 F)), z = y ∨ z = j ∨ z = (m : F) ∨ z = (n : F) →
      w ∉ S → valPrimeSpectrumDef_6 w z = 0 := by
    intro z w hz hw
    by_contra h
    apply hw
    rw [hS, Set.Finite.mem_toFinset]
    rcases hz with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have toS : ∀ f : HeightOneSpectrum (𝓞 F) → ℝ, (∀ w ∉ S, f w = 0) → ∑ᶠ w, f w = ∑ w ∈ S, f w := by
    intro f hf
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra h
    exact hw (hf w h)
  have mvpolyPolyMvpolyDef_202 := prime_spectrum_ideal_norm_prop_of_inf_place_sum_lem hy
  rw [toS _ (fun w hw => by rw [out y w (Or.inl rfl) hw]; simp)] at mvpolyPolyMvpolyDef_202
  have em := prime_spectrum_ideal_norm_eq_of_sum_lem_2 (F := F) hm
  rw [toS _ (fun w hw => by rw [out _ w (Or.inr (Or.inr (Or.inl rfl))) hw]; simp)] at em
  have en := prime_spectrum_ideal_norm_eq_of_sum_lem_2 (F := F) hn
  rw [toS _ (fun w hw => by rw [out _ w (Or.inr (Or.inr (Or.inr rfl))) hw]; simp)] at en
  have artin_galois_eq_lem_8148 := prime_spectrum_ideal_norm_prop_of_inf_place_log_height_lem j
  rw [toS _ (fun w hw => by rw [out j w (Or.inr (Or.inl rfl)) hw]; simp)] at artin_galois_eq_lem_8148
  have hsum : ∑ w ∈ S, ((valPrimeSpectrumDef_6 w y + c' * max 0 (-valPrimeSpectrumDef_6 w j) : ℤ) : ℝ) *
        log (Ideal.absNorm w.asIdeal : ℝ) ≤
      ∑ w ∈ S, ((k * valPrimeSpectrumDef_6 w (m : F) + valPrimeSpectrumDef_6 w (n : F) : ℤ) : ℝ) *
        log (Ideal.absNorm w.asIdeal : ℝ) :=
    Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hfin w) (val_fld_4070 w)
  have l1 : ∑ w ∈ S, ((valPrimeSpectrumDef_6 w y + c' * max 0 (-valPrimeSpectrumDef_6 w j) : ℤ) : ℝ) *
      log (Ideal.absNorm w.asIdeal : ℝ) =
      ∑ w ∈ S, (valPrimeSpectrumDef_6 w y : ℝ) * log (Ideal.absNorm w.asIdeal : ℝ) +
        (c' : ℝ) * ∑ w ∈ S, ((max 0 (-valPrimeSpectrumDef_6 w j) : ℤ) : ℝ) * log (Ideal.absNorm w.asIdeal : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    push_cast
    ring
  have r1 : ∑ w ∈ S, ((k * valPrimeSpectrumDef_6 w (m : F) + valPrimeSpectrumDef_6 w (n : F) : ℤ) : ℝ) *
      log (Ideal.absNorm w.asIdeal : ℝ) =
      (k : ℝ) * ∑ w ∈ S, (valPrimeSpectrumDef_6 w (m : F) : ℝ) * log (Ideal.absNorm w.asIdeal : ℝ) +
        ∑ w ∈ S, (valPrimeSpectrumDef_6 w (n : F) : ℝ) * log (Ideal.absNorm w.asIdeal : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    push_cast
    ring
  have h_sum_hyp_260 : ∑ v : InfinitePlace F, (v.mult : ℝ) * ((c' : ℝ) * log⁺ (v j) - B) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * log (v y) :=
    Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg _)
  have sqrtNormIntegralDef : ∑ v : InfinitePlace F, (v.mult : ℝ) * ((c' : ℝ) * log⁺ (v j) - B) =
      (c' : ℝ) * ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v j) - B * finrank ℚ F := by
    rw [← inf_place_finrank_eq_of_sum_lem, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [l1, r1, em, en] at hsum
  rw [sqrtNormIntegralDef] at h_sum_hyp_260
  rw [artin_galois_eq_lem_8148, mul_add]
  have eq : (k : ℝ) * (finrank ℚ F * log m) + finrank ℚ F * log n + B * finrank ℚ F =
      finrank ℚ F * (B + k * log m + log n) := by ring
  linarith

private theorem abelian_heights_le_lem_264 {P L : ℝ} (hP : 100 ≤ P) (hL : 100 ≤ L) (hLP : L ≤ P) :
    8 * P * L ^ 20 + 10 * P + 48 * L + 2000 + 24 * P * log 6 + L ≤ (P - 2) * L ^ 21 := by
  have ht : 100 ≤ L ^ 20 := le_trans hL (le_self_pow₀ (by linarith) (by norm_num))
  have h_eq_hyp_1320 : log 6 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)
    linarith
  have f1 : P * log 6 ≤ P * 5 := mul_le_mul_of_nonneg_left h_eq_hyp_1320 (by linarith)
  have f2 : P * 100 ≤ P * L ^ 20 := mul_le_mul_of_nonneg_left ht (by linarith)
  have linear_recurrence_eq_lem_228 : (P - 2) * 100 * L ^ 20 ≤ (P - 2) * L * L ^ 20 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by linarith)) (by positivity)
  have linear_recurrence_eq_lem_836 : 0 ≤ L ^ 20 * (90 * P - 200) := mul_nonneg (by positivity) (by linarith)
  have artin_galois_ne_zero_lem_184 : L ^ 21 = L * L ^ 20 := by ring
  rw [artin_galois_ne_zero_lem_184]
  nlinarith

private def IsCoreArithmeticLePred346 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private theorem core_arithmetic_le_lem_2740 : abelianHeightsDef_344 = IsCoreArithmeticLePred346 160 := rfl

private theorem abelian_heights_le_lem_940 (k : ℕ) (hk : 8 ≤ k) : 2 ^ 200 ≤ IsCoreArithmeticLePred346 k :=
  Nat.pow_le_pow_right (by norm_num)
    (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk))

private theorem combinatorics_graph_ne_lem_6 {p : ℕ} (hp : abelianHeightsDef_344 ≤ p) :
    2 ^ 200 ≤ p ∧ (100 : ℝ) ≤ log p := by
  have h0 : 2 ^ 200 ≤ abelianHeightsDef_344 :=
    core_arithmetic_le_lem_2740 ▸ abelian_heights_le_lem_940 160 (by norm_num)
  have h1 : 2 ^ 200 ≤ p := le_trans h0 hp
  refine ⟨h1, ?_⟩
  have h2 : (2 : ℝ) ^ 200 ≤ p := by exact_mod_cast h1
  have h3 : Real.exp 100 ≤ 2 ^ 200 := by
    have e : Real.exp 100 = Real.exp 1 ^ 100 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc Real.exp 1 ^ 100 ≤ (3 : ℝ) ^ 100 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) 100
      _ ≤ 2 ^ 200 := by norm_num
  calc (100 : ℝ) = log (Real.exp 100) := (Real.log_exp 100).symm
    _ ≤ log p := Real.log_le_log (Real.exp_pos 100) (h3.trans h2)

theorem abelian_heights_eq_lem_1666 : IsWittSubspaceEqPred1290 := by
  intro hloc F _ _ W p T x y hΔ hp hpc h_step_hyp_4030 hxy h1 h2 h3 h4
  obtain ⟨h_le_hyp_2518, hL⟩ := combinatorics_graph_ne_lem_6 hpc
  have h_le_hyp_10920 : 13 ≤ p := le_trans (by norm_num) h_le_hyp_2518
  have hP : (100 : ℝ) ≤ p := by
    have : (100 : ℕ) ≤ p := le_trans (by norm_num) h_le_hyp_2518
    exact_mod_cast this
  refine abelian_heights_prop_of_prime_spectrum_prime_lem_28 W p T x y hΔ hp (by omega) h_step_hyp_4030.1 hxy hloc _ ?_
  intro L _ _ _ r hr hx hy hlr
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, map_zero] at hy
    exact mul_ne_zero (hr 0) (hr 1) hy.symm
  have key := log_height_finrank_le_of_prime_spectrum_inf_place_lem (jInv W) y hy0 ((p : ℤ) - 2) (24 * p) 6 p (by norm_num)
    hp.ne_zero (8 * p * log p ^ 20 + 10 * p + 48 * log p + 2000)
    (fun w => witt_subspace_prop_of_mvpoly_poly_lem_206 W p h_le_hyp_10920 x y L r hr hx hy hlr h1 h2 w)
    (fun v => by
      have := norm_le_lem_838 p (jInv W) x y hy0 v.embedding (h3 v.embedding) (h4 v.embedding)
      rw [inf_place_log_abs_eq_lem (norm_nonneg _), InfinitePlace.norm_embedding_eq,
        InfinitePlace.norm_embedding_eq] at this
      push_cast
      exact this)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hLP : log (p : ℝ) ≤ p := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < p)
    linarith
  have num := abelian_heights_le_lem_264 hP hL hLP
  unfold ht
  rw [div_le_iff₀ hd]
  push_cast at key
  have hc : (0 : ℝ) < p - 2 := by linarith
  have : ((p : ℝ) - 2) * Height.logHeight₁ (jInv W) ≤
      ((p : ℝ) - 2) * (log p ^ 21 * finrank ℚ F) := by
    nlinarith
  exact le_of_mul_le_mul_left this hc

end Corollaries
