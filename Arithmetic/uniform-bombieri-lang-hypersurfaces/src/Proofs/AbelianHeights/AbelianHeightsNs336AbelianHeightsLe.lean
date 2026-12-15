module
public import Proofs.AbelianHeights.AbelianHeightsNs374NormEq334

@[expose] public section


namespace Corollaries.CoreArithmeticNs3564.AbelianHeightsNs336

open Real Filter Topology Corollaries.CoreArithmeticNs3564.AbelianHeightsNs374

theorem abelian_heights_le_lem_966 (E A B d l S P : ℝ) (hl : 10 ≤ l) (hd : 0 < d) (hdl : d * l ≤ 1 / 4) (hE : 0 ≤ E)
    (hB0 : 0 ≤ B) (hB : B ≤ A) (hS : S ≤ (2 * π * d) ^ 2 * E) (hP0 : 0 ≤ P)
    (hP : P ≤ B / d ^ 2 + 300 * l ^ 2 * A) : S * P ≤ A * (325 * l ^ 2 * E) := by
  have hA : 0 ≤ A := hB0.trans hB
  have h_sum_hyp_280 : π ^ 2 ≤ 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  have h_le_hyp_13588 : (d * l) ^ 2 ≤ 1 / 16 := by nlinarith [mul_pos hd (by linarith : (0 : ℝ) < l)]
  calc S * P ≤ ((2 * π * d) ^ 2 * E) * (B / d ^ 2 + 300 * l ^ 2 * A) :=
        mul_le_mul hS hP hP0 (by positivity)
    _ = 4 * π ^ 2 * E * B + 1200 * π ^ 2 * (d * l) ^ 2 * E * A := by
        field_simp; ring
    _ ≤ 4 * 16 * E * A + 1200 * 16 * (1 / 16) * E * A := by gcongr
    _ ≤ A * (325 * l ^ 2 * E) := by
        have h_le_hyp_11280 : (100 : ℝ) ≤ l ^ 2 := by nlinarith
        have h_step_hyp_8266 : 0 ≤ E * A := by positivity
        nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_11280 h_step_hyp_8266]

theorem abelian_heights_le_lem_60 (E A B l S P : ℝ) (hE : 0 ≤ E) (hB : B ≤ A) (hS : S ≤ E)
    (hP0 : 0 ≤ P) (hP : P ≤ 16 * l ^ 2 * B + 300 * l ^ 2 * A) : S * P ≤ A * (325 * l ^ 2 * E) := by
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 ≤ l ^ 2 := sq_nonneg l
  have h1 : P ≤ 316 * l ^ 2 * A := by nlinarith
  have hA : 0 ≤ 316 * l ^ 2 * A := hP0.trans h1
  calc S * P ≤ E * (316 * l ^ 2 * A) := mul_le_mul hS h1 hP0 hE
    _ ≤ A * (325 * l ^ 2 * E) := by nlinarith [mul_nonneg hE hA]

theorem norm_abs_le_lem_116 (h_finrank_le_hyp_28 : AbelianHeightsNs540) (p : ℕ) (hp : Odd p) (Λ : PeriodPair) (h_step_hyp_26672 : ArtinGaloisNs2306 Λ)
    (l Y : ℝ) (hl : 10 ≤ l) (hτ : ‖Λ.ω₂ / Λ.ω₁‖ ≤ l) (ω σ : ℂ)
    (h_step_hyp_43084 : ω = Λ.ω₁ ∧ σ = Λ.ω₂ / Λ.ω₁ ∨ ω = Λ.ω₂ ∧ σ = Λ.ω₁ / Λ.ω₂) (hσ : 1 / (2 * l) ≤ |σ.im|)
    (a : Fin 2 → ZMod p) (u : ℂ) (hu : |u.im| < Y + 1 + 1 / l)
    (hnot : ω / 2 + u * ω / p + polynomialRingsDef_88 Λ a ∉ Λ.lattice) :
    ‖prodDef_160 σ ⌊(Y + 2) / |σ.im|⌋₊ u ^ 2 * Λ.weierstrassP (ω / 2 + u * ω / p + polynomialRingsDef_88 Λ a)‖ ≤
      (p / ‖Λ.ω₁‖) ^ 2 * (325 * l ^ 2 * Real.exp (2 * π * (2 * ⌊(Y + 2) / |σ.im|⌋₊ + 1) *
        (|u.im| + ⌊(Y + 2) / |σ.im|⌋₊ * |σ.im|))) := by
  set K := ⌊(Y + 2) / |σ.im|⌋₊ with hK
  set z := ω / 2 + u * ω / p + polynomialRingsDef_88 Λ a with hz
  set E := Real.exp (2 * π * (2 * K + 1) * (|u.im| + K * |σ.im|)) with h_step_hyp_46612
  have h_ne_zero_hyp_608 : 0 < l := by linarith
  have h_le_hyp_11494 : 0 < |σ.im| := lt_of_lt_of_le (by positivity) hσ
  have h1 : Λ.ω₁ ≠ 0 := by simpa using Λ.indep.ne_zero 0
  have h_step_hyp_2520 : ω ≠ 0 := by
    rcases h_step_hyp_43084 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact h1
    · simpa using Λ.indep.ne_zero 1
  have h_norm_hyp_156 : ‖Λ.ω₁‖ ≤ ‖ω‖ := by
    rcases h_step_hyp_43084 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact le_rfl
    · exact h_step_hyp_26672.1
  have hp1 : (1 : ℝ) ≤ p := by
    obtain ⟨r, rfl⟩ := hp; push_cast; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hn1 : 0 < ‖Λ.ω₁‖ := norm_pos_iff.mpr h1
  have h_norm_lt_hyp_62 : 0 < ‖ω‖ := norm_pos_iff.mpr h_step_hyp_2520
  set A := (p / ‖Λ.ω₁‖) ^ 2 with h_step_hyp_60346
  have h_ne_zero_hyp_1368 : 0 ≤ A := by positivity
  have hA : (p / ‖ω‖) ^ 2 ≤ A := by
    have : (p : ℝ) / ‖ω‖ ≤ p / ‖Λ.ω₁‖ := div_le_div_of_nonneg_left (by positivity) hn1 h_norm_hyp_156
    exact pow_le_pow_left₀ (by positivity) this 2
  have h_norm_le_hyp_178 : 300 * ‖Λ.ω₂ / Λ.ω₁‖ ^ 2 / ‖Λ.ω₁‖ ^ 2 ≤ 300 * l ^ 2 * A := by
    have hτ2 : ‖Λ.ω₂ / Λ.ω₁‖ ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hτ 2
    have hp2 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    rw [h_step_hyp_60346, div_pow]
    calc 300 * ‖Λ.ω₂ / Λ.ω₁‖ ^ 2 / ‖Λ.ω₁‖ ^ 2 ≤ 300 * l ^ 2 / ‖Λ.ω₁‖ ^ 2 := by gcongr
      _ = 300 * l ^ 2 * (1 / ‖Λ.ω₁‖ ^ 2) := by ring
      _ ≤ 300 * l ^ 2 * ((p : ℝ) ^ 2 / ‖Λ.ω₁‖ ^ 2) := by gcongr
  have hdist : ∀ w ∈ Λ.lattice, ∃ j k : ℤ, ‖z - w‖ = ‖ω‖ / p * ‖u - (j - 1 / 2 + k * σ)‖ := by
    intro w hw
    obtain ⟨j, k, hjk⟩ := abelian_heights_eq_of_zmod_lem_24 p Λ ω σ a hp h_step_hyp_43084 w hw
    exact ⟨j, k, by rw [hz, hjk u, norm_mul, norm_div, Complex.norm_natCast]⟩
  have h_eq_hyp_5414 := (h_finrank_le_hyp_28 Λ h_step_hyp_26672).1 z
  have hE : ‖prodDef_160 σ K u ^ 2‖ ≤ E := exp_norm_abs_le_lem_22 σ u K
  have h_step_hyp_4904 : 0 < E := Real.exp_pos _
  have hY : 0 ≤ Y + 2 := by
    have : 1 / l ≤ 1 := by rw [div_le_one h_ne_zero_hyp_608]; linarith
    linarith [abs_nonneg u.im]
  have h_lt_hyp_74 : 1 / l + 1 / (4 * l) ≤ 1 := by
    rw [div_add_div _ _ h_ne_zero_hyp_608.ne' (by positivity), div_le_one (by positivity)]; nlinarith
  rw [norm_mul]
  by_cases h_step_hyp_47996 : ∃ j k : ℤ, ‖u - (j - 1 / 2 + k * σ)‖ < 1 / (4 * l)
  · obtain ⟨j₀, k₀, h₀⟩ := h_step_hyp_47996
    set d := ‖u - (j₀ - 1 / 2 + k₀ * σ)‖ with hd
    have hk₀ : |k₀| ≤ (K : ℤ) := by
      apply abs_le_lem_1582 σ Y k₀ h_le_hyp_11494
      have core_arithmetic_eq_of_has_deriv_lem : |(k₀ : ℝ)| * |σ.im| ≤ |u.im| + d := by
        rw [← abs_mul, ← norm_abs_le_lem_92 σ j₀ k₀]
        have h2 := Complex.abs_im_le_norm (u - (j₀ - 1 / 2 + k₀ * σ))
        rw [Complex.sub_im] at h2
        have h3 := abs_sub u.im (u.im - ((j₀ : ℂ) - 1 / 2 + k₀ * σ).im)
        rw [sub_sub_cancel] at h3
        linarith
      linarith
    rcases (norm_nonneg (u - (j₀ - 1 / 2 + k₀ * σ))).eq_or_lt with core_arithmetic_exists_lem_828 | core_arithmetic_exists_lem_828
    · have hu0 : u = j₀ - 1 / 2 + k₀ * σ := sub_eq_zero.mp (norm_eq_zero.mp core_arithmetic_exists_lem_828.symm)
      rw [hu0, abelian_heights_eq_zero_of_abs_lem σ K j₀ k₀ hk₀]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, norm_zero, zero_mul]
      positivity
    · rw [← hd] at core_arithmetic_exists_lem_828
      have hδ : ∀ w ∈ Λ.lattice, ‖ω‖ / p * d ≤ ‖z - w‖ := by
        intro w hw
        obtain ⟨j, k, hjk⟩ := hdist w hw
        rw [hjk]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        by_cases h_lt_hyp_428 : j = j₀ ∧ k = k₀
        · obtain ⟨rfl, rfl⟩ := h_lt_hyp_428; exact le_rfl
        · have hsep := norm_le_of_abs_lem_44 σ l (by linarith) hσ j k j₀ k₀ h_lt_hyp_428
          have h_eq_hyp_6180 : ‖((j : ℂ) - 1 / 2 + k * σ) - (j₀ - 1 / 2 + k₀ * σ)‖ ≤
              ‖u - (j - 1 / 2 + k * σ)‖ + d := by
            calc _ = ‖(u - (j₀ - 1 / 2 + k₀ * σ)) - (u - (j - 1 / 2 + k * σ))‖ := by ring_nf
              _ ≤ ‖u - (j₀ - 1 / 2 + k₀ * σ)‖ + ‖u - (j - 1 / 2 + k * σ)‖ := norm_sub_le _ _
              _ = _ := by rw [hd]; ring
          have : 1 / (2 * l) = 2 * (1 / (4 * l)) := by field_simp; norm_num
          linarith
      have hP := h_eq_hyp_5414 (‖ω‖ / p * d) (by positivity) hδ
      have h_step_hyp_53726 : π * d ≤ 1 := by
        have h_eq_hyp_7690 : d ≤ 1 / 4 := by
          have : 1 / (4 * l) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
        nlinarith [Real.pi_lt_four, Real.pi_pos]
      have hS := exp_norm_abs_le_lem_16 σ u K j₀ k₀ hk₀ h_step_hyp_53726
      rw [← hd] at hS
      have hinv : (‖ω‖ / p * d)⁻¹ ^ 2 = (p / ‖ω‖) ^ 2 / d ^ 2 := by
        field_simp
      rw [hinv] at hP
      have hP' : ‖Λ.weierstrassP z‖ ≤ (p / ‖ω‖) ^ 2 / d ^ 2 + 300 * l ^ 2 * A := by linarith
      have hdl : d * l ≤ 1 / 4 := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * l)).mp (by rw [one_div] at h₀ ⊢; exact h₀)
        linarith
      exact abelian_heights_le_lem_966 E A _ d l _ _ hl core_arithmetic_exists_lem_828 hdl h_step_hyp_4904.le (by positivity) hA hS (norm_nonneg _) hP'
  · simp only [not_exists, not_lt] at h_step_hyp_47996
    have hδ : ∀ w ∈ Λ.lattice, ‖ω‖ / p * (1 / (4 * l)) ≤ ‖z - w‖ := by
      intro w hw
      obtain ⟨j, k, hjk⟩ := hdist w hw
      rw [hjk]
      exact mul_le_mul_of_nonneg_left (h_step_hyp_47996 j k) (by positivity)
    have hP := h_eq_hyp_5414 _ (by positivity) hδ
    have hinv : (‖ω‖ / p * (1 / (4 * l)))⁻¹ ^ 2 = 16 * l ^ 2 * (p / ‖ω‖) ^ 2 := by
      field_simp; ring
    rw [hinv] at hP
    exact abelian_heights_le_lem_60 E A _ l _ _ h_step_hyp_4904.le hA hE (norm_nonneg _) (by linarith)

theorem exp_le_lem_460 (l Y s c : ℝ) (K : ℕ) (hl : 10 ≤ l) (h_eq_hyp_1020 : l ≤ Y) (hs0 : 0 ≤ s)
    (hs : s ≤ Y + 1 + 1 / l) (hc : 1 / (2 * l) ≤ c) (hKc : K * c ≤ Y + 2) :
    325 * l ^ 2 * Real.exp (2 * π * (2 * K + 1) * (s + K * c)) ≤ Real.exp (150 * l * Y ^ 2) := by
  have h_ne_zero_hyp_608 : 0 < l := by linarith
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hK : (K : ℝ) ≤ 2 * l * (Y + 2) := by
    have h2 : (K : ℝ) * (1 / (2 * l)) ≤ Y + 2 :=
      (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg K)).trans hKc
    rw [mul_one_div, div_le_iff₀ (by positivity)] at h2
    linarith
  have hpos : 0 < 325 * l ^ 2 := by positivity
  rw [← Real.exp_log hpos, ← Real.exp_add, Real.exp_le_exp]
  have diff_on_diff_exists_lem_8 : Real.log (325 * l ^ 2) ≤ 325 * l ^ 2 := by
    have := Real.log_le_sub_one_of_pos hpos; linarith
  have artin_galois_eq_lem_4524 : 1 / l ≤ 1 / 10 := by
    rw [div_le_div_iff₀ h_ne_zero_hyp_608 (by norm_num)]; linarith
  have h1 : 2 * (K : ℝ) + 1 ≤ 4 * l * (Y + 2) + 1 := by linarith
  have h2 : s + K * c ≤ 2 * Y + 31 / 10 := by linarith
  have h3 : (2 * (K : ℝ) + 1) * (s + K * c) ≤ (4 * l * (Y + 2) + 1) * (2 * Y + 31 / 10) :=
    mul_le_mul h1 h2 (by positivity) (by nlinarith)
  have h4 : 2 * π ≤ 63 / 10 := by linarith [Real.pi_lt_d2]
  have h5 : 2 * π * (2 * K + 1) * (s + K * c) ≤ 63 / 10 * ((4 * l * (Y + 2) + 1) * (2 * Y + 31 / 10)) := by
    rw [mul_assoc]
    exact mul_le_mul h4 h3 (by positivity) (by norm_num)
  have hY : 10 ≤ Y := by linarith
  have e1 : l ^ 2 ≤ l * Y := by nlinarith
  have e2 : 10 * (l * Y) ≤ l * Y ^ 2 := by nlinarith [mul_nonneg h_ne_zero_hyp_608.le (by linarith : (0 : ℝ) ≤ Y - 10)]
  have matrix_linear_eq_lem_9940 : 10 * l ≤ l * Y := by nlinarith
  have matrix_linear_eq_lem_662 : 10 * Y ≤ l * Y := by nlinarith
  have matrix_linear_eq_lem_8308 : 100 ≤ l * Y := by nlinarith
  nlinarith

theorem abelian_heights_le_lem_426 (l Y : ℝ) (K : ℕ) (hl : 10 ≤ l) (h_eq_hyp_1020 : l ≤ Y) (hK : (K : ℝ) ≤ 2 * l * (Y + 2)) :
    (8 * l) ^ (-(12 * l * Y)) ≤ (1 / (8 * l)) ^ (2 * (2 * K + 1)) := by
  have h_ne_zero_hyp_608 : 0 < l := by linarith
  rw [show (1 / (8 * l)) ^ (2 * (2 * K + 1)) = (8 * l) ^ (-((2 * (2 * K + 1) : ℕ) : ℝ)) by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, one_div, inv_pow]]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  push_cast
  nlinarith

end Corollaries.CoreArithmeticNs3564.AbelianHeightsNs336

namespace Corollaries.CoreArithmeticNs3564

open Real Filter Topology AbelianHeightsNs336 Corollaries.CoreArithmeticNs3564.AbelianHeightsNs374

theorem abelian_heights_exists_lem_78 : AbelianHeightsNs336 := by
  intro h_finrank_le_hyp_28 p Λ l Y ω hp h_step_hyp_26672 hl h_eq_hyp_1020 hτ hω
  obtain ⟨σ, h_step_hyp_43084⟩ : ∃ σ : ℂ, ω = Λ.ω₁ ∧ σ = Λ.ω₂ / Λ.ω₁ ∨ ω = Λ.ω₂ ∧ σ = Λ.ω₁ / Λ.ω₂ := by
    rcases hω with h | h
    · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨h, rfl⟩⟩
  have val_fld_1682 : 1 ≤ l := by linarith
  have h_ne_zero_hyp_608 : 0 < l := by linarith
  have hσ : 1 / (2 * l) ≤ |σ.im| := by
    rcases h_step_hyp_43084 with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact (abs_le_of_norm_lem_16 Λ l h_step_hyp_26672 val_fld_1682 hτ).1
    · exact (abs_le_of_norm_lem_16 Λ l h_step_hyp_26672 val_fld_1682 hτ).2
  have h_le_hyp_11494 : 0 < |σ.im| := lt_of_lt_of_le (by positivity) hσ
  set K := ⌊(Y + 2) / |σ.im|⌋₊ with hK
  have h_abs_le_hyp_44 : (K : ℝ) * |σ.im| ≤ Y + 2 := by
    have := Nat.floor_le (div_nonneg (by linarith) h_le_hyp_11494.le : 0 ≤ (Y + 2) / |σ.im|)
    rwa [le_div_iff₀ h_le_hyp_11494] at this
  have hK2 : (K : ℝ) ≤ 2 * l * (Y + 2) := by
    have h2 : (K : ℝ) * (1 / (2 * l)) ≤ Y + 2 :=
      (mul_le_mul_of_nonneg_left hσ (Nat.cast_nonneg K)).trans h_abs_le_hyp_44
    rw [mul_one_div, div_le_iff₀ (by positivity)] at h2
    linarith
  have h_step_hyp_2520 : ω ≠ 0 := by
    rcases h_step_hyp_43084 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · simpa using Λ.indep.ne_zero 0
    · simpa using Λ.indep.ne_zero 1
  have hp0 : (p : ℂ) ≠ 0 := by
    obtain ⟨r, rfl⟩ := hp; norm_cast
  have hc : ω / p ≠ 0 := div_ne_zero h_step_hyp_2520 hp0
  have hzeq : ∀ (a : Fin 2 → ZMod p) (t : ℂ),
      ω / 2 + t * ω / p + polynomialRingsDef_88 Λ a = ω / p * t + (ω / 2 + polynomialRingsDef_88 Λ a) :=
    fun a t => by ring
  have h_norm_lt_hyp_26 : ∀ (a : Fin 2 → ZMod p) (u : ℂ), |u.im| < Y + 1 + 1 / l →
      ω / p * u + (ω / 2 + polynomialRingsDef_88 Λ a) ∉ Λ.lattice →
      ‖prodDef_160 σ K u ^ 2 * Λ.weierstrassP (ω / p * u + (ω / 2 + polynomialRingsDef_88 Λ a))‖ ≤
        (p / ‖Λ.ω₁‖) ^ 2 * Real.exp (150 * l * Y ^ 2) := by
    intro a u hu hnot
    rw [← hzeq] at hnot ⊢
    refine (norm_abs_le_lem_116 h_finrank_le_hyp_28 p hp Λ h_step_hyp_26672 l Y hl hτ ω σ h_step_hyp_43084 hσ a u hu hnot).trans ?_
    gcongr
    exact exp_le_lem_460 l Y |u.im| |σ.im| K hl h_eq_hyp_1020 (abs_nonneg _) hu.le hσ h_abs_le_hyp_44
  refine ⟨fun t => prodDef_160 σ K t ^ 2,
    fun a => IsAbelianHeightsEventuallyPred2 Λ (ω / p) (ω / 2 + polynomialRingsDef_88 Λ a) fun t => prodDef_160 σ K t ^ 2,
    fun t => abelian_heights_eq_lem_2440 σ K t, fun t ht => ?_, fun a => ?_⟩
  · exact (abelian_heights_le_lem_426 l Y K hl h_eq_hyp_1020 hK2).trans (norm_le_of_abs_lem_8 σ t K l val_fld_1682 hσ ht)
  have hA : AnalyticOnNhd ℂ (IsAbelianHeightsEventuallyPred2 Λ (ω / p) (ω / 2 + polynomialRingsDef_88 Λ a)
      fun t => prodDef_160 σ K t ^ 2) {t | |t.im| ≤ Y + 1} := by
    intro t ht
    replace ht : |t.im| ≤ Y + 1 := ht
    by_cases hz : ω / p * t + (ω / 2 + polynomialRingsDef_88 Λ a) ∈ Λ.lattice
    · obtain ⟨j, k, hjk⟩ := abelian_heights_eq_of_zmod_lem_24 p Λ ω σ a hp h_step_hyp_43084 _ hz
      have h0 := hjk t
      rw [hzeq, sub_self, eq_comm, mul_eq_zero] at h0
      have primeSpectrumIdealPrimeDef : t = j - 1 / 2 + k * σ := sub_eq_zero.mp (h0.resolve_left hc)
      have hk : |k| ≤ (K : ℤ) := by
        apply abs_le_lem_1582 σ Y k h_le_hyp_11494
        rw [← abs_mul, ← norm_abs_le_lem_92 σ j k, ← primeSpectrumIdealPrimeDef]
        linarith
      exact abelian_heights_eq_of_diff_lem_2 Λ _ _ hc (prodDef_160 σ K) (diff_eq_lem_100 σ K) t
        (by rw [primeSpectrumIdealPrimeDef]; exact abelian_heights_eq_zero_of_abs_lem σ K j k hk) hz
    · exact abelian_heights_prop_of_diff_lem Λ _ _ _ ((diff_eq_lem_100 σ K).pow 2) t hz
  refine ⟨fun t ht => hA t (by simpa using ht), fun t ht => ⟨?_, fun hnot => ?_⟩⟩
  · apply norm_le_lem_320 Λ _ _ hc _ t (hA t (by simpa using ht))
    have artin_galois_eq_lem_4524 : 0 < 1 / l := by positivity
    have hopen : ∀ᶠ u in 𝓝 t, |u.im| < Y + 1 + 1 / l :=
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds
        (by show |t.im| < Y + 1 + 1 / l; linarith)
    filter_upwards [nhdsWithin_le_nhds hopen] with u hu hnot using h_norm_lt_hyp_26 a u hu hnot
  · rw [hzeq] at hnot ⊢
    simp only [IsAbelianHeightsEventuallyPred2, ite_eq_right hnot]

end Corollaries.CoreArithmeticNs3564
