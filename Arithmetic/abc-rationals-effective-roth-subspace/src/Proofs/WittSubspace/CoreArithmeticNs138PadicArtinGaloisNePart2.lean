import Proofs.WittSubspace.CoreArithmeticNs138Matrix532Part2

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs138
open Polynomial NumberField IsDedekindDomain PolynomialRingsNs1930.AbelianHeightsNs338

namespace WittSubspacePadicNs

section WittSubspaceNs1140
variable {L : Type} [Field L] [NumberField L]

theorem artin_galois_ne_zero_lem_4 (w : HeightOneSpectrum (𝓞 L)) {y z : L} (hy : y ≠ 0) (hz : z ≠ 0) :
    WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (y * z) = WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w y + WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w z := by
  unfold WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hz)]
  ring

theorem witt_subspace_ne_zero_lem_256 {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hq : WittSubspaceNs940.LiesOver2 w q) :
    0 < WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (q : L) := by
  have hlt : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L) q, HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hq.2
  have coeff_ne_zero_of_val_lem : w.valuation L (q : L) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hq.1.ne_zero)
  have h := (WithZero.log_lt_log coeff_ne_zero_of_val_lem one_ne_zero).2 hlt
  rw [WithZero.log_one] at h
  unfold WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6
  omega

theorem witt_subspace_eq_of_prime_spectrum_lem {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hq : WittSubspaceNs940.LiesOver2 w q) {y : L}
    (hy : y ≠ 0) :
    WittSubspaceNs940.wittSubspaceDef_478 w q ((q : L) * y) = 1 + WittSubspaceNs940.wittSubspaceDef_478 w q y := by
  have polynomial_rings_eq_lem_1442 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.1.ne_zero
  have h : (0 : ℝ) < WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (q : L) := by exact_mod_cast witt_subspace_ne_zero_lem_256 hq
  unfold WittSubspaceNs940.wittSubspaceDef_478
  rw [artin_galois_ne_zero_lem_4 w polynomial_rings_eq_lem_1442 hy]
  push_cast
  field_simp

theorem prime_spectrum_val_eq_zero_lem_2 {w : HeightOneSpectrum (𝓞 L)} (q : ℕ) {y : L} (h : w.valuation L y = 1) :
    WittSubspaceNs940.wittSubspaceDef_478 w q y = 0 := by
  simp [WittSubspaceNs940.wittSubspaceDef_478, WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6, h]

theorem witt_subspace_eq_zero_of_prime_spectrum_val_lem {w : HeightOneSpectrum (𝓞 L)} (q : ℕ) {y : L} (h₀ : w.valuation L y = 1)
    (h₁ : w.valuation L (1 - y) = 1) : WittSubspaceNs940.linearRecurrenceDef_36 (WittSubspaceNs940.wittSubspaceDef_478 w q) y = 0 :=
        by
  simp [WittSubspaceNs940.linearRecurrenceDef_36, prime_spectrum_val_eq_zero_lem_2 q h₀, prime_spectrum_val_eq_zero_lem_2 q h₁]

theorem val_eq_of_prime_spectrum_lem_22 {F : Type} [Field F] [NumberField F] (ψ : F →ₐ[ℚ] L)
    (P : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 L)) (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) {y : F}
    (hy : P.valuation F y = 1) : w.valuation L (ψ y) = 1 := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  have h₁ : 1 ≤ w.valuation L (ψ y) := not_lt.1 fun h => (hP y).2 h |>.ne hy
  have h₂ : 1 ≤ w.valuation L (ψ y⁻¹) :=
      not_lt.1 fun h => (hP y⁻¹).2 h |>.ne (by rw [map_inv₀, hy, inv_one])
  have h₃ : w.valuation L (ψ y) * w.valuation L (ψ y⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hy0, map_one, map_one]
  exact le_antisymm (h₃ ▸ le_mul_of_one_le_right' h₂) h₁

end WittSubspaceNs1140

theorem witt_subspace_le_of_prime_spectrum_lem_16 {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F)) (q : ℕ)
    (x₀ : F) :
    0 ≤ valPrimeSpectrumDef_2 P q x₀ := by
  unfold valPrimeSpectrumDef_2
  split_ifs
  · have h : (1 : ℝ) / (WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 P (q : F) : ℝ) ≤ 1 := by
      rcases le_or_gt (WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 P (q : F)) 0 with h | h
      · exact (div_nonpos_of_nonneg_of_nonpos zero_le_one (by exact_mod_cast h)).trans zero_le_one
      · rw [div_le_one (by exact_mod_cast h)]
        exact_mod_cast h
    linarith
  · exact zero_le_one

section Padic
variable {q : ℕ} [Fact q.Prime]

theorem padic_norm_le_of_padic_val_prime_lem {t : ℚ} (ht : 0 ≤ padicValRat q t) : padicNorm q t ≤ 1 := by
  rcases eq_or_ne t 0 with rfl | h
  · simp
  · rw [padicNorm.eq_zpow_of_nonzero h]
    exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt.le)
        (neg_nonpos.2 ht)

theorem padic_norm_lt_of_padic_val_lem {t : ℚ} (ht : 0 ≤ padicValRat q t) :
    padicNorm q (q * t) < 1 := by
  rw [padicNorm.mul, padicNorm.padicNorm_p_of_prime]
  have h₁ := padic_norm_le_of_padic_val_prime_lem (q := q) ht
  have h₂ : (q : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt)
  exact (mul_le_of_le_one_right (inv_nonneg.2 (Nat.cast_nonneg q)) h₁).trans_lt h₂

end Padic

theorem sum_eq_lem_660 {d s : ℕ} (t : Fin d → ℚ) (c : Fin s → ℚ) (v : Matrix (Fin s) (Fin d) ℚ)
    (f : MvPolynomial (Fin d) ℚ) : polynomialRingsDef_630 t (fun l => ∑ b, c b * v b l) f = ∑ b,
        c b * polynomialRingsDef_630 t (v b) f := by
  unfold polynomialRingsDef_630
  simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem polynomial_rings_eq_lem_3566 {d : ℕ} (t u : Fin d → ℚ) (r : ℚ) (f : MvPolynomial (Fin d) ℚ) :
    polynomialRingsDef_630 t (r • u) f = r * polynomialRingsDef_630 t u f := by
  unfold polynomialRingsDef_630
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem witt_subspace_eq_of_mvpoly_poly_lem_194 {d s : ℕ} {ι : Type} (t : Fin d → ℚ) (C' : Matrix (Fin s) (Fin s) ℚ)
    (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ)
    (f : MvPolynomial (Fin d) ℚ) (l : ι)
    (hl : ∀ b, V b l / x l = polynomialRingsDef_630 t (v b) f) (a : Fin s) :
    polynomialRingsDef_630 t ((C' * v) a) f = (C' * V) a l / x l := by
  have h : (C' * v) a = fun j => ∑ b, C' a b * v b j := funext fun j => Matrix.mul_apply
  rw [h, sum_eq_lem_660]
  simp only [Matrix.mul_apply, Finset.sum_div, mul_div_assoc, hl]

end WittSubspacePadicNs

open WittSubspacePadicNs in
theorem witt_subspace_eq_lem_2608 : WittSubspacePadicNs := by
  intro h_le_hyp_10214 val_fld_5846 h_le_hyp_6800 h_step_hyp_36616 prop_fld_2140 F L ι _ _ _ _ d s e x₀ v x V ψ P w q C hG hw h_diff_hyp_96 hP diff_det_eq_of_matrix_lem_6 hC hrows
  obtain ⟨hd, hx0, hx1, -, h_step_hyp_44144, hsym⟩ := hG
  rcases s with _ | n
  · simp [WittSubspaceNs940.wittSubspaceDef_478, WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6]
  have : Fact q.Prime := ⟨hw.1⟩
  obtain ⟨C', a₀, h_step_hyp_606, ⟨c, hc, polynomial_rings_eq_lem_148⟩, hint⟩ := h_le_hyp_10214 ι n q x V C hw.1 hrows
  have h_det_hyp_40 : (matrixDef_532 x₀ ψ (C * v)).det = (matrixDef_532 x₀ ψ (C' * v)).det := by
    rw [h_le_hyp_6800, h_le_hyp_6800, h_step_hyp_606]
  have val_fld_4070 : (matrixDef_532 x₀ ψ (C' * v)).det ≠ 0 := by
    rw [h_le_hyp_6800, h_step_hyp_606]
    exact mul_ne_zero (Rat.cast_ne_zero.2 hC) diff_det_eq_of_matrix_lem_6
  have hsum : ∑ a, ∑ a', (if a = a₀ then valPrimeSpectrumDef_2 (P a') q x₀ else 0) = ∑ a',
      valPrimeSpectrumDef_2 (P a') q x₀ := by
    rw [Finset.sum_comm]
    simp
  rw [h_det_hyp_40, Finset.sum_sub_distrib, ← hsum]
  refine prop_fld_2140 L w q (n + 1) _
      (fun a' => WittSubspaceNs940.linearRecurrenceDef_36 (WittSubspaceNs940.wittSubspaceDef_478 w q) (ψ a' x₀))
    (fun a a' => if a = a₀ then valPrimeSpectrumDef_2 (P a') q x₀ else 0) hw
    (fun a a' => by split_ifs; exacts [witt_subspace_le_of_prime_spectrum_lem_16 _ _ _, le_rfl]) ?_ val_fld_4070
  intro a a' coeff_ne_zero_of_val_lem
  simp only [matrixDef_532, Matrix.of_apply] at coeff_ne_zero_of_val_lem ⊢
  have h_step_hyp_49996 : AbelianHeightsNs338.MatrixLinearNs108 x₀ ((C' * v) a) ≠ 0 := fun h => coeff_ne_zero_of_val_lem (by rw [h, map_zero])
  have artin_galois_le_lem_3434 : (C' * v) a = fun j => ∑ b, C' a b * v b j := funext fun j => Matrix.mul_apply
  split_ifs with ha
  ·
    rw [← ha] at polynomial_rings_eq_lem_148
    have h_step_hyp_25142 : AbelianHeightsNs338.MatrixLinearNs108 x₀ (0 : Fin d → ℚ) = 0 := by simpa using val_fld_5846 F d x₀ 1 0 0
    have polynomial_rings_eq_lem_5442 : AbelianHeightsNs338.MatrixLinearNs108 x₀ ((q : ℚ) • (C' * v) a) = (q : F) * AbelianHeightsNs338.MatrixLinearNs108 x₀ ((C' * v) a) := by
      simpa [h_step_hyp_25142] using val_fld_5846 F d x₀ q ((C' * v) a) 0
    have hψ : ψ a' (AbelianHeightsNs338.MatrixLinearNs108 x₀ ((q : ℚ) • (C' * v) a)) = (q : L) * ψ a' (AbelianHeightsNs338.MatrixLinearNs108 x₀ ((C' *
        v) a)) := by
      rw [polynomial_rings_eq_lem_5442, map_mul, map_natCast]
    have h_step_hyp_45364 : AbelianHeightsNs338.MatrixLinearNs108 x₀ ((q : ℚ) • (C' * v) a) ≠ 0 := by
      rw [polynomial_rings_eq_lem_5442]
      exact mul_ne_zero (Nat.cast_ne_zero.2 hw.1.ne_zero) h_step_hyp_49996
    have h_mem_hyp_1504 : WittSubspaceNs940.wittSubspaceDef_478 w q (ψ a' (AbelianHeightsNs338.MatrixLinearNs108 x₀ ((q : ℚ) • (C' * v) a))) =
        1 + WittSubspaceNs940.wittSubspaceDef_478 w q (ψ a' (AbelianHeightsNs338.MatrixLinearNs108 x₀ ((C' * v) a))) := by
      rw [hψ, witt_subspace_eq_of_prime_spectrum_lem hw coeff_ne_zero_of_val_lem]
    obtain ⟨γ, hγ⟩ := h_step_hyp_44144 ((q : ℚ) • C' a)
    have hu : (fun l => ∑ b, ((q : ℚ) • C' a) b * v b l) = (q : ℚ) • (C' * v) a := by
      funext l
      simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    rw [hu] at hγ
    have hcong : ∀ f ∈ linearRecurrenceDef_122 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
        MvPolynomial.eval (WittSubspaceNs940.coeffDef_90 d x₀) f ≠ 0 →
        padicNorm q (polynomialRingsDef_630 (WittSubspaceNs940.coeffDef_90 d x₀) ((q : ℚ) • (C' * v) a) f -
          (q * c) * padicValRat q (MvPolynomial.eval (WittSubspaceNs940.coeffDef_90 d x₀) f)) < 1 := by
      intro f hf h0
      obtain ⟨l, hxl, hl⟩ := hsym f hf h0
      have hfac : ((d.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
      have core_arithmetic_eq_lem_15176 : padicValRat q (x l) = padicValRat q (MvPolynomial.eval (WittSubspaceNs940.coeffDef_90 d x₀)
          f) := by
        rw [hxl, padicValRat.mul (pow_ne_zero _ hfac) h0, padicValRat.pow, padicValRat.of_nat,
          padicValNat.eq_zero_of_not_dvd ((Nat.Prime.dvd_factorial hw.1).not.2 (by omega))]
        simp
      rw [polynomial_rings_eq_lem_3566, witt_subspace_eq_of_mvpoly_poly_lem_194 _ C' v x V f l hl, ← core_arithmetic_eq_lem_15176]
      have h : (q : ℚ) * ((C' * V) a l / x l) - q * c * padicValRat q (x l) =
          q * ((C' * V) a l / x l - c * padicValRat q (x l)) := by ring
      rw [h]
      exact padic_norm_lt_of_padic_val_lem (polynomial_rings_eq_lem_148 l)
    have hint' : ∀ f ∈ linearRecurrenceDef_122 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
        padicNorm q (polynomialRingsDef_630 (WittSubspaceNs940.coeffDef_90 d x₀) ((q : ℚ) • (C' * v) a) f) ≤ 1 := by
      intro f hf
      by_cases h0 : MvPolynomial.eval (WittSubspaceNs940.coeffDef_90 d x₀) f = 0
      · simp [polynomialRingsDef_630, h0]
      have hρ : padicNorm q ((q : ℚ) * c * padicValRat q
          (MvPolynomial.eval (WittSubspaceNs940.coeffDef_90 d x₀) f)) ≤ 1 := by
        rw [padicNorm.mul]
        exact (mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int _)).trans
            (padic_norm_le_of_padic_val_prime_lem hc)
      calc padicNorm q (polynomialRingsDef_630 (WittSubspaceNs940.coeffDef_90 d x₀) ((q : ℚ) • (C' * v) a) f)
          = padicNorm q ((polynomialRingsDef_630 (WittSubspaceNs940.coeffDef_90 d x₀) ((q : ℚ) • (C' * v) a) f -
              (q * c) * padicValRat q (MvPolynomial.eval (WittSubspaceNs940.coeffDef_90 d x₀) f)) +
              (q * c) * padicValRat q (MvPolynomial.eval (WittSubspaceNs940.coeffDef_90 d x₀) f)) := by
                rw [sub_add_cancel]
        _ ≤ _ := padicNorm.nonarchimedean
        _ ≤ 1 := max_le (hcong f hf h0).le hρ
    have h_eq_hyp_1160 := h_step_hyp_36616 F L (ψ a') w q d x₀ ((q : ℚ) • (C' * v) a) γ hd hw hx0 hx1 hγ h_step_hyp_45364 hint'
    unfold valPrimeSpectrumDef_2
    split_ifs with hunit
    · have hw0 := val_eq_of_prime_spectrum_lem_22 (ψ a') (P a') w (hP a') hunit.1
      have hw1 : w.valuation L (1 - ψ a' x₀) = 1 := by
        rw [Valuation.map_sub_swap, ← map_one (ψ a'), ← map_sub]
        exact val_eq_of_prime_spectrum_lem_22 (ψ a') (P a') w (hP a') hunit.2
      rw [witt_subspace_eq_zero_of_prime_spectrum_val_lem q hw0 hw1]
      have h := h_eq_hyp_1160.2.2 h_diff_hyp_96 ((q : ℚ) * c) (padic_norm_le_of_padic_val_prime_lem hc) hcong hw0 (P a') (hP a')
      rw [h_mem_hyp_1504] at h
      linarith
    · have h := h_eq_hyp_1160.2.1 h_diff_hyp_96
      rw [h_mem_hyp_1504] at h
      linarith
  ·
    obtain ⟨γ, hγ⟩ := h_step_hyp_44144 (C' a)
    rw [← artin_galois_le_lem_3434] at hγ
    rw [sub_zero]
    refine (h_step_hyp_36616 F L (ψ a') w q d x₀ ((C' * v) a) γ hd hw hx0 hx1 hγ h_step_hyp_49996 ?_).2.1 h_diff_hyp_96
    intro f hf
    by_cases h0 : MvPolynomial.eval (WittSubspaceNs940.coeffDef_90 d x₀) f = 0
    · simp [polynomialRingsDef_630, h0]
    obtain ⟨l, -, hl⟩ := hsym f hf h0
    rw [witt_subspace_eq_of_mvpoly_poly_lem_194 _ C' v x V f l hl]
    exact padic_norm_le_of_padic_val_prime_lem (hint a ha l)

end ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs138
