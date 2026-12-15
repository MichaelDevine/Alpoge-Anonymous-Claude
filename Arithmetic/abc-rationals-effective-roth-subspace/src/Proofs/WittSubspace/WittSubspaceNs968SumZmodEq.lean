import Proofs.PolynomialRings.TowerConstantsMvpolyPolyAbs
import Proofs.WittSubspace.WittSubspaceNs52MatrixLinearLe
import Proofs.WittSubspace.CountingFieldsBoundsAlgebraWittSubspaceEq

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds.TowerConstants.WittSubspaceNs968
open Arithmetic2 Arithmetic2.V Arithmetic2.V.WittSubspaceNs878 MvPolynomial Arithmetic2.V.WittSubspaceNs878.MatrixLinearNs188

theorem sum_zmod_eq_lem {d : ℕ} (a : Fin d) :
    (∑ b, C ((Pi.single a (1 : ℤ) : Fin d → ℤ) b) * X b : MvPolynomial (Fin d) ℤ) = X a := by
  rw [Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, map_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ a) h), Pi.single_eq_same, map_one, one_mul]

theorem witt_subspace_prop_of_mvpoly_poly_lem_194 {B d : ℕ} {Φ : Type} {ξ : Φ → MvPolynomial (Fin d) ℤ} (h : IsSumMvpolyPolyExistsPred B 1 ξ)
    (a : Fin d) :
    IsCoreArithmeticIffPred86 B ξ (X a) := by
  have hd := h.2 (Pi.single a 1) fun b => by
    rcases eq_or_ne b a with rfl | hb
    · simp
    · simp [Pi.single_eq_of_ne hb]
  rwa [sum_zmod_eq_lem] at hd

theorem witt_subspace_prop_of_mvpoly_poly_lem_242 {B d : ℕ} {Φ : Type} {ξ : Φ → MvPolynomial (Fin d) ℤ}
    (h : IsSumMvpolyPolyExistsPred B 1 ξ)
    {a b : Fin d} (hab : a ≠ b) : IsCoreArithmeticIffPred86 B ξ (X a - X b) := by
  have hd := h.2 (Pi.single a 1 - Pi.single b 1) fun c => by
    simp only [Pi.sub_apply, Pi.single_apply]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hab
    · norm_num
    · norm_num
    · norm_num
  simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, sum_zmod_eq_lem] at hd
  exact hd

theorem padic_norm_le_of_prime_lem_10 {p : ℕ} [hp : Fact p.Prime] {x : ℚ} (h : padicNorm p x < 1) :
    padicNorm p x * p ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
  rw [padicNorm.eq_zpow_of_nonzero hx] at h ⊢
  have core_arithmetic_eq_lem_15176 : -padicValRat p x < 0 := (zpow_lt_one_iff_right₀ hp1).1 h
  calc (p : ℚ) ^ (-padicValRat p x) * p = (p : ℚ) ^ (-padicValRat p x + 1) :=
        (zpow_add_one₀ (by positivity) _).symm
    _ ≤ 1 := zpow_le_one_of_nonpos₀ hp1.le (by omega)

end ExplicitBounds.CountingFieldsBounds.TowerConstants.WittSubspaceNs968

namespace ExplicitBounds.CountingFieldsBounds.TowerConstants
open Arithmetic2 Arithmetic2.V Arithmetic2.V.WittSubspaceNs878 _root_.NumberField MvPolynomial Arithmetic2.V.WittSubspaceNs878.MatrixLinearNs188
  CountingFieldsBounds.TowerConstants.WittSubspaceNs968

theorem poly_eq_lem_258 : WittSubspaceNs968 := by
  intro card_le_lem_860 radical core_arithmetic_prop_of_prime_lem_8 strict B d m F Φ _ _ τ z R e v a ξ h_step_hyp_38314 hDL hinj hint h_integral_hyp_2 he core_arithmetic_eq_lem_15176 h_step_hyp_10612
  generalize hβ : (fun b => Polynomial.aeval (z b) R) = β at core_arithmetic_eq_lem_15176
  have h_mem_hyp_2266 : β a = Polynomial.aeval (z a) R := by rw [← hβ]
  rw [← h_mem_hyp_2266]
  have hB0 : 0 < B := lt_of_lt_of_le a.pos h_step_hyp_38314
  have h_nat_deg_eq_hyp_30 : B ≤ B * B := Nat.le_mul_self B
  obtain ⟨h_step_hyp_35734, normSumDef_16, hw, -⟩ := card_le_lem_860 F
  apply ArtinGaloisNs1054.WittSubspaceNs52.witt_subspace_eq_of_fin_place_lem_34
  intro w
  obtain ⟨hn, zmodDef_48, -, -⟩ := hw w
  obtain ⟨p, h_eq_hyp_6708⟩ : ∃ p, h_step_hyp_35734 w = p := ⟨_, rfl⟩
  rw [h_eq_hyp_6708] at zmodDef_48
  have := Fact.mk p.2
  have h_abs_le_hyp_192 : ∀ k : ℕ, w (k : F) ≤ 1 := fun k =>
    by simpa using ArtinGaloisNs1054.WittSubspaceNs52.core_arithmetic_le_of_prime_lem_36 (F := F) zmodDef_48
         (padicNorm.of_nat (p := (p : ℕ)) k)
  by_cases hA : (p : ℕ) ∣ m * (B * B).factorial
  ·
    have hw1 : IsNonarchimedean w.1 := fun x y => FinitePlace.add_le w x y
    have hT := (core_arithmetic_prop_of_prime_lem_8 B hB0).2 F w.1 hw1
    have h_eq_hyp_5626 : ∀ t : ℚ, w.1 (t : F) = ((padicNorm (p : ℕ) t : ℚ) : ℝ) ^ normSumDef_16 w := zmodDef_48
    have hΛ : ∀ i, w.1 (mvpolyPolyDerivDef_50 (coeffDef_2 z) (polyCoeffSumDef z β) (ξ i)) ≤
        ((1 : ℚ) : ℝ) ^ normSumDef_16 w * w.1 (aeval (coeffDef_2 z) (ξ i)) := by
      intro i
      rw [he, core_arithmetic_eq_lem_15176]
      have h := h_step_hyp_10612 i p p.2
      rw [if_pos (Or.inl hA)] at h
      exact CountingFieldsBounds.MatrixLinearNs188.WittSubspaceAlgebraNs.witt_subspace_le_of_mvpoly_poly_lem_64 w.1 h_eq_hyp_5626 e v (ξ i) zero_le_one h
    have hs := WittSubspaceNs968.witt_subspace_prop_of_mvpoly_poly_lem_194 hDL a F w.1 _ _ z β 1 hT hinj (by positivity) hΛ
      (by rw [one_mul, aeval_X]; exact ArtinGaloisNs1054.WittSubspaceNs52.matrix_linear_le_of_fin_place_lem_2 (hint a) w)
    rw [one_mul, CountingFieldsBounds.MatrixLinearNs188.WittSubspaceAlgebraNs.deriv_eq_lem_134, Rat.cast_one, one_pow] at hs
    obtain ⟨c, hc⟩ := CountingFieldsBounds.MatrixLinearNs188.WittSubspaceAlgebraNs.polynomial_rings_dvd_of_abs_lem B B
    have heq : ((B * B).factorial : F) * β a = (c : F) * ((B.factorial : F) ^ B * β a) := by
      rw [hc]
      push_cast
      ring
    rw [heq, map_mul]
    refine mul_le_one₀ (h_abs_le_hyp_192 c) (apply_nonneg w _) ?_
    rw [map_mul, map_pow]
    exact hs
  have matrix_linear_eq_lem_7668 : ¬ (p : ℕ) ∣ m := fun h => hA (h.mul_right _)
  have h_dvd_hyp_62 : ¬ (p : ℕ) ∣ (B * B).factorial := fun h => hA (h.mul_left m)
  have hwp : w ((p : ℕ) : F) < 1 := by
    have hp1 : (1 : ℚ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
    simpa using ArtinGaloisNs1054.WittSubspaceNs52.witt_subspace_lt_of_padic_norm_lem (F := F) zmodDef_48 hn.ne' (t := ((p : ℕ) : ℚ))
      (by rw [padicNorm.padicNorm_p_of_prime]; exact inv_lt_one_of_one_lt₀ hp1)
  have core_arithmetic_eq_lem_7230 : ∀ w' : FinitePlace F, w' ((p : ℕ) : F) < 1 →
      w' ((p : ℕ) * Polynomial.aeval (z a) R) < 1 := by
    intro w' hw'
    rw [← h_mem_hyp_2266]
    obtain ⟨hn', h_mvpoly_poly_hyp_94, -, -⟩ := hw w'
    have hq' : h_step_hyp_35734 w' = p := by
      by_contra coeff_ne_zero_of_val_lem
      have := Fact.mk (h_step_hyp_35734 w').2
      have h1 := h_mvpoly_poly_hyp_94 ((p : ℕ) : ℚ)
      rw [padicNorm.padicNorm_of_prime_of_ne (fun h => coeff_ne_zero_of_val_lem (Subtype.ext h))] at h1
      simp only [Rat.cast_natCast, Rat.cast_one, one_pow] at h1
      rw [h1] at hw'
      exact lt_irrefl _ hw'
    rw [hq'] at h_mvpoly_poly_hyp_94
    have core_arithmetic_le_lem_1142 : normSumDef_16 w' ≠ 0 := hn'.ne'
    have hv' : ∀ t : ℚ, w'.1 (t : F) = ((padicNorm (p : ℕ) t : ℚ) : ℝ) ^ normSumDef_16 w' := h_mvpoly_poly_hyp_94
    have hw1 : IsNonarchimedean w'.1 := fun x y => FinitePlace.add_le w' x y
    have h_eq_hyp_4464 : ∀ k : ℕ, k ∣ (B * B).factorial → w'.1 (k : F) = 1 := by
      intro k hk
      have h := hv' (k : ℚ)
      rw [(padicNorm.nat_eq_one_iff k).2 (fun h => h_dvd_hyp_62 (h.trans hk))] at h
      simpa using h
    have hunit : ∀ k : ℕ, 0 < k → k ≤ B * B → w'.1 (k : F) = 1 := fun k hk h_le_hyp_13218 =>
      h_eq_hyp_4464 k (Nat.dvd_factorial hk h_le_hyp_13218)
    have val_fld_5822 : ArtinGaloisNs2378 w'.1 B 1 := by
      have hT := (core_arithmetic_prop_of_prime_lem_8 B hB0).2 F w'.1 hw1
      rwa [h_eq_hyp_4464 _ (Nat.factorial_dvd_factorial h_nat_deg_eq_hyp_30)] at hT
    set Λ : ℝ := (((p : ℕ) : ℚ) : ℝ) ^ normSumDef_16 w' with h_step_hyp_40176
    have h_le_hyp_6862 : 0 < Λ := pow_pos (by exact_mod_cast p.2.pos) _
    have hΛ : ∀ i, w'.1 (mvpolyPolyDerivDef_50 (coeffDef_2 z) (polyCoeffSumDef z β) (ξ i)) ≤
        Λ * w'.1 (aeval (coeffDef_2 z) (ξ i)) := by
      intro i
      rw [he, core_arithmetic_eq_lem_15176]
      have h := h_step_hyp_10612 i p p.2
      refine CountingFieldsBounds.MatrixLinearNs188.WittSubspaceAlgebraNs.witt_subspace_le_of_mvpoly_poly_lem_64 w'.1 hv' e v (ξ i)
          (by positivity) (h.trans ?_)
      refine mul_le_mul_of_nonneg_left ?_ (padicNorm.nonneg _)
      split_ifs
      · exact_mod_cast p.2.one_lt.le
      · exact le_rfl
    have hdiff : ∀ a₁ b₁, w'.1 (β a₁ - β b₁) ≤ Λ * w'.1 (z a₁ - z b₁) := by
      intro a₁ b₁
      by_cases hab : a₁ = b₁
      · subst hab
        simp
      have hz : z a₁ - z b₁ ≠ 0 := sub_ne_zero.2 (hinj.ne hab)
      have hs := WittSubspaceNs968.witt_subspace_prop_of_mvpoly_poly_lem_242 hDL hab F w'.1 1 Λ z β (z a₁ - z b₁)⁻¹ val_fld_5822 hinj
          h_le_hyp_6862.le hΛ
        (by rw [map_sub, aeval_X, aeval_X, inv_mul_cancel₀ hz, map_one])
      rw [one_pow, one_mul, CountingFieldsBounds.MatrixLinearNs188.WittSubspaceAlgebraNs.witt_subspace_eq_lem_1510, map_mul, map_inv₀] at hs
      calc w'.1 (β a₁ - β b₁) ≤ w'.1 (z a₁ - z b₁) * Λ := (inv_mul_le_iff₀ (w'.1.pos hz)).1 hs
        _ = Λ * w'.1 (z a₁ - z b₁) := mul_comm _ _
    have he1 : ∀ i, padicNorm (p : ℕ) (e i) ≤ 1 := by
      intro i
      have hc : IsIntegral ℤ ((e i : ℚ) : F) := by
        have h := CountingFieldsBounds.MatrixLinearNs188.WittSubspaceAlgebraNs.witt_subspace_prop_lem_360 z hint i
        rwa [he] at h
      have h := ArtinGaloisNs1054.WittSubspaceNs52.matrix_linear_le_of_fin_place_lem_2 hc w'
      rw [h_mvpoly_poly_hyp_94] at h
      exact_mod_cast (pow_le_one_iff_of_nonneg (by exact_mod_cast padicNorm.nonneg _) core_arithmetic_le_lem_1142).1 h
    have h_step_hyp_54946 : ∀ i, w'.1 (polyCoeffSumDef z β i) ≤ 1 := by
      intro i
      rw [core_arithmetic_eq_lem_15176]
      show w'.1 ((v i : ℚ) : F) ≤ 1
      have h_eq_hyp_7176 : padicNorm (p : ℕ) (v i) ≤ 1 := by
        obtain ⟨j, hj⟩ := hDL.1 i
        have h := h_step_hyp_10612 j p p.2
        rw [hj, CountingFieldsBounds.MatrixLinearNs188.WittSubspaceAlgebraNs.deriv_eq_lem_134, aeval_X] at h
        by_cases h1 : padicNorm (p : ℕ) (e i) = 1
        · rw [if_pos (Or.inr h1), h1] at h
          simpa using h
        · rw [if_neg (fun h2 => h2.elim hA h1)] at h
          exact h.trans (WittSubspaceNs968.padic_norm_le_of_prime_lem_10 (lt_of_le_of_ne (he1 i) h1))
      rw [hv']
      exact pow_le_one₀ (by exact_mod_cast padicNorm.nonneg _) (by exact_mod_cast h_eq_hyp_7176)
    have polynomial_rings_eq_lem_774 : 1 < Λ := one_lt_pow₀ (by exact_mod_cast p.2.one_lt) core_arithmetic_le_lem_1142
    have hlt := strict F w'.1 d Λ z β hw1 polynomial_rings_eq_lem_774
        (fun k hk abs_exists_lem_270 => hunit k hk ((abs_exists_lem_270.trans h_step_hyp_38314).trans h_nat_deg_eq_hyp_30))
      (fun b => ArtinGaloisNs1054.WittSubspaceNs52.matrix_linear_le_of_fin_place_lem_2 (hint b) w') h_step_hyp_54946 hdiff a
    have h_step_hyp_24542 : w' ((p : ℕ) : F) = Λ⁻¹ := by
      have h := h_mvpoly_poly_hyp_94 ((p : ℕ) : ℚ)
      rw [padicNorm.padicNorm_p_of_prime] at h
      rw [h_step_hyp_40176]
      simpa using h
    rw [map_mul, h_step_hyp_24542]
    exact (inv_mul_lt_iff₀ h_le_hyp_6862).2 (by rw [mul_one]; exact hlt)
  have hle := radical F τ m p (z a) R h_integral_hyp_2 p.2 matrix_linear_eq_lem_7668 core_arithmetic_eq_lem_7230 w hwp
  rw [← h_mem_hyp_2266] at hle
  rw [map_mul]
  exact (mul_le_of_le_one_left (apply_nonneg w _) (h_abs_le_hyp_192 _)).trans hle

end ExplicitBounds.CountingFieldsBounds.TowerConstants
