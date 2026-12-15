module
public import Proofs.AbelianHeights.CorollariesDetPrimeZmod

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm

private lemma abelian_heights_exists_of_prime_lem_4 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ n s k, IsPrimeZmodDvdPred p n s k ∧ k = if p % 3 = 2 then 2 else 10 := by
  have h3 : p % 3 = 1 ∨ p % 3 = 2 := by
    have : p % 3 ≠ 0 := by
      intro h
      have := (Nat.Prime.eq_one_or_self_of_dvd hp 3 (Nat.dvd_of_mod_eq_zero h))
      omega
    omega
  have h2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  obtain ⟨n, hn, h_dvd_hyp_98⟩ : ∃ n, (n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) ∧ 8 ∣ n + p := by
    have : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    rcases this with h | h | h | h
    · exact ⟨7, by omega, by omega⟩
    · exact ⟨13, by omega, by omega⟩
    · exact ⟨19, by omega, by omega⟩
    · exact ⟨1, by omega, by omega⟩
  rcases h3 with h | h
  · exact ⟨n, 17, 10, ⟨hn, h_dvd_hyp_98, Or.inr ⟨h, rfl, rfl⟩⟩, by simp [h]⟩
  · exact ⟨n, 1, 2, ⟨hn, h_dvd_hyp_98, Or.inl ⟨h, rfl, rfl⟩⟩, by simp [h]⟩

private lemma core_arithmetic_eq_lem_266 {F : Type} [Field F] (φ : F →+* ℂ) :
    ∃ ι : AlgebraicClosure F →+* ℂ, ∀ x, ι (algebraMap F _ x) = φ x := by
  let _ : Algebra F ℂ := φ.toAlgebra
  refine ⟨(IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).toRingHom, fun x => ?_⟩
  exact (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).commutes x

private lemma abelian_heights_ne_lem_28 {F : Type} [Field F] (W : WeierstrassCurve F) (φ : F →+* ℂ) (hΔ : W.Δ ≠ 0) :
    φ W.c₄ ^ 3 ≠ φ W.c₆ ^ 2 ∧
      φ (jInv W) = 1728 * φ W.c₄ ^ 3 / (φ W.c₄ ^ 3 - φ W.c₆ ^ 2) := by
  have hrel : 1728 * W.Δ = W.c₄ ^ 3 - W.c₆ ^ 2 := W.c_relation
  have h_sum_hyp_324 : 1728 * φ W.Δ = φ W.c₄ ^ 3 - φ W.c₆ ^ 2 := by
    have := congrArg φ hrel
    simp only [map_mul, map_sub, map_pow, map_ofNat] at this
    exact this
  have hD : φ W.Δ ≠ 0 := (map_ne_zero φ).mpr hΔ
  have coeff_ne_zero_of_val_lem : φ W.c₄ ^ 3 - φ W.c₆ ^ 2 ≠ 0 := by
    rw [← h_sum_hyp_324]; exact mul_ne_zero (by norm_num) hD
  refine ⟨fun h => coeff_ne_zero_of_val_lem (by rw [h, sub_self]), ?_⟩
  rw [← h_sum_hyp_324, jInv, map_div₀, map_pow]
  field_simp

private lemma abelian_heights_eq_lem_1592 {r u v : ℂ} (h : r ^ 2 - (u + v) * r + u * v = 0) :
    r = u ∨ r = v := by
  have : (r - u) * (r - v) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

private def abelianHeightsDef_180 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private lemma combinatorics_graph_le_lem_1352 : abelianHeightsDef_344 = abelianHeightsDef_180 160 := rfl

private lemma abelian_heights_le_lem_202 (k : ℕ) (hk : 3 ≤ k) : 20 ≤ abelianHeightsDef_180 k := by
  unfold abelianHeightsDef_180
  have h1 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h2 : 2 ^ 2 ^ 3 ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h1
  calc 20 ≤ 2 ^ 2 ^ 3 := by norm_num
    _ ≤ 2 ^ 2 ^ k := h2

private lemma prime_spectrum_val_eq_zero_lem_4 {p : ℕ} (h : abelianHeightsDef_344 ≤ p) : 20 ≤ p := by
  rw [combinatorics_graph_le_lem_1352] at h
  have := abelian_heights_le_lem_202 160 (by norm_num)
  omega

private lemma abelian_heights_le_lem_892 {p : ℕ} (h : 20 ≤ p) : (100 : ℝ) ≤ log p ^ 20 := by
  have h2 : (2 : ℝ) ≤ log p := by
    have h_norm_lt_hyp_22 : log (16 : ℝ) ≤ log p :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 16 ≤ p))
    have : log (16 : ℝ) = 4 * log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  calc (100 : ℝ) ≤ 2 ^ 20 := by norm_num
    _ ≤ log p ^ 20 := pow_le_pow_left₀ (by norm_num) h2 20

private lemma abelian_heights_eq_of_matrix_zmod_lem_6 (h_step_hyp_10942 : IsMatrixPrimeZmodExistsPred6) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (h_le_hyp_11598 : 20 ≤ p)
    (h_step_hyp_8866 : IsPrimeZmodDvdPred p n s k) (hκ : IsCoprimeSumExistsPred2 n κ) (hρ : IsMatrixZmodMatrixExistsPred2 ρ) (τ : ℍ) :
    matrixZmodDef_28 ρ (-1) (matrixDef_484 κ τ) = matrixDef_484 κ τ := by
  have hk : Even k := by
    rcases h_step_hyp_8866.2.2 with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> decide
  have hT := (h_step_hyp_10942 p n s k κ ρ h_le_hyp_11598 h_step_hyp_8866 hκ hρ).1 (-1) τ
  have mvpoly_poly_coeff_eq_lem_106 : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (-1 : SL(2, ℤ)) = -1 := by
    simp
  have h_le_hyp_15252 : ModularForm.eta (τ : ℂ) ^ s ≠ 0 := pow_ne_zero _ (ModularForm.eta_ne_zero τ.im_pos)
  funext x
  have h := hT x
  rw [mvpoly_poly_coeff_eq_lem_106, ModularForm.SL_slash_apply] at h
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ((-1 : SL(2, ℤ)) • τ) = τ := by
    rw [show (-1 : SL(2, ℤ)) = -(1 : SL(2, ℤ)) by rfl, ModularGroup.SL_neg_smul, one_smul]
  have hden : UpperHalfPlane.denom ((-1 : SL(2, ℤ)) : GL (Fin 2) ℝ) τ = -1 := by
    simp [UpperHalfPlane.denom]
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_560, hden] at h
  have deriv_coeff_nat_deg_le_lem_6 : ((-1 : ℂ)) ^ (-(k : ℤ)) = 1 := by
    rw [_root_.zpow_neg, Even.neg_one_zpow (by exact_mod_cast hk), inv_one]
  rw [deriv_coeff_nat_deg_le_lem_6, mul_one] at h
  have matrixLinearDef_1242 : matrixZmodDef_28 ρ (-1) (contDef_28 κ s τ) x =
      matrixZmodDef_28 ρ (-1) (matrixDef_484 κ τ) x * ModularForm.eta (τ : ℂ) ^ s := by
    simp only [matrixZmodDef_28, contDef_28, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [matrixLinearDef_1242, contDef_28] at h
  exact (mul_right_cancel₀ h_le_hyp_15252 h).symm

theorem prime_eq_lem_158 : IsAbelianHeightsEqPred230 := by
  intro h_step_hyp_61222 h_step_hyp_36902 h_step_hyp_10942 h_step_hyp_53430 h_step_hyp_16184 h_step_hyp_6654 cardDef_78 h_sum_hyp_356 h_eq_hyp_6460 h_step_hyp_47336 h_step_hyp_23044 h_step_hyp_58228 F _ _ W p T hΔ hp h_finrank_le_hyp_52
    hd h_step_hyp_30152 hnot h_step_hyp_4030
  have : Fact p.Prime := ⟨hp⟩
  have h_le_hyp_11598 : 20 ≤ p := prime_spectrum_val_eq_zero_lem_4 h_finrank_le_hyp_52
  have h5 : 5 ≤ p := by omega
  obtain ⟨n, s, k, h_step_hyp_8866, hk⟩ := abelian_heights_exists_of_prime_lem_4 p hp h5
  have hn := h_step_hyp_8866.1
  obtain ⟨κ, hκ⟩ := h_step_hyp_61222 n hn
  obtain ⟨ρ, hρ⟩ := h_step_hyp_36902 p h5
  have h_step_hyp_50318 : IsAbelianHeightsPropPred2 W p T := ⟨h_step_hyp_30152, hnot, h_step_hyp_4030⟩
  obtain ⟨x, y, hxy⟩ := h_step_hyp_16184 F W p T hΔ hp h5 h_step_hyp_50318
  rcases h_step_hyp_6654 F W p n s k κ ρ T hΔ h_finrank_le_hyp_52 h_step_hyp_8866 hκ hρ h_step_hyp_50318 with hθ | witt_subspace_eq_zero_lem_174
  · right
    rw [← hk]
    exact hθ
  left
  have place : ∀ φ : F →+* ℂ, ∃ (τ : ℍ) (μ : ℂ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
      (a b : Fin 2 → ZMod p) (c : ZMod p), τ ∈ ModularGroup.fd ∧ IsAbelianHeightsNeZeroPred52 (φ W.c₄) (φ W.c₆) τ μ ∧
      log (max 1 ‖φ (jInv W)‖) ≤ 7 * τ.im + 100 ∧ c ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ᵥ* J = c • a ∧
      b ᵥ* J = -c • b ∧ φ x = discrZmodZmodDef τ a + discrZmodZmodDef τ b ∧ φ y = discrZmodZmodDef τ a * discrZmodZmodDef τ b ∧
      zmodMatrixZmodDef_8 ρ J (matrixDef_484 κ τ) = 0 := by
    intro φ
    obtain ⟨ι, hι⟩ := core_arithmetic_eq_lem_266 φ
    obtain ⟨coeff_ne_zero_of_val_lem, hj⟩ := abelian_heights_ne_lem_28 W φ hΔ
    obtain ⟨τ, μ, hfd, absDef_164, -, diff_on_diff_exists_lem_8⟩ := h_step_hyp_53430 (φ W.c₄) (φ W.c₆) coeff_ne_zero_of_val_lem
    have h_step_hyp_48954 : IsAbelianHeightsNeZeroPred52 (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ := by
      rw [hι, hι]; exact absDef_164
    obtain ⟨J, a, b, c, hc, ha, hb, haJ, h_step_hyp_53618, hra, core_arithmetic_eq_lem_22782, hs0⟩ := witt_subspace_eq_zero_lem_174 ι τ μ h_step_hyp_48954
    refine ⟨τ, μ, J, a, b, c, hfd, absDef_164, by rw [hj]; exact diff_on_diff_exists_lem_8, hc, ha, hb, haJ, h_step_hyp_53618, ?_, ?_, hs0⟩
    · rw [← hι, hxy.1, map_add, hra, core_arithmetic_eq_lem_22782]
    · rw [← hι, hxy.2, map_mul, hra, core_arithmetic_eq_lem_22782]
  apply h_step_hyp_58228 F W p T x y hΔ hp h_finrank_le_hyp_52 h_step_hyp_50318 hxy
  · rintro w hw hwp ⟨hx, hy⟩
    obtain ⟨φ⟩ := (inferInstance : Nonempty (F →+* ℂ))
    obtain ⟨τ, μ, J, a, b, c, -, absDef_164, -, hc, ha, hb, haJ, h_step_hyp_53618, hsx, hsy, hs0⟩ := place φ
    exact cardDef_78 p n s k κ ρ J a b c F W φ τ μ x y w h_finrank_le_hyp_52 h_step_hyp_8866 hκ hρ hΔ hc ha hb haJ h_step_hyp_53618 absDef_164 hsx hsy
      hw hwp hx hy hs0
  · intro w hw hwp
    exact h_sum_hyp_356 F W p T x y w hΔ hp h_le_hyp_11598 hd h_step_hyp_50318 hxy hw hwp
  · intro φ r hr
    obtain ⟨τ, μ, J, a, b, c, hfd, absDef_164, -, hc, ha, hb, -, -, hsx, hsy, -⟩ := place φ
    obtain ⟨coeff_ne_zero_of_val_lem, hj⟩ := abelian_heights_ne_lem_28 W φ hΔ
    rw [hsx, hsy] at hr
    rw [hj]
    rcases abelian_heights_eq_lem_1592 hr with rfl | rfl
    · exact h_step_hyp_23044 p τ _ _ μ _ h5 hfd absDef_164 coeff_ne_zero_of_val_lem ha
    · exact h_step_hyp_23044 p τ _ _ μ _ h5 hfd absDef_164 coeff_ne_zero_of_val_lem hb
  · intro φ
    obtain ⟨τ, μ, J, a, b, c, hfd, absDef_164, diff_on_diff_exists_lem_8, hc, ha, hb, haJ, h_step_hyp_53618, hsx, hsy, hs0⟩ := place φ
    obtain ⟨coeff_ne_zero_of_val_lem, hj⟩ := abelian_heights_ne_lem_28 W φ hΔ
    by_cases hy : log p ^ 20 ≤ τ.im
    · right
      by_cases ha0 : a 0 = 0
      · refine ⟨discrZmodZmodDef τ a, by rw [hsx, hsy]; ring, ?_⟩
        have hl : discrZmodZmodDef τ a = discrZmodZmodDef τ (![0, 1] : Fin 2 → ZMod p) := by
          simp [discrZmodZmodDef, ha0]
        rw [hl, hj]
        exact h_step_hyp_47336 p τ _ _ μ h5 hfd absDef_164 coeff_ne_zero_of_val_lem
      by_cases polynomial_rings_eq_lem_496 : b 0 = 0
      · refine ⟨discrZmodZmodDef τ b, by rw [hsx, hsy]; ring, ?_⟩
        have hl : discrZmodZmodDef τ b = discrZmodZmodDef τ (![0, 1] : Fin 2 → ZMod p) := by
          simp [discrZmodZmodDef, polynomial_rings_eq_lem_496]
        rw [hl, hj]
        exact h_step_hyp_47336 p τ _ _ μ h5 hfd absDef_164 coeff_ne_zero_of_val_lem
      have hneg : ρ (-1) * ρ (-1) = 1 := by rw [← map_mul]; simp
      exact absurd hs0 (h_eq_hyp_6460 p n κ ρ J a b c τ h_finrank_le_hyp_52 hn hκ hρ hneg
        (abelian_heights_eq_of_matrix_zmod_lem_6 h_step_hyp_10942 p n s k κ ρ h_le_hyp_11598 h_step_hyp_8866 hκ hρ τ) hc ha hb haJ h_step_hyp_53618 ha0 polynomial_rings_eq_lem_496 hfd hy)
    · left
      push Not at hy
      have := abelian_heights_le_lem_892 h_le_hyp_11598
      linarith

end Corollaries
