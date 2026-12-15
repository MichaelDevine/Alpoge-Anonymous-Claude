import Proofs.SchemesCurves.CoreArithmeticNs1558ArtinGalois40
import Proofs.AbelianHeights.AbelianHeightsNs390BoundsWittSubspaceMvpoly

noncomputable section
namespace Arithmetic2.CoreArithmeticNs1558
open NumberField Arithmetic2.CompleteVarieties Arithmetic2.CompleteVarieties.CoreArithmeticNs2554 Arithmetic2.V.SharpForm Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390

namespace CoreArithmeticNs1736

theorem core_arithmetic_prop_lem_2752 {e e' : ℕ → ℕ → ℕ → ℕ} {err err' : ℕ → ℕ → ℕ → ℝ → ℝ} (h : CoreArithmeticNs2792 e err)
    (he : ∀ g n d, e g n d ≤ e' g n d) (h_sum_hyp_8 : ∀ g n d L, 0 ≤ L → err g n d L ≤ err' g n d L) :
    CoreArithmeticNs2792 e' err' := by
  intro g n k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  exact (h g n k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP).imp (abelian_heights_prop_lem_178 (he _ _ _))
    fun hb b T Y W c u v h_step_hyp_7160 hc => (hb b T Y W c u v h_step_hyp_7160 hc).trans
      (add_le_add le_rfl (h_sum_hyp_8 _ _ _ _ (discr_abs_le_lem_22 F)))

theorem core_arithmetic_prop_lem_3966 {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} {e' : ℕ → ℕ → ℕ} {err' : ℕ → ℕ → ℝ → ℝ}
    (h : CoreArithmeticNs2792 e err) (he : ∀ g d, e g g d ≤ e' g d) (h_sum_hyp_8 : ∀ g d L, 0 ≤ L → err g g d L ≤ err' g d L) :
    CoreArithmeticNs2554.IsCoreArithmeticLePred134 e' err' := by
  intro g k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  exact (h g g k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP).imp (abelian_heights_prop_lem_178 (he _ _))
    fun hb b T Y W c u v h_step_hyp_7160 hc => (hb b T Y W c u v h_step_hyp_7160 hc).trans
      (add_le_add le_rfl (h_sum_hyp_8 _ _ _ (discr_abs_le_lem_22 F)))

theorem log_le_lem_192 {a b : ℕ} (L : ℝ) (h : a ≤ b) : L + a ≤ L + b := by
  gcongr

theorem log_abs_le_lem_130 (N : ℕ) : Real.log N ≤ Nat.log 2 N + 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h₁ : (N : ℝ) ≤ 2 ^ (Nat.log 2 N + 1) := by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two N).le
  have h₂ := Real.log_le_log (by exact_mod_cast hN) h₁
  rw [Real.log_pow] at h₂
  have h₃ : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h₄ : (0 : ℝ) ≤ (Nat.log 2 N + 1 : ℕ) := Nat.cast_nonneg _
  have h₅ := mul_le_mul_of_nonneg_left h₃ h₄
  push_cast at h₂ h₅
  linarith

theorem prime_spectrum_fin_place_ideal_iff_lem_2 (s N d : ℕ) :
    (d : ℝ) + d * (1 + 2 * Real.log N) ≤ d * ((s + 2 * Nat.log 2 N + 4 : ℕ) : ℝ) := by
  have h := log_abs_le_lem_130 N
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hc : (2 : ℝ) + 2 * Real.log N ≤ ((s + 2 * Nat.log 2 N + 4 : ℕ) : ℝ) := by
    push_cast
    linarith
  calc (d : ℝ) + d * (1 + 2 * Real.log N) = d * (2 + 2 * Real.log N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg d)

theorem witt_subspace_le_lem_306 {X T Y d : ℕ} {L : ℝ} (hL : 0 ≤ L) (h : X + T ≤ Y) :
    (X : ℝ) * (d * (1 + Real.log d) ^ X + L) + d * T ≤ (Y : ℝ) * (d * (1 + Real.log d) ^ Y + L) := by
  have hc : 1 ≤ 1 + Real.log d := le_add_of_nonneg_right (Real.log_natCast_nonneg d)
  have h1 : (d : ℝ) * (1 + Real.log d) ^ X + L ≤ d * (1 + Real.log d) ^ Y + L := by
    have := pow_le_pow_right₀ hc (show X ≤ Y by omega)
    gcongr
  have h2 : (d : ℝ) ≤ d * (1 + Real.log d) ^ Y + L :=
    le_add_of_le_of_nonneg (le_mul_of_one_le_right (Nat.cast_nonneg d) (one_le_pow₀ hc)) hL
  have h3 : (X : ℝ) + T ≤ Y := by exact_mod_cast h
  generalize (d : ℝ) * (1 + Real.log d) ^ Y + L = M at h1 h2
  have hM : 0 ≤ M := (Nat.cast_nonneg d).trans h2
  rw [mul_comm (d : ℝ) T]
  calc _ ≤ X * M + T * M := by gcongr
    _ = (X + T) * M := by ring
    _ ≤ _ := by gcongr

theorem core_arithmetic_le_lem_3472 {S Y s x d : ℕ} (h : S + (d + 1) * (s + x + 4) ≤ Y) : S + s ≤ Y := by
  have h₁ : s ≤ (d + 1) * (s + x + 4) := (show s ≤ s + x + 4 by omega).trans (Nat.le_mul_of_pos_left _ d.succ_pos)
  generalize (d + 1) * (s + x + 4) = M at h h₁
  omega

theorem core_arithmetic_le_lem_4068 {S Y s N d : ℕ} {L : ℝ} (h : S + (d + 1) * (s + 2 * Nat.log 2 N + 4) ≤ Y) :
    L + S + d * (1 + 2 * Real.log N) ≤ L + Y := by
  have h₁ := prime_spectrum_fin_place_ideal_iff_lem_2 s N d
  have h₂ : ((S + (d + 1) * (s + 2 * Nat.log 2 N + 4) : ℕ) : ℝ) ≤ Y := by exact_mod_cast h
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_succ] at h₂
  have hc : (0 : ℝ) ≤ ((s + 2 * Nat.log 2 N + 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  generalize ((s + 2 * Nat.log 2 N + 4 : ℕ) : ℝ) = c at h₁ h₂ hc
  nlinarith

theorem log_le_lem_672 {X Y s x : ℕ} (h : X + (s + x + 4) ≤ Y) : X + s ≤ Y := by
  omega

theorem log_le_lem_70 {X Y s N d : ℕ} {L : ℝ} (hL : 0 ≤ L) (h : X + (s + 2 * Nat.log 2 N + 4) ≤ Y) :
    (X : ℝ) * (d * (1 + Real.log d) ^ X + L) + d + d * (1 + 2 * Real.log N) ≤
      (Y : ℝ) * (d * (1 + Real.log d) ^ Y + L) := by
  have h₁ := witt_subspace_le_lem_306 (d := d) hL h
  have h₂ := prime_spectrum_fin_place_ideal_iff_lem_2 s N d
  linarith

theorem core_arithmetic_prop_of_log_lem_8 (hB : IsSchemesCurvesLePred48)
    (h : CoreArithmeticNs2792 (fun g n d => wittSubspaceDef_220 (g + d) (schemesCurvesDef_362 g n) + size (inj_exists_of_matrix_lem g + sumDef_256 (inj_exists_of_matrix_lem g) 3))
      fun g n d L => L + wittSubspaceDef_220 (g + d) (schemesCurvesDef_362 g n) + d * (1 + 2 * Real.log (schemesCurvesDef_738 g : ℕ))) :
    CoreArithmeticNs1558.IsCoreArithmeticEqPred600 :=
  core_arithmetic_prop_lem_2752 h (fun g n d => core_arithmetic_le_lem_3472 (hB g n d).2.1) fun g n d _ _ => core_arithmetic_le_lem_4068 (hB g n d).2.1

theorem core_arithmetic_prop_lem_320 {F : ℕ → ℕ → ℕ} {G : ℕ → ℕ} (hFG : ∀ g d, F (g + d) g ≤ G (g + d))
    (h : CoreArithmeticNs2792 (fun g n d => F (g + d) n) fun g n d L => L + F (g + d) n) : IsSchemesCurvesEqPred234 G :=
  core_arithmetic_prop_lem_3966 h hFG fun g d L _ => log_le_lem_192 L (hFG g d)

theorem core_arithmetic_prop_of_log_lem_10 (hB : IsSchemesCurvesLePred48)
    (h : CoreArithmeticNs2792 (fun g n _ => schemesCurvesDef_520 g n + size (inj_exists_of_matrix_lem g + sumDef_256 (inj_exists_of_matrix_lem g) 3)) fun g n d L =>
      schemesCurvesDef_520 g n * (d * (1 + Real.log d) ^ schemesCurvesDef_520 g n + L) + d + d * (1 + 2 * Real.log (schemesCurvesDef_738 g : ℕ))) :
    IsLogEqPred4 :=
  core_arithmetic_prop_lem_2752 h (fun g n d => log_le_lem_672 (hB g n d).1) fun g n d _ hL => log_le_lem_70 hL (hB g n d).1

end CoreArithmeticNs1736

open CoreArithmeticNs1736 in
theorem core_arithmetic_eq_lem_8724 : CoreArithmeticNs1736 := fun hB =>
  ⟨fun h => have hS := core_arithmetic_prop_of_log_lem_8 hB h
    ⟨hS, core_arithmetic_prop_lem_320 (F := schemesCurvesDef_308) (G := schemesCurvesDef_872) (fun g d => (hB g g d).2.2) hS⟩, core_arithmetic_prop_of_log_lem_10 hB⟩

end Arithmetic2.CoreArithmeticNs1558
