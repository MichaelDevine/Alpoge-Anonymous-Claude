import Mathlib
import Proofs.ArtinGalois.GArtinGalois778
import Proofs.MatrixLinear.MatrixLinearNs1378CoreArithmeticNs180

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.G.ArtinGaloisCoreNs6

noncomputable section

theorem core_arithmetic_eq_zero_lem_120 (τ : ℂ) (a0 matrix_linear_eq_lem_4104 c0 : ℤ) (ha0 : a0 ≠ 0)
    (hq : (a0 : ℂ) * τ ^ 2 + (matrix_linear_eq_lem_4104 : ℂ) * τ + (c0 : ℂ) = 0) :
    ∃ a b c : ℤ, 0 < a ∧ (∀ e : ℤ, e ∣ a → e ∣ b → e ∣ c → IsUnit e) ∧
      (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0 := by
  obtain ⟨a1, mvpoly_poly_eq_lem_1986, c1, k, hk, rfl, rfl, rfl, hp⟩ := PolynomialRingsNs360.J.MatrixLinearNs1378.matrix_linear_dvd_lem_86 (b := matrix_linear_eq_lem_4104) (c := c0) ha0
  have polynomial_rings_eq_lem_774 : (a1 : ℂ) * τ ^ 2 + (mvpoly_poly_eq_lem_1986 : ℂ) * τ + (c1 : ℂ) = 0 := by
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    have e : (k : ℂ) * ((a1 : ℂ) * τ ^ 2 + (mvpoly_poly_eq_lem_1986 : ℂ) * τ + (c1 : ℂ)) = 0 := by
      push_cast at hq
      linear_combination hq
    rcases mul_eq_zero.mp e with e | e
    · exact absurd e hk'
    · exact e
  have polynomial_rings_lt_lem_106 : a1 ≠ 0 := by
    rintro rfl
    exact ha0 (by simp)
  rcases lt_or_gt_of_ne polynomial_rings_lt_lem_106 with h | h
  · refine ⟨-a1, -mvpoly_poly_eq_lem_1986, -c1, by omega, fun e h1 h2 h3 => hp e ((dvd_neg).mp h1) ((dvd_neg).mp h2)
      ((dvd_neg).mp h3), ?_⟩
    push_cast
    linear_combination -polynomial_rings_eq_lem_774
  · exact ⟨a1, mvpoly_poly_eq_lem_1986, c1, h, hp, polynomial_rings_eq_lem_774⟩

theorem core_arithmetic_le_lem_4996 {A : ℝ} (hA : 0 ≤ A) (B : ℕ) {m n : ℕ} (h : m ≤ n) :
    AbelianHeightsNs446.MatrixLinearNs650 A B m ≤ AbelianHeightsNs446.MatrixLinearNs650 A B n := by
  unfold AbelianHeightsNs446.MatrixLinearNs650
  apply Nat.ceil_mono
  have hmn : (6 * (m : ℝ)) ≤ 6 * (n : ℝ) := by
    have : (m : ℝ) ≤ n := by exact_mod_cast h
    linarith
  have hp : (6 * (m : ℝ)) ^ (B + 4) ≤ (6 * (n : ℝ)) ^ (B + 4) :=
    pow_le_pow_left₀ (by positivity) hmn _
  have h_le_hyp_13876 : (0 : ℝ) ≤ 1024 * A := by linarith
  exact mul_le_mul_of_nonneg_left hp h_le_hyp_13876

theorem core_arithmetic_le_lem_1612 {A : ℝ} (hA : 0 ≤ A) (B : ℕ) {d' d : ℕ} (h : d' ≤ 12 * d) {C : ℝ} (hC : 0 ≤ C) :
    (8 * (6 * (d' : ℝ)) * (AbelianHeightsNs446.MatrixLinearNs650 A B (6 * d') : ℝ) ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 + C) ^ 4 ≤ PolynomialRingsNs1210 A B d C := by
  unfold PolynomialRingsNs1210
  have h1 : 6 * (d' : ℝ) ≤ 72 * (d : ℝ) := by
    have : (d' : ℝ) ≤ 12 * d := by exact_mod_cast h
    linarith
  have h2 : (AbelianHeightsNs446.MatrixLinearNs650 A B (6 * d') : ℝ) ≤ (AbelianHeightsNs446.MatrixLinearNs650 A B (72 * d) : ℝ) := by
    exact_mod_cast core_arithmetic_le_lem_4996 hA B (by omega)
  have h3 : (AbelianHeightsNs446.MatrixLinearNs650 A B (6 * d') : ℝ) ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 ≤ (AbelianHeightsNs446.MatrixLinearNs650 A B (72 * d) : ℝ) ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h2 _
  have h4 : 6 * (d' : ℝ) * (AbelianHeightsNs446.MatrixLinearNs650 A B (6 * d') : ℝ) ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 ≤
      72 * (d : ℝ) * (AbelianHeightsNs446.MatrixLinearNs650 A B (72 * d) : ℝ) ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 :=
    mul_le_mul h1 h3 (pow_nonneg (Nat.cast_nonneg _) _) (by positivity)
  have h5 : 8 * (6 * (d' : ℝ)) * (AbelianHeightsNs446.MatrixLinearNs650 A B (6 * d') : ℝ) ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 + C ≤
      8 * (72 * (d : ℝ)) * (AbelianHeightsNs446.MatrixLinearNs650 A B (72 * d) : ℝ) ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 + C := by
    nlinarith
  exact pow_le_pow_left₀ (add_nonneg (mul_nonneg (by positivity) (pow_nonneg (Nat.cast_nonneg _) _)) hC) h5 4

theorem core_arithmetic_eq_lem_24782 (hr : IsFinrankExistsPred146) (hh : IsFinrankAbsExistsPred4) : ArtinGaloisNs678 := by
  obtain ⟨C, val_fld_5594, hC⟩ := hh
  refine ⟨C, val_fld_5594, ?_⟩
  intro A B hA hU F hF x hx abs_eq_lem_1044
  obtain ⟨τ, a0, matrix_linear_eq_lem_4104, c0, ha0, polynomial_rings_eq_lem_1442, rfl⟩ := abs_eq_lem_1044
  obtain ⟨a, b, c, ha, hp, hq⟩ := core_arithmetic_eq_zero_lem_120 (τ : ℂ) a0 matrix_linear_eq_lem_4104 c0 ha0 polynomial_rings_eq_lem_1442
  have hτ : (τ : ℂ) ∈ MatrixLinearNs4 := τ.im_pos
  have h_step_hyp_7800 : artinGaloisDef_834 (τ : ℂ) ∈ F := by rw [norm_iff_lem_6]; exact hx
  obtain ⟨F', h_finrank_le_hyp_92, h_step_hyp_10190, IsPolyCoeffNatDegLePred6, hj, r, h_step_hyp_29440, norm_le_lem_480⟩ := hr F hF τ a b c hτ ha hp hq h_step_hyp_7800
  have h_mem_hyp_1332 : (a : ℂ) * τ ∈ MatrixLinearNs4 := by
    show 0 < ((a : ℂ) * τ).im
    have : ((a : ℂ) * (τ : ℂ)).im = (a : ℝ) * (τ : ℂ).im := by simp
    rw [this]
    exact mul_pos (by exact_mod_cast ha) τ.im_pos
  have hq' : ((a : ℂ) * τ) ^ 2 + (b : ℂ) * ((a : ℂ) * τ) + ((a * c : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (a : ℂ) * hq
  have hD : b ^ 2 - 4 * (a * c) = b ^ 2 - 4 * a * c := by ring
  have hsq : ∃ r ∈ F', r ^ 2 = ((b ^ 2 - 4 * (a * c) : ℤ) : ℂ) := ⟨r, h_step_hyp_29440, by rw [norm_le_lem_480, hD]⟩
  have supp_coeff_le_of_mvpoly_poly_lem_80 := hC A B hA hU F' h_step_hyp_10190 ((a : ℂ) * τ) b (a * c) h_mem_hyp_1332 hq' hj hsq
  rw [hD] at supp_coeff_le_of_mvpoly_poly_lem_80
  set κ : ℤ := (3 - b) / 2 with hκ
  have hκ' : 2 * κ + b = 2 ∨ 2 * κ + b = 3 := by omega
  obtain ⟨hM, hP, hlo, hhi⟩ := PolynomialRingsNs360.J.matrix_linear_eq_lem_7202.2.2.2.1 τ a b c κ hτ ha.ne' hq hp hκ'
  have hrel := PolynomialRingsNs360.J.matrix_linear_eq_lem_7202.2.1.1 (PolynomialRingsNs360.J.matrixDef_806 a b c κ) τ τ hτ hM
  rw [PolynomialRingsNs360.J.MatrixLinearNs1378.matrix_linear_dvd_lem_90 hP] at hrel
  simp only [Nat.cast_one, one_pow, Int.ediv_one] at hrel
  rw [norm_iff_lem_6] at hrel
  set g := (PolynomialRingsNs360.J.matrixDef_806 a b c κ).det with hg
  have h2 : (2 : ℝ) ≤ (g : ℝ) := le_trans (le_max_left _ _) hlo
  have h2' : 2 ≤ g := by exact_mod_cast h2
  refine ⟨g.toNat, by omega, ?_, hrel⟩
  have h_le_hyp_7400 : ((g.toNat : ℕ) : ℝ) = (g : ℝ) := by
    have : ((g.toNat : ℕ) : ℤ) = g := Int.toNat_of_nonneg (by omega)
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) this
  rw [h_le_hyp_7400]
  have h_eq_hyp_1618 : (g : ℝ) ≤ ((|b ^ 2 - 4 * a * c| : ℤ) : ℝ) := by exact_mod_cast hhi
  exact le_trans h_eq_hyp_1618 (le_trans supp_coeff_le_of_mvpoly_poly_lem_80 (core_arithmetic_le_lem_1612 (by linarith) B IsPolyCoeffNatDegLePred6 val_fld_5594))

end

end PolynomialRingsNs360.G.ArtinGaloisCoreNs6

namespace PolynomialRingsNs360.G

theorem core_arithmetic_eq_lem_10748 (hr : IsFinrankExistsPred146) (hh : IsFinrankAbsExistsPred4) : ArtinGaloisNs678 := ArtinGaloisCoreNs6.core_arithmetic_eq_lem_24782 hr hh

end PolynomialRingsNs360.G
