import Proofs.CombinatoricsGraph.MatrixLinearNs110ProdMem338
import Proofs.CoreArithmetic.MatrixLinearNs110MvpolyPolyEq
import Proofs.CombinatoricsGraph.MatrixLinearNs110MvpolyPolyCoeff
import Proofs.ArtinGalois.MatrixLinearNs110PolynomialRingsIff
import Proofs.WittSubspace.MatrixLinearNs110CoreArithmeticLePart2
import Proofs.WittSubspace.MatrixLinearNs110CoreArithmeticLe
import Proofs.CombinatoricsGraph.MatrixLinearNs110CombinatoricsGraphLe
import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticEq
import Proofs.PolynomialRings.MatrixLinearNs110InjProdExists
import Proofs.CombinatoricsGraph.MatrixLinearNs110InjProdExists
import Proofs.PolynomialRings.MatrixLinearNs110PolynomialRingsEqPart2
import Proofs.PolynomialRings.MatrixLinearNs110CoeffNatDeg
import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticLe
import Proofs.CoreArithmetic.MatrixLinearNs110DerivProdMem
import Proofs.ArtinGalois.MatrixLinearNs110IdealNormIdeal
import Proofs.WittSubspace.MatrixLinearNs110WittSubspaceIff
import Proofs.PolynomialRings.MatrixLinearNs110PolynomialRingsIff
import Proofs.WittSubspace.MatrixLinearNs110SumLeFin
import Proofs.ArtinGalois.MatrixLinearNs110LePrimeSpectrum
import Proofs.CoreArithmetic.CurvesWittSubspaceLe
import Proofs.PolynomialRings.CurvesMvpolyPolyCard
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart58
import Proofs.WittSubspace.PolynomialRingsNs966WittSubspaceNs38

noncomputable section

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966

open NumberField Height Module Polynomial Arithmetic2.V.EffectiveForm
open MatrixLinearNs110

namespace CoreArithmeticNs3462

theorem core_arithmetic_le_lem_262 {G : ℕ → ℕ} (hG : ∀ b, b ≤ G b) : ∀ k b, b ≤ G^[k] b
  | 0, _ => le_rfl
  | k + 1, b => by
    rw [Function.iterate_succ_apply']
    exact (core_arithmetic_le_lem_262 hG k b).trans (hG _)

theorem abelian_heights_le_lem_48 {G G' : ℕ → ℕ} (hL : Lift G G') {g g' : ℕ} (hg' : g' ≤ G g) :
    2 * G g' ≤ G' g := by
  obtain ⟨⟨hmono, deriv_coeff_nat_deg_le_lem_6⟩, core_arithmetic_le_of_exp_norm_lem⟩ := hL
  have hG : ∀ b, 2 * b ≤ G b := fun b => by
    have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith [deriv_coeff_nat_deg_le_lem_6 b]
  have val_fld_2938 : ∀ b, b ≤ G b := fun b => by linarith [hG b]
  have h3 : 2 * G g' ≤ G^[3] g := by
    have : G g' ≤ G (G g) := hmono hg'
    show 2 * G g' ≤ G (G (G g))
    linarith [hG (G (G g))]
  have h_step_hyp_53004 : G^[3] g ≤ G^[99] g := by
    have : G^[99] g = G^[96] (G^[3] g) := by rw [← Function.iterate_add_apply]
    rw [this]
    exact core_arithmetic_le_lem_262 val_fld_2938 96 _
  exact h3.trans (h_step_hyp_53004.trans (core_arithmetic_le_of_exp_norm_lem g))

theorem core_arithmetic_le_lem_66 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g d : ℕ} (hd : 4 ≤ d) (matrix_linear_eq_lem_5466 : d ≤ g) :
    d ^ 2 * (g + 1) ≤ G g := by
  have h1 : (g + 2) ^ 3 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : d ^ 2 * (g + 1) ≤ (g + 2) ^ 3 := by
    have : d ^ 2 ≤ g ^ 2 := Nat.pow_le_pow_left matrix_linear_eq_lem_5466 2
    nlinarith
  exact h2.trans (h1.trans (hG.2 g))

theorem witt_subspace_le_lem_306 {D Gg M x y S B₀ : ℝ} (h_le_hyp_3528 : 4 ≤ D) (h_eq_hyp_986 : D ≤ Gg) (hM : 0 < M)
    (hK : D + 1 ≤ M * (D - 2)) (hy : 0 ≤ y) (hS : 0 ≤ S)
    (hx : x ≤ (1 + 1 / (D ^ 2 * (Gg + 1) + 1)) * (S + y) + B₀)
    (hyx : y ≤ D / (M * (D - 2)) * x) :
    x - y ≤ (1 + 1 / (Gg + 1)) * S + 2 * |B₀| := by
  set e : ℝ := 1 / (D ^ 2 * (Gg + 1) + 1) with h_step_hyp_55846
  have h_ne_zero_hyp_1506 : 0 ≤ Gg := by linarith
  have h_lt_hyp_36 : 0 < e := by rw [h_step_hyp_55846]; positivity
  have hX : e * (D ^ 2 * (Gg + 1) + 1) = 1 := by
    rw [h_step_hyp_55846, one_div, inv_mul_cancel₀ (by positivity)]
  have has_deriv_eq_lem_62 : (0 : ℝ) < D - 2 := by linarith
  set c : ℝ := D / (M * (D - 2)) with h_step_hyp_13634
  have h_ideal_norm_ideal_lt_hyp_12 : 0 < M * (D - 2) := by positivity
  have h_le_hyp_15204 : c * (M * (D - 2)) = D := by rw [h_step_hyp_13634]; field_simp
  have hc0 : 0 ≤ c := by positivity
  have h_step_hyp_41072 : c * (D + 1) ≤ D := by linarith [mul_le_mul_of_nonneg_left hK hc0]
  set t : ℝ := 1 - c with h_step_hyp_29808
  have h_le_hyp_3840 : 1 ≤ (D + 1) * t := by rw [h_step_hyp_29808]; nlinarith
  have ht : 0 < t := by
    by_contra h
    push Not at h
    nlinarith
  have core_arithmetic_eq_lem_1284 : t ≤ 1 := by linarith
  set μ : ℝ := 4 * e / t with h_step_hyp_22160
  have hμ0 : 0 < μ := by positivity
  have h5 : 5 * (D + 1) ≤ D ^ 2 * (Gg + 1) + 1 := by nlinarith
  have h_lt_hyp_2108 : 4 * e * (D + 1) ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left h5 h_lt_hyp_36.le]
  have hμt : μ ≤ 4 * e * (D + 1) := by
    rw [h_step_hyp_22160, div_le_iff₀ ht]
    nlinarith
  have hμ1 : μ ≤ 1 := hμt.trans h_lt_hyp_2108
  have h_le_hyp_12460 : 7 * μ / 12 ≤ 1 / (Gg + 1) := by
    have h1 : 7 * μ / 12 ≤ 7 * (e * (D + 1)) / 3 := by linarith
    refine h1.trans ?_
    have h7 : 7 * (D + 1) ≤ 3 * D ^ 2 := by nlinarith
    have hP : 7 * (D + 1) * (Gg + 1) ≤ 3 * (D ^ 2 * (Gg + 1) + 1) := by
      nlinarith [mul_le_mul_of_nonneg_right h7 (by linarith : (0 : ℝ) ≤ Gg + 1)]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hP h_lt_hyp_36.le]
  have he_eq : e = μ * t / 4 := by rw [h_step_hyp_22160]; field_simp
  have key := Curves.CoreArithmeticNs276.witt_subspace_le_lem_306 ht core_arithmetic_eq_lem_1284 (by rw [h_step_hyp_29808]; ring) he_eq hμ0 hμ1
    hy hS hx hyx
  have hfin : (1 + 7 * μ / 12) * S ≤ (1 + 1 / (Gg + 1)) * S :=
    mul_le_mul_of_nonneg_right (by linarith) hS
  linarith

end CoreArithmeticNs3462

theorem CoreArithmeticNs3462 : IsWittSubspaceLtPred62 := by
  intro hCB val_fld_4704 G G' h_step_hyp_58680 hDiv g d matrix_linear_eq_lem_5466 m h_finrank_le_hyp_74 hdm
  have h_eq_hyp_7690 : 4 ≤ d := by
    rcases (by omega : d ≤ 2 ∨ d = 3 ∨ 4 ≤ d) with h | h | h
    · have h' : d - 2 = 0 := by omega
      rw [h'] at hdm
      simp at hdm
    · subst h
      have := Nat.le_of_dvd (by norm_num) h_finrank_le_hyp_74
      norm_num at hdm
      omega
    · exact h
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hdm
    · exact h
  have h_poly_hyp_102 : 3 ≤ d := by omega
  have hg' : d ^ 2 * (g + 1) ≤ G g := CoreArithmeticNs3462.core_arithmetic_le_lem_66 h_step_hyp_58680.1 h_eq_hyp_7690 matrix_linear_eq_lem_5466
  have hconst := CoreArithmeticNs3462.abelian_heights_le_lem_48 h_step_hyp_58680 hg'
  have h_le_hyp_3794 : d ≤ d ^ 2 * (g + 1) := by nlinarith
  have hgg' : g ≤ d ^ 2 * (g + 1) :=
    (Nat.le_succ g).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hDiv' := hDiv (d ^ 2 * (g + 1)) d h_le_hyp_3794
  have h_eq_hyp_8194 : (1 : ℝ) / (((d ^ 2 * (g + 1) : ℕ) : ℝ) + 1) =
      1 / ((d : ℝ) ^ 2 * ((g : ℝ) + 1) + 1) := by push_cast; ring
  rw [h_eq_hyp_8194] at hDiv'
  have h_lt_hyp_1068 : 2 * |(G (d ^ 2 * (g + 1)) : ℝ)| ≤ (G' g : ℝ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hconst
  have h_le_hyp_3528 : (4 : ℝ) ≤ d := by exact_mod_cast h_eq_hyp_7690
  have h_eq_hyp_986 : (d : ℝ) ≤ g := by exact_mod_cast matrix_linear_eq_lem_5466
  have has_deriv_eq_lem_62 : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have h_abs_hyp_162 : (0 : ℝ) < m := by exact_mod_cast hm
  have hK : (d : ℝ) + 1 ≤ (m : ℝ) * ((d : ℝ) - 2) := by
    have h := (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt hdm)
    rw [Nat.cast_succ, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ d)] at h
    simpa using h
  have h_eq_hyp_6390 := MatrixLinearNs110.artin_galois_eq_lem_5076
  intro F E _ _ _ _ _ hr f α hinj mvpoly_poly_coeff_eq_lem_106
  have hD := hDiv' F E (hr.trans hgg') f α hinj mvpoly_poly_coeff_eq_lem_106
  have hL := val_fld_4704 F E d m f α h_poly_hyp_102 h_finrank_le_hyp_74 hinj mvpoly_poly_coeff_eq_lem_106
  obtain ⟨hiso, -, hk⟩ := hCB E d α h_poly_hyp_102 hinj
  have core_arithmetic_exists_lem_758 : 0 ≤ convex_measure_eq_lem_1400 α := finsum_nonneg fun w => Real.log_nonneg (hiso w)
  have hQ := (h_eq_hyp_6390.1 F {w | ¬IsMvpolyPolyDiscrExistsPred4 m f w} {w | ¬IsMvpolyPolyDiscrExistsPred4 m f w}).1
  have h_step_hyp_53560 : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    apply Real.log_nonneg
    have h := Int.one_le_abs (NumberField.discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast h
  have h_le_hyp_5318 : 0 ≤ (G' g : ℝ) := Nat.cast_nonneg _
  have hε0 : (0 : ℝ) ≤ 1 / ((g : ℝ) + 1) := by positivity
  rcases (Nat.cast_nonneg (finrank F E) : (0 : ℝ) ≤ _).eq_or_lt with hn | hn
  · rw [← hn, div_zero]
    have : 0 ≤ (1 + 1 / ((g : ℝ) + 1)) *
        (primeSum {w | ¬IsMvpolyPolyDiscrExistsPred4 m f w} + Real.log |(NumberField.discr F : ℝ)|) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · set n : ℝ := (finrank F E : ℝ) with h_step_hyp_57984
    set S : ℝ := primeSum {w | ¬IsMvpolyPolyDiscrExistsPred4 m f w} + Real.log |(NumberField.discr F : ℝ)|
      with h_step_hyp_29150
    have hS : 0 ≤ S := by linarith
    have hy : 0 ≤ convex_measure_eq_lem_1400 α / m / n := by positivity
    have hx : diffHeight α / n ≤ (1 + 1 / ((d : ℝ) ^ 2 * ((g : ℝ) + 1) + 1)) *
        (S + convex_measure_eq_lem_1400 α / m / n) + (G (d ^ 2 * (g + 1)) : ℝ) := by
      have : primeSum {w | ¬ArtinGaloisNs3078 f w} + Real.log |(NumberField.discr F : ℝ)| ≤
          S + convex_measure_eq_lem_1400 α / m / n := by rw [h_step_hyp_29150]; linarith
      have := mul_le_mul_of_nonneg_left this
        (by positivity : (0 : ℝ) ≤ 1 + 1 / ((d : ℝ) ^ 2 * ((g : ℝ) + 1) + 1))
      linarith
    have hyx : convex_measure_eq_lem_1400 α / m / n ≤ (d : ℝ) / (m * ((d : ℝ) - 2)) * (diffHeight α / n) := by
      have h1 : convex_measure_eq_lem_1400 α ≤ d * diffHeight α / ((d : ℝ) - 2) := by
        rw [le_div_iff₀ has_deriv_eq_lem_62]; linarith
      have h2 : convex_measure_eq_lem_1400 α / m / n ≤ d * diffHeight α / ((d : ℝ) - 2) / m / n :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h1 h_abs_hyp_162.le) hn.le
      calc convex_measure_eq_lem_1400 α / m / n ≤ d * diffHeight α / ((d : ℝ) - 2) / m / n := h2
        _ = (d : ℝ) / (m * ((d : ℝ) - 2)) * (diffHeight α / n) := by field_simp
    have key := CoreArithmeticNs3462.witt_subspace_le_lem_306 h_le_hyp_3528 h_eq_hyp_986 h_abs_hyp_162 hK hy hS hx hyx
    rw [sub_div]
    linarith

end Arithmetic2.MilnorWood.PolynomialRingsNs966
