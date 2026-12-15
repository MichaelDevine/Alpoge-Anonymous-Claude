import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
import Proofs.PolynomialRings.ArtinGaloisNs2226PolynomialRingsEq
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisMem
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisIff
import Proofs.AbelianHeights.PolynomialRingsNs966LogHeightDiscr

noncomputable section

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966

open NumberField Height Module Arithmetic2.V Arithmetic2.V.EffectiveForm MatrixLinearNs110
open NumberField Height Module Arithmetic2.V Arithmetic2.V.EffectiveForm MatrixLinearNs110

namespace WittSubspaceNs950

theorem abelian_heights_prop_lem_178 {e e' : ℕ} {σ R : Type} [CommRing R] {t : σ → R} (h : e ≤ e') :
    Exceptional e t → Exceptional e' t := fun ⟨H, h0, ⟨hd, hc⟩, hz⟩ =>
  ⟨H, h0, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

theorem tensorLiouvilleDef_6 {g s : ℕ} (hs : 2 * g + 3 ≤ s) {h A : ℝ} (hA : 0 ≤ A)
    (hh : (1 - 2 / ((s : ℝ) + 1)) * h ≤ A) : h ≤ (1 + 1 / ((g : ℝ) + 1)) * A := by
  have hs' : (2 * g + 3 : ℝ) ≤ s := by exact_mod_cast hs
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hs1 : (0 : ℝ) < s + 1 := by linarith
  have hpos : (0 : ℝ) < s - 1 := by linarith
  have e : ((s : ℝ) + 1) * ((1 - 2 / ((s : ℝ) + 1)) * h) = (s - 1) * h := by
    field_simp; ring
  have key : ((s : ℝ) - 1) * h ≤ (s + 1) * A := by
    rw [← e]; exact mul_le_mul_of_nonneg_left hh hs1.le
  have eg : (1 + 1 / ((g : ℝ) + 1)) = (g + 2) / (g + 1) := by field_simp; ring
  rw [eg, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have linear_recurrence_eq_lem_486 := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ g + 1)
  have linear_recurrence_eq_lem_500 := mul_nonneg hA (by linarith : (0 : ℝ) ≤ s - 2 * g - 3)
  by_contra hc
  push Not at hc
  have linear_recurrence_eq_lem_320 := mul_lt_mul_of_pos_left hc hpos
  nlinarith

end WittSubspaceNs950

theorem WittSubspaceNs950 : IsAbelianHeightsEqPred872 := by
  intro hP hN G G₁ G' hG hL hD hS g d matrix_linear_eq_lem_5466 F _ _ hr y hy
  have hP0 : ∀ S : Set (FinitePlace F), 0 ≤ primeSum S := fun S => (hP.1 F S S).1
  have h_le_hyp_4022 : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    apply Real.log_nonneg
    have h1 : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hε0 : (0 : ℝ) ≤ 1 / ((g : ℝ) + 1) := by positivity
  rcases hN F d y hy with h0 | ⟨d', y', rfl, hy', h_deriv_hyp_28, h_eq_hyp_8490, hc, hle⟩
  · rw [h0]
    exact add_nonneg (mul_nonneg (by linarith) (add_nonneg (hP0 _) h_le_hyp_4022)) (Nat.cast_nonneg _)
  obtain ⟨s, X, hs, hsG, sumDef_588, hspec, h_not_hyp_74⟩ := hD (2 * g + 3) d' F y' (by omega) hy' h_deriv_hyp_28 h_eq_hyp_8490
  set r := finrank ℚ F with h_step_hyp_22344
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F))
  have hC : G (s + r) ≤ G^[9] s := by
    have h1 : s + r ≤ G^[0 + 1] s := hG.log_le_lem_14 (x := s) (y := r) le_rfl (by simp; omega)
    exact hG.up (hG.abelian_heights_le_lem_2 h1) (by norm_num)
  unfold IsAbelianHeightsEqPred20 IsLogHeightDiscrFinrankLePred8 at hS
  rcases hS s d' X sumDef_588 F y' hy' hspec with hex | core_arithmetic_prop_lem_2620
  · exact absurd (WittSubspaceNs950.abelian_heights_prop_lem_178 hC hex) h_not_hyp_74
  rw [hc] at core_arithmetic_prop_lem_2620
  beta_reduce at core_arithmetic_prop_lem_2620
  rw [← h_step_hyp_22344] at core_arithmetic_prop_lem_2620
  set P := primeSum (IsFinPlaceAbsExistsPred y)
  set L := Real.log |(NumberField.discr F : ℝ)|
  set C : ℝ := ((G (s + r) : ℕ) : ℝ) with h_step_hyp_33144
  have h_lt_hyp_366 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have key : (1 - 2 / ((s : ℝ) + 1)) * logHeight y' ≤ P + L + r * C := by
    have := mul_le_mul_of_nonneg_left core_arithmetic_prop_lem_2620 hr0.le
    have e1 : (r : ℝ) * ((1 - 2 / ((s : ℝ) + 1)) * (logHeight y' / r)) =
        (1 - 2 / ((s : ℝ) + 1)) * logHeight y' := by field_simp
    have e2 : (r : ℝ) * (P / r + (L / r + C)) = P + L + r * C := by field_simp; ring
    rw [e1, e2] at this
    exact this
  have hh := WittSubspaceNs950.tensorLiouvilleDef_6 hs
    (add_nonneg (add_nonneg (hP0 _) h_le_hyp_4022) (mul_nonneg hr0.le h_lt_hyp_366)) key
  have log_height_abs_le_lem : 2 * r * G (s + r) + r ≤ G' g := by
    have a : 2 * g + 3 ≤ G₁^[1] g := by
      have := hL.1.2 g
      have : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      simp only [Function.iterate_one]; nlinarith
    have b : G (s + r) ≤ G₁^[2] g := by
      have : G₁ (2 * g + 3) ≤ G₁^[2] g := by
        simpa using hL.1.1 (by simpa using a)
      exact (hC.trans hsG).trans this
    have polynomial_rings_eq_lem_3886 : r ≤ G₁^[2] g :=
      hL.1.up (hL.1.core_arithmetic_le_lem_262 0 g |>.trans' (by simpa using hr)) (by norm_num)
    have two : 2 ≤ G₁^[2] g := by
      have := hL.1.witt_subspace_le_lem_236 (G₁^[1] g)
      have : G₁ (G₁^[1] g) = G₁^[2] g := by simp [Function.iterate_succ_apply']
      omega
    have m1 : 2 * r ≤ G₁^[3] g := hL.1.tensor_liouville_le_lem_8 two polynomial_rings_eq_lem_3886
    have log_sum_prod_exists_lem : 2 * r * G (s + r) ≤ G₁^[4] g := hL.1.tensor_liouville_le_lem_8 m1 (hL.1.up b (by norm_num))
    have abelian_heights_eq_lem_2914 : 2 * r * G (s + r) + r ≤ G₁^[5] g := hL.1.log_le_lem_14 log_sum_prod_exists_lem (hL.1.up polynomial_rings_eq_lem_3886 (by norm_num))
    exact hL.le abelian_heights_eq_lem_2914 (by norm_num)
  have h_le_hyp_8752 : 2 * (r : ℝ) * C + r ≤ (G' g : ℝ) := by
    rw [h_step_hyp_33144]; exact_mod_cast log_height_abs_le_lem
  have prop_fld_734 : 1 / ((g : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have h_finrank_hyp := mul_le_mul_of_nonneg_right prop_fld_734 (mul_nonneg hr0.le h_lt_hyp_366)
  have hPL : 0 ≤ P + L := add_nonneg (hP0 _) h_le_hyp_4022
  calc diffHeight y ≤ logHeight y' + r := hle
    _ ≤ (1 + 1 / ((g : ℝ) + 1)) * (P + L + r * C) + r := by linarith
    _ ≤ (1 + 1 / ((g : ℝ) + 1)) * (P + L) + (G' g : ℝ) := by nlinarith

end Arithmetic2.MilnorWood.PolynomialRingsNs966
