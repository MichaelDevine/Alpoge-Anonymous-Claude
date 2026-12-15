import Proofs.PolynomialRings.RothTheoremMvpolyPolyMatrix
import Proofs.PolynomialRings.RothTheoremMvpolyPolySupp

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic2 Arithmetic2.Roth MvPolynomial

private theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_82 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : WittSubspaceNs82 d F) : F
    ≠ 0 := by
  rintro rfl
  have h := hF.2
  rw [map_zero] at h
  exact not_squarefree_zero h

private theorem mvpoly_poly_ne_zero_lem_76 (Φ : MvPolynomial (Fin 2) ℤ) : 0 ≤ PolynomialRingsNs2010 Φ :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem polynomial_rings_le_of_mvpoly_poly_lem_86 {Φ : MvPolynomial (Fin 2) ℤ} (hΦ : Φ ≠ 0) : 1 ≤ PolynomialRingsNs2010 Φ := by
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hΦ)
  have h0 : Φ.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
  have h1 : (1 : ℝ) ≤ |(Φ.coeff m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h0
  exact h1.trans (Finset.single_le_sum (f := fun m => |(Φ.coeff m : ℝ)|) (fun _ _ => abs_nonneg _)
      hm)

private theorem mvpoly_poly_coprime_exists_lem_2 (x : ℤ) : ∃ s : ℤ, |s| = 1 ∧ s * |x| = x := by
  rcases le_total 0 x with h | h
  · exact ⟨1, by simp, by rw [abs_of_nonneg h, one_mul]⟩
  · exact ⟨-1, by simp, by rw [abs_of_nonpos h]; ring⟩

theorem mvpoly_poly_coprime_exists_lem {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : WittSubspaceNs82 d F) {x y : ℤ}
    (hxy : IsCoprime x y) :
    ∃ (G : MvPolynomial (Fin 2) ℤ) (u v : ℤ), WittSubspaceNs82 d G ∧ PolynomialRingsNs2010 G ≤ PolynomialRingsNs2010 F ∧ 0 ≤ u ∧ u ≤ v ∧
      v = max |x| |y| ∧ IsCoprime u v ∧ polynomial_rings_eq_of_mvpoly_poly_lem_288 G u v = polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y := by
  obtain ⟨s, hs, hsx⟩ := mvpoly_poly_coprime_exists_lem_2 x
  obtain ⟨r, hr, h_step_hyp_59334⟩ := mvpoly_poly_coprime_exists_lem_2 y
  have diff_det_eq_of_matrix_lem_6 : s * r = 1 ∨ s * r = -1 := by
    have h : |s * r| = 1 := by rw [abs_mul, hs, hr, one_mul]
    exact (abs_eq zero_le_one).mp h
  obtain ⟨a, b, hab⟩ := hxy
  rcases le_total |x| |y| with h | h
  · refine ⟨mvpolyPolyMatrixDef_76 s 0 0 r F, |x|, |y|, polynomial_rings_prop_of_mvpoly_poly_lem_478 ?_ hF, ?_, abs_nonneg x, h,
      (max_eq_right h).symm, ⟨a * s, b * r, by linear_combination hab + a * hsx + b * h_step_hyp_59334⟩, ?_⟩
    · rcases diff_det_eq_of_matrix_lem_6 with h1 | h1
      · left; linear_combination h1
      · right; linear_combination h1
    · simpa [hs, hr] using abs_le_of_mvpoly_poly_lem_2 s 0 0 r hF.1
    · rw [polynomial_rings_eq_of_mvpoly_poly_lem_450]
      simp only [zero_mul, add_zero, zero_add, hsx, h_step_hyp_59334]
  · refine ⟨mvpolyPolyMatrixDef_76 0 s r 0 F, |y|, |x|, polynomial_rings_prop_of_mvpoly_poly_lem_478 ?_ hF, ?_, abs_nonneg y, h,
      (max_eq_left h).symm, ⟨b * r, a * s, by linear_combination hab + a * hsx + b * h_step_hyp_59334⟩, ?_⟩
    · rcases diff_det_eq_of_matrix_lem_6 with h1 | h1
      · right; linear_combination -h1
      · left; linear_combination -h1
    · simpa [hs, hr] using abs_le_of_mvpoly_poly_lem_2 0 s r 0 hF.1
    · rw [polynomial_rings_eq_of_mvpoly_poly_lem_450]
      simp only [zero_mul, add_zero, zero_add, hsx, h_step_hyp_59334]

theorem log_le_lem_470 {d C : ℕ} {L L' H : ℝ} (hL : 1 ≤ L) (hL' : 0 < L') (hle : L' ≤ ((d : ℝ) +
    2) ^ d * L)
    (hH : ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) ≤ H) : (C : ℝ) * (1 + Real.log L') ≤
        H := by
  have diff_on_diff_exists_lem_8 : Real.log L' ≤ d * Real.log ((d : ℝ) + 2) + Real.log L := by
    have h := Real.log_le_log hL' hle
    rwa [Real.log_mul (by positivity) (by linarith : (0 : ℝ) < L).ne', Real.log_pow] at h
  have hlg : Real.log ((d : ℝ) + 2) ≤ (d : ℝ) + 1 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 2)
    linarith
  have hℓ : 0 ≤ Real.log L := Real.log_nonneg hL
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdl : (d : ℝ) * Real.log ((d : ℝ) + 2) ≤ d * ((d : ℝ) + 1) := mul_le_mul_of_nonneg_left hlg
      core_arithmetic_exists_lem_828
  have hq : 0 ≤ (((d : ℝ) + 2) ^ 2 - 1) * Real.log L := mul_nonneg (by nlinarith) hℓ
  have hX : 1 + Real.log L' ≤ ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) := by nlinarith
  have h_step_hyp_61424 : 0 ≤ ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) := by positivity
  have val_fld_5594 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  calc (C : ℝ) * (1 + Real.log L') ≤ (C : ℝ) * (((d : ℝ) + 2) ^ 2 * (1 + Real.log L)) :=
        mul_le_mul_of_nonneg_left hX val_fld_5594
    _ ≤ ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) := by nlinarith
    _ ≤ H := hH

theorem polynomial_rings_eq_lem_7126 : IsMvpolyPolyNeZeroPred14 := by
  intro d C κ _ hPos F hF
  unfold IsSumEventuallyPred2
  intro x y hxy coeff_ne_zero_of_val_lem h_finrank_le_hyp_52
  obtain ⟨G, u, v, hG, h_eq_hyp_4060, hu, huv, core_arithmetic_eq_lem_15176, hcop, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := mvpoly_poly_coprime_exists_lem hF hxy
  obtain ⟨j, hj1, h_lt_hyp_170, hj⟩ := polynomial_rings_ne_zero_of_mvpoly_poly_lem_6 hG
  have hF' : WittSubspaceNs82 d (mvpolyPolyMatrixDef_76 (-(j : ℤ)) 1 1 0 G) := polynomial_rings_prop_of_mvpoly_poly_lem_478 (Or.inr (by ring)) hG
  have h_step_hyp_48100 : polynomial_rings_eq_of_mvpoly_poly_lem_288 (mvpolyPolyMatrixDef_76 (-(j : ℤ)) 1 1 0 G) 1 0 ≠ 0 := by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_450]
    simpa using hj
  have hxv : |x| ≤ v := core_arithmetic_eq_lem_15176 ▸ le_max_left _ _
  have hyv : |y| ≤ v := core_arithmetic_eq_lem_15176 ▸ le_max_right _ _
  have abs_sum_le_lem_246 : 0 < v := by
    rcases lt_or_ge 0 v with h0 | h0
    · exact h0
    exfalso
    have hx0 : x = 0 := abs_nonpos_iff.mp (hxv.trans h0)
    have hy0 : y = 0 := abs_nonpos_iff.mp (hyv.trans h0)
    subst hx0 hy0
    exact not_isCoprime_zero_zero hxy
  have h_lt_hyp_1314 : (1 : ℤ) ≤ j := by exact_mod_cast hj1
  have h_le_hyp_14872 : (j : ℤ) ≤ d + 1 := by exact_mod_cast h_lt_hyp_170
  have core_arithmetic_exists_lem_828 : (0 : ℤ) ≤ d := Nat.cast_nonneg d
  have hw : v ≤ u + j * v := by nlinarith
  have hw' : u + j * v ≤ (d + 2) * v := by nlinarith
  have h_coprime_hyp_24 : IsCoprime v (u + j * v) := by
    obtain ⟨a, b, hab⟩ := hcop
    exact ⟨b - a * j, a, by linear_combination hab⟩
  have zmodDef_48 : polynomial_rings_eq_of_mvpoly_poly_lem_288 (mvpolyPolyMatrixDef_76 (-(j : ℤ)) 1 1 0 G) v (u + j * v) = polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y := by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_450, ← matrix_linear_eq_of_mvpoly_poly_lem_12]
    congr 1 <;> ring
  have h_step_hyp_57816 : 1 ≤ PolynomialRingsNs2010 F := polynomial_rings_le_of_mvpoly_poly_lem_86 (polynomial_rings_ne_zero_of_mvpoly_poly_lem_82 hF)
  have h_lt_hyp_752 : 0 < PolynomialRingsNs2010 (mvpolyPolyMatrixDef_76 (-(j : ℤ)) 1 1 0 G) :=
    lt_of_lt_of_le one_pos (polynomial_rings_le_of_mvpoly_poly_lem_86 (polynomial_rings_ne_zero_of_mvpoly_poly_lem_82 hF'))
  have h_le_hyp_10150 : PolynomialRingsNs2010 (mvpolyPolyMatrixDef_76 (-(j : ℤ)) 1 1 0 G) ≤ ((d : ℝ) + 2) ^ d * PolynomialRingsNs2010 F := by
    have hmax : max (|-(j : ℤ)| + |1|) (|1| + |0|) ≤ (d : ℤ) + 2 := by
      apply max_le <;> simp <;> omega
    have h_le_hyp_11478 : (0 : ℤ) ≤ max (|-(j : ℤ)| + |1|) (|1| + |0|) := le_max_of_le_right (by positivity)
    have h2 : ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) ≤ (d : ℝ) + 2 := by exact_mod_cast hmax
    have h3 : (0 : ℝ) ≤ ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) := by exact_mod_cast h_le_hyp_11478
    calc PolynomialRingsNs2010 (mvpolyPolyMatrixDef_76 (-(j : ℤ)) 1 1 0 G)
        ≤ ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) ^ d * PolynomialRingsNs2010 G := abs_le_of_mvpoly_poly_lem_2 _ _ _ _ hG.1
      _ ≤ ((d : ℝ) + 2) ^ d * PolynomialRingsNs2010 F :=
        mul_le_mul (pow_le_pow_left₀ h3 h2 d) h_eq_hyp_4060 (mvpoly_poly_ne_zero_lem_76 G) (by positivity)
  have h_step_hyp_10890 : mvpolyPolyAbsDef_56 x y = (v : ℝ) := by
    simp only [mvpolyPolyAbsDef_56, core_arithmetic_eq_lem_15176, Int.cast_max, Int.cast_abs]
  have h_coeff_eq_hyp_48 : ((polynomialRingsDef_1066 C d : ℕ) : ℝ) = ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 := by
    unfold polynomialRingsDef_1066
    push_cast
    ring
  rw [h_coeff_eq_hyp_48, h_step_hyp_10890] at h_finrank_le_hyp_52
  have h_step_hyp_28538 : (v : ℝ) ≤ ((u + (j : ℤ) * v : ℤ) : ℝ) := by exact_mod_cast hw
  have artin_galois_exists_of_submodule_matrix_lem : min (v : ℝ) ((u + (j : ℤ) * v : ℤ) : ℝ) = v := min_eq_left h_step_hyp_28538
  have hC : (C : ℝ) * (1 + Real.log (PolynomialRingsNs2010 (mvpolyPolyMatrixDef_76 (-(j : ℤ)) 1 1 0 G))) ≤
      Real.log (min (v : ℝ) ((u + (j : ℤ) * v : ℤ) : ℝ)) := by
    rw [artin_galois_exists_of_submodule_matrix_lem]
    exact log_le_lem_470 h_step_hyp_57816 h_lt_hyp_752 h_le_hyp_10150 h_finrank_le_hyp_52
  have hpos := hPos (mvpolyPolyMatrixDef_76 (-(j : ℤ)) 1 1 0 G) hF' h_step_hyp_48100
  unfold IsLogCoprimeAbsNeZeroPred at hpos
  have key := hpos v (u + j * v) abs_sum_le_lem_246 (by linarith) h_coprime_hyp_24 (by nlinarith) hw' (by rw [zmodDef_48]; exact
      coeff_ne_zero_of_val_lem)
    hC
  simp only [artin_galois_exists_of_submodule_matrix_lem, zmodDef_48] at key
  rw [sub_zero, h_step_hyp_10890]
  exact key

end ExplicitBounds.RothTheorem
