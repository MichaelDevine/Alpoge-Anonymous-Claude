module
public import Proofs.PolynomialRings.RothPolynomialRings418
public import Proofs.PolynomialRings.RothPolynomialRingsNe

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
open MvPolynomial

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_46 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : WittSubspaceNs82 d F) : 1 ≤ PolynomialRingsNs2010 F := by
  have hF0 : F ≠ 0 := by
    rintro rfl
    have h := hF.2
    rw [map_zero] at h
    exact not_squarefree_zero h
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hF0)
  have h0 : F.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
  have h1 : (1 : ℝ) ≤ |(F.coeff m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h0
  exact h1.trans (Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hm)

theorem polynomial_rings_eq_lem_2218 : IsMvpolyPolyNeZeroPred34 := by
  intro n d C κ β _ hPos F hF x y hxy coeff_ne_zero_of_val_lem h_finrank_le_hyp_52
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
  have h_step_hyp_57816 : 1 ≤ PolynomialRingsNs2010 F := polynomial_rings_ne_zero_of_mvpoly_poly_lem_46 hF
  have h_lt_hyp_752 : 0 < PolynomialRingsNs2010 (mvpolyPolyMatrixDef_76 (-(j : ℤ)) 1 1 0 G) :=
    lt_of_lt_of_le one_pos (polynomial_rings_ne_zero_of_mvpoly_poly_lem_46 hF')
  have h_le_hyp_8476 : 0 ≤ PolynomialRingsNs2010 G := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h_le_hyp_10150 : PolynomialRingsNs2010 (mvpolyPolyMatrixDef_76 (-(j : ℤ)) 1 1 0 G) ≤ ((d : ℝ) + 2) ^ d * PolynomialRingsNs2010 F := by
    have hmax : max (|-(j : ℤ)| + |1|) (|1| + |0|) ≤ (d : ℤ) + 2 := by
      apply max_le <;> simp <;> omega
    have h_le_hyp_11478 : (0 : ℤ) ≤ max (|-(j : ℤ)| + |1|) (|1| + |0|) := le_max_of_le_right (by positivity)
    have h2 : ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) ≤ (d : ℝ) + 2 := by exact_mod_cast hmax
    have h3 : (0 : ℝ) ≤ ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) := by exact_mod_cast h_le_hyp_11478
    calc PolynomialRingsNs2010 (mvpolyPolyMatrixDef_76 (-(j : ℤ)) 1 1 0 G)
        ≤ ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) ^ d * PolynomialRingsNs2010 G := abs_le_of_mvpoly_poly_lem_2 _ _ _ _ hG.1
      _ ≤ ((d : ℝ) + 2) ^ d * PolynomialRingsNs2010 F :=
        mul_le_mul (pow_le_pow_left₀ h3 h2 d) h_eq_hyp_4060 h_le_hyp_8476 (by positivity)
  have h_step_hyp_10890 : mvpolyPolyAbsDef_56 x y = (v : ℝ) := by
    simp only [mvpolyPolyAbsDef_56, core_arithmetic_eq_lem_15176, Int.cast_max, Int.cast_abs]
  have h_coeff_eq_hyp_48 : ((polynomialRingsDef_1066 C d : ℕ) : ℝ) = ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 := by
    unfold polynomialRingsDef_1066
    push_cast
    ring
  rw [h_coeff_eq_hyp_48, h_step_hyp_10890] at h_finrank_le_hyp_52
  rw [h_step_hyp_10890]
  have h_step_hyp_28538 : (v : ℝ) ≤ ((u + (j : ℤ) * v : ℤ) : ℝ) := by exact_mod_cast hw
  have artin_galois_exists_of_submodule_matrix_lem : min (v : ℝ) ((u + (j : ℤ) * v : ℤ) : ℝ) = v := min_eq_left h_step_hyp_28538
  have hC : (C : ℝ) * (1 + Real.log (PolynomialRingsNs2010 (mvpolyPolyMatrixDef_76 (-(j : ℤ)) 1 1 0 G))) ≤
      Real.log (min (v : ℝ) ((u + (j : ℤ) * v : ℤ) : ℝ)) := by
    rw [artin_galois_exists_of_submodule_matrix_lem]
    exact log_le_lem_470 h_step_hyp_57816 h_lt_hyp_752 h_le_hyp_10150 h_finrank_le_hyp_52
  have key := hPos (mvpolyPolyMatrixDef_76 (-(j : ℤ)) 1 1 0 G) hF' h_step_hyp_48100 v (u + j * v) abs_sum_le_lem_246 (by linarith) h_coprime_hyp_24
    (by nlinarith) hw' (by rw [zmodDef_48]; exact coeff_ne_zero_of_val_lem) hC
  rw [artin_galois_exists_of_submodule_matrix_lem, zmodDef_48] at key
  exact key

end Arithmetic2.Roth
