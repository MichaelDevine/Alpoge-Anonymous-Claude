import Proofs.CoreArithmetic.ArtinGaloisNs780AbsEqZero

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

theorem core_arithmetic_le_lem_4298 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D : Derivation K F F} {w : Valuation F Γ}
    {δ : F → F} {b : Fin 4 → F} {X : Γ} (h2 : w 2 < 1) (s : ArtinGaloisNs1284.CoreArithmeticOneNs D b) (matrix_linear_le_lem_662 : w (b 0) < w (b 1))
    (h_ne_zero_hyp_410 : w (b 0) < w (b 3)) (IsConvexMeasureExistsPred82 : ArtinGaloisNs1284.IsCoreArithmeticExistsPred4 D w δ b X) (hL : w 2 * ArtinGaloisNs1284.sumDef_20 D w b ^ 2 ≤ X) :
    w (b 1) < w (b 3) ∧ w 2 * w (b 3) ^ 4 ≤ w (b 1) ^ 4 := by
  obtain ⟨σ, hR, hz, hn⟩ := IsConvexMeasureExistsPred82
  have MatrixLinearNs996 : 0 < norm_le_lem w b := zero_lt_iff.2 (core_arithmetic_ne_zero_lem_668 w s.ne)
  have hbe : w (b 0 ^ 8 - b 1 ^ 8) = w (b 1) ^ 8 := by
    rw [← map_pow]
    exact w.map_sub_eq_of_lt_right (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ matrix_linear_le_lem_662 zero_le' (by norm_num))
  have e' : b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8 := by linear_combination -s.eq
  have hem : ArtinGaloisNs1284.IsCoreArithmeticEqPred w b = w (b 1) / norm_le_lem w b := by rw [ArtinGaloisNs1284.IsCoreArithmeticEqPred, max_eq_right matrix_linear_le_lem_662.le]
  have hnb : ArtinGaloisNs1284.absDef w b = ArtinGaloisNs1284.IsCoreArithmeticEqPred w b ^ 8 := by rw [ArtinGaloisNs1284.absDef, ArtinGaloisNs1284.artinGaloisDef_44, hbe, hem, div_pow]
  have top : ∀ {M : Γ}, w (b 1) < M → w (b 2) < M → w (b 3) < M → norm_le_lem w b < M := fun a1 a2 a3 => by
    obtain ⟨k, hk⟩ := core_arithmetic_exists_lem_402 w b
    rw [← hk]
    fin_cases k
    exacts [matrix_linear_le_lem_662.trans a1, a1, a2, a3]
  obtain ⟨rfl, MatrixLinearNs328⟩ : σ = false ∧ ArtinGaloisNs1284.IsCoreArithmeticEqPred w b < 1 := by
    cases σ
    · refine ⟨rfl, by_contra fun z => ?_⟩
      have hR' : ArtinGaloisNs1284.CombinatoricsGraphNs72 D w δ b := hR
      rw [ArtinGaloisNs1284.CombinatoricsGraphNs72, if_neg z, hnb] at hR'
      exact z ((pow_lt_one_iff_of_nonneg zero_le' (by norm_num)).1 hR'.2.1)
    · exfalso
      have hR' : ArtinGaloisNs1284.CombinatoricsGraphNs72 D w δ (core_arithmetic_prop_lem_170 b) := hR
      by_cases z : ArtinGaloisNs1284.IsCoreArithmeticEqPred w (core_arithmetic_prop_lem_170 b) < 1
      · have z' : max (w (b 2)) (w (b 3)) / norm_le_lem w (core_arithmetic_prop_lem_170 b) < 1 := z
        rw [core_arithmetic_eq_lem_22292, div_lt_one₀ MatrixLinearNs996, max_lt_iff] at z'
        have := core_arithmetic_lt_lem_572 w (h_ne_zero_hyp_410.trans z'.2) z'.2 z'.1
        rw [show b 0 ^ 8 + b 3 ^ 8 - b 2 ^ 8 = b 1 ^ 8 by linear_combination s.eq] at this
        exact (top (core_arithmetic_le_lem_1422 w this) z'.1 z'.2).false
      · rw [ArtinGaloisNs1284.CombinatoricsGraphNs72, if_neg z] at hR'
        have a1 : max (w (b 0)) (w (b 1)) / norm_le_lem w (core_arithmetic_prop_lem_170 (core_arithmetic_prop_lem_170 b)) = 1 := hR'.1
        have a2 : w (b 2 ^ 8 - b 3 ^ 8) / norm_le_lem w (core_arithmetic_prop_lem_170 b) ^ 8 < 1 := hR'.2.1
        rw [core_arithmetic_eq_lem_22292, core_arithmetic_eq_lem_22292, max_eq_right matrix_linear_le_lem_662.le] at a1
        rw [core_arithmetic_eq_lem_22292, e', hbe, ← div_pow, a1, one_pow] at a2
        exact a2.false
  replace hz : ArtinGaloisNs1284.IsCoreArithmeticLtPred20 D w δ b = X ^ 2 := hz
  replace hn : ArtinGaloisNs1284.IsCoreArithmeticLePred184 D w δ b ≤ w 2 * X := hn
  have mvpoly_poly_eq_lem_1986 : w (b 1) < norm_le_lem w b := by rwa [hem, div_lt_one₀ MatrixLinearNs996] at MatrixLinearNs328
  have IsMatrixIffPred2 : max (w (b 2)) (w (b 3)) = norm_le_lem w b := le_antisymm (max_le (core_arithmetic_le_lem_2832 _ _ _) (core_arithmetic_le_lem_2832 _ _ _))
    (le_of_not_gt fun z => (top mvpoly_poly_eq_lem_1986 ((le_max_left _ _).trans_lt z) ((le_max_right _ _).trans_lt z)).false)
  obtain ⟨polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := core_arithmetic_eq_lem_1498 w MatrixLinearNs996.ne' IsMatrixIffPred2 (by rw [e', hbe]; exact pow_lt_pow_left₀ mvpoly_poly_eq_lem_1986 zero_le' (by norm_num))
  have M0 : 0 < ArtinGaloisNs1284.IsCoreArithmeticEqPred w b := by
    rw [hem]; exact zero_lt_iff.2 (div_ne_zero (w.ne_zero_iff.2 (s.ne 1)) MatrixLinearNs996.ne')
  have PolynomialRingsNs1206 : 0 < tensor_liouville_eq_lem D w b := zero_lt_iff.2 (core_arithmetic_ne_zero_lem_550 w s)
  have mvpoly_poly_submodule_exists_lem_6 : ArtinGaloisNs1284.sumDef_20 D w b = tensor_liouville_eq_lem D w b / ArtinGaloisNs1284.IsCoreArithmeticEqPred w b := by
    rw [ArtinGaloisNs1284.sumDef_20, matrix_linear_eq_of_mvpoly_poly_lem_4, IsMatrixIffPred2, max_eq_right matrix_linear_le_lem_662.le, min_eq_left mvpoly_poly_eq_lem_1986.le, hem]
  have h23 : w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) / norm_le_lem w b ^ 2 ≤ ArtinGaloisNs1284.IsCoreArithmeticEqPred w b ^ 7 * tensor_liouville_eq_lem D w b := by
    have l : ∀ i, w (b i) ≤ w (b 1) → w (b i ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b i 3) ≤
        w (b 1) ^ 7 * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2) := fun i h => by
      rw [map_mul, map_pow]
      exact mul_le_mul' (pow_le_pow_left' h 7)
        (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) (Finset.mem_univ (i, 3)))
    have := w.map_sub_le (l 0 matrix_linear_le_lem_662.le) (l 1 le_rfl)
    rw [← matrix_linear_eq_lem_9622 D b s.eq, map_mul, map_pow, polynomial_rings_eq_lem_4406, ← le_div_iff₀' (pow_pos MatrixLinearNs996 7)] at this
    rw [hem, tensor_liouville_eq_lem, div_pow, ← mul_div_assoc, div_mul_eq_mul_div, div_eq_mul_inv _ (norm_le_lem w b ^ 2),
      div_eq_mul_inv _ (norm_le_lem w b ^ 2)]
    exact mul_le_mul' this le_rfl
  have hnn : CoreArithmeticNs2070.polynomial_rings_eq_lem_2 D w b = max (ArtinGaloisNs1284.suppCoeffSumDef_2 D w b) (w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) / norm_le_lem w b ^ 2) := by
    rw [CoreArithmeticNs2070.polynomial_rings_eq_lem_2, ArtinGaloisNs1284.suppCoeffSumDef_2, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, max_mul]
  have p0 := matrix_linear_eq_lem_9150 K F D w δ b X h2 s MatrixLinearNs328
  have complexAnalyticDef_66 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  rw [ArtinGaloisNs1284.IsCoreArithmeticLePred184, hz] at hn
  rw [ArtinGaloisNs1284.IsCoreArithmeticLtPred20, ArtinGaloisNs1284.coreArithmeticDef, hnb, if_neg (lt_irrefl _), max_eq_left zero_le',
    max_eq_left (mul_le_of_le_one_left' complexAnalyticDef_66)] at hz
  rw [mvpoly_poly_submodule_exists_lem_6] at hL
  rw [polynomial_rings_eq_lem_3516, ← le_div_iff₀ (pow_pos MatrixLinearNs996 4), ← div_pow, ← hem]
  refine ⟨mvpoly_poly_eq_lem_1986, ?_⟩
  generalize ArtinGaloisNs1284.IsCoreArithmeticEqPred w b = M at *
  generalize tensor_liouville_eq_lem D w b = E at *
  have q0 : 0 < (M * E) ^ 2 := pow_pos (mul_pos M0 PolynomialRingsNs1206) 2
  rw [show E ^ 4 * (M ^ 8) ^ 2 / (M ^ 4 * M ^ 8) = ((M * E) ^ 2) ^ 2 by
    rw [div_eq_iff (mul_pos (pow_pos M0 4) (pow_pos M0 8)).ne']
    simp only [← pow_mul, mul_pow, ← pow_add]
    rw [mul_comm (M ^ _) (E ^ _), mul_assoc, ← pow_add]] at hz
  have sq : ∀ {x y : Γ}, x ^ 2 ≤ y ^ 2 ↔ x ≤ y := pow_le_pow_iff_left₀ zero_le' zero_le' two_ne_zero
  have c1 := sq.1 ((le_max_right _ _).trans hz.le)
  have matrix_linear_eq_lem_12938 := sq.1 ((le_max_left _ _).trans hz.le)
  rw [if_neg fun z => (c1.trans (sq.1 z)).not_gt (mul_lt_of_lt_one_left q0 h2)] at hn
  rw [hnn, max_mul, max_le_iff] at matrix_linear_eq_lem_12938
  have combinatoricsGraphDef_634 := (p0 c1 matrix_linear_eq_lem_12938.1 (hn.trans_lt (mul_lt_of_lt_one_left (q0.trans_le c1) h2))).2
  have combinatoricsGraphDef_290 : w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) / norm_le_lem w b ^ 2 * E < X := ((mul_le_mul' h23 le_rfl).trans_lt (by
    rw [show M ^ 7 * E * E = M ^ 5 * (M * E) ^ 2 by
      rw [mul_pow, ← mul_assoc, ← pow_add, mul_assoc, ← pow_two]]
    exact mul_lt_of_lt_one_left q0 (pow_lt_one₀ zero_le' MatrixLinearNs328 (by norm_num)))).trans_le c1
  have polynomial_rings_prop_lem_1164 : X ≤ (M * E) ^ 2 := by
    rcases le_max_iff.1 hz.ge with z | z
    · rw [sq, hnn, max_mul] at z; exact (z.not_gt (max_lt combinatoricsGraphDef_634 combinatoricsGraphDef_290)).elim
    · exact sq.1 z
  have matrix_linear_prop_lem_1382 := hL.trans polynomial_rings_prop_lem_1164
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos M0 2), mul_pow, mul_right_comm, ← pow_add] at matrix_linear_prop_lem_1382
  exact le_of_mul_le_mul_right matrix_linear_prop_lem_1382 (pow_pos PolynomialRingsNs1206 2)

end Arithmetic2.ArtinGaloisNs780
