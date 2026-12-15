import Proofs.CoreArithmetic.CoreArithmeticNs2932PolynomialRingsEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs736.CoreArithmeticNs2932
open PureShimura PureShimura.PolynomialRingsNs280 Matrix Complex Metric K Function
open CombinatoricsGraphNs1064 (matrixMatrixDef_4 IsAbsPropPred2)
open H (matrix_linear_eq_lem_120)
variable {F : ℕ → ℕ} {S : WittSubspaceNs1120} (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (coreArithmeticDef_1672 : CombinatoricsGraphNs1064.IsAnalyticCompactExpExistsPred) (g : PolynomialRingsNs712 F)

theorem norm_le_lem_868 {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {i} (h : {i} ∈ C.𝒯 3) (y) : ‖C.θ 3 y i‖ ≤ core_arithmetic_exists_lem_920 C y * ‖C.θ 3 y‖ := by
  have := Finset.single_le_sum (f := fun T => ∏ i ∈ T, ‖C.θ 3 y i‖ / ‖C.θ 3 y‖) (fun T _ => by positivity) h
  rw [Finset.prod_singleton] at this
  rcases (norm_nonneg (C.θ 3 y)).eq_or_lt with e | e
  · exact (norm_le_pi_norm _ i).trans_eq (by rw [← e, mul_zero])
  · exact (div_le_iff₀ e).1 this
include artinGaloisDef_260 cn coreArithmeticDef_1672 g

theorem up (complexAnalyticDef_134 : CombinatoricsGraphNs1064.IsArtinGaloisEqPred1510) (p1 : Z.complexAnalyticDef_18) (nm : ExplicitInequalities F S) (matrix_linear_eq_lem_2250 : MatrixLinearNs698 F) (cN : MatrixLinearNs826 F) (nu : IsDetNormEqPred F S) : TensorLiouvilleNs96 (IsCombinatoricsGraphLePred60 F) S := fun D R b s l y hy => by
  obtain ⟨γ, i, a, matrix_deriv_coeff_eq_lem, q⟩ := matrix_linear_eq_lem_2250.at g s 0 1 (by omega) y hy
  have n := cN.at g s 1 2 (by omega) a matrix_deriv_coeff_eq_lem
  obtain ⟨r1, ⟨k, linear_recurrence_eq_lem_486, -, linear_recurrence_eq_lem_476, polynomial_rings_iff_lem_218, -⟩, one, -⟩ := nm.nm D 3 R s ⟨three_pos, dvd_rfl, polynomial_rings_eq_lem_2 g s 0⟩
  have u : IsNormLePred50 (F^[2] R) (S.C D) := nu.at g s 0 2
  generalize S.C D = C at *
  have hb := (C.base 3 three_pos dvd_rfl).1
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g s.1) k 1 := ⟨linear_recurrence_eq_lem_486⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g s.1) (C.r 3) 1 := ⟨r1⟩
  refine ⟨γ, i, a, artin_galois_exists_lem_44 matrix_deriv_coeff_eq_lem (artin_galois_le_lem_1132 g l), q, (Z.PolynomialRingsNs1000.combinatorics_graph_eq_lem_78 hb hy i).ge.trans ?_⟩
  generalize arithmeticAction γ y = y at q ⊢
  obtain ⟨t, t0, x, hx, tr⟩ := q
  have im : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
  obtain ⟨E, hE⟩ := p1 D _ _ _ k hb polynomial_rings_iff_lem_218 1
  have core_arithmetic_le_lem_1694 := (n.ht x hx t t0 _ tr).1
  have p := @norm_le_lem_444 (F^[2] R) _ _ y
  have key : ∀ T ∈ C.𝒯 3, ∏ i ∈ T, ‖C.θ 3 y i‖ / ‖C.θ 3 y‖ ≤ (F^[12] R : ℕ) * Real.exp (-‖t‖) * mvpoly_poly_coeff_ne_zero_lem (F^[7] R) t := fun T hT => by
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (one T hT)
    obtain ⟨Θ, d, IsMvpolyPolyCardExistsPred10, e⟩ := tensorLiouvilleDef_130 artinGaloisDef_260 cn coreArithmeticDef_1672 n (polynomial_rings_eq_lem_2 g s 2) (polynomial_rings_eq_lem_2 g s 6) hx (polynomial_rings_iff_lem_218 i) fun y v =>
      (norm_le_pi_norm _ i).trans ((u y v.1).1.trans (artin_galois_le_lem_3524 v.2 (polynomial_rings_eq_lem_2 g s 9)))
    have w : ((F^[9] R : ℕ) : ℝ) * (F^[6] R : ℕ) ^ k ≤ (F^[12] R : ℕ) := by exact_mod_cast polynomial_rings_eq_lem_2 g s 12
    have z := complexAnalyticDef_134 D k _ linear_recurrence_eq_lem_476 (show CombinatoricsGraphNs1064.AbelianHeightsNs314 D k (C.θ 3 · i) from ⟨E ^ 2, fun y v => by
      obtain ⟨γ, -, a⟩ := hE y v
      have a1 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_lem_868 hT y) 2
      have a0 : 0 ≤ matrixMatrixDef_4 D y := norm_nonneg _
      have a2 := pow_nonneg a0 k
      have a3 : 0 ≤ core_arithmetic_exists_lem_920 C y := Finset.sum_nonneg fun _ _ => by positivity
      have polynomial_rings_le_lem_1128 : 0 ≤ ‖C.θ 3 y‖ ^ 2 * matrixMatrixDef_4 D y ^ k := by positivity
      refine (mul_le_mul_of_nonneg_right a1 a2).trans (le_trans ?_ (pow_le_pow_left₀ (by positivity) a 2))
      rw [mul_pow, mul_assoc, mul_pow, pow_one]
      have polynomial_rings_le_lem_1056 := le_mul_of_one_le_left (add_nonneg zero_le_one polynomial_rings_le_lem_1128) (le_add_of_nonneg_right (norm_nonneg (arithmeticAction γ y)) : (1 : ℝ) ≤ _)
      exact mul_le_mul_of_nonneg_left (((le_add_of_nonneg_left zero_le_one).trans polynomial_rings_le_lem_1056).trans
        (le_self_pow₀ ((le_add_of_nonneg_right polynomial_rings_le_lem_1128).trans polynomial_rings_le_lem_1056) two_ne_zero)) (sq_nonneg _)⟩)
    have m := exp_mem_lem_12 (b := F^[2] R) im
    have r : (1 : ℝ) < 1 + 1 / (F^[2] R : ℕ) := lt_add_of_pos_right _ (one_div_pos.2 (Nat.cast_pos.2 (polynomial_rings_eq_lem_2 g s 2 : 1 ≤ _)))
    have A := exp_norm_le_lem_18 t0 ((IsMvpolyPolyCardExistsPred10 _ m).1.trans w) fun j => by
      have v : ‖matrixLinearDef_906 (fun j => I * t j) j‖ ≤ Real.exp (-t j) := (exp_norm_le_lem_44 _ j).trans_le (Real.exp_le_exp.2 (by
        rw [I_mul_im, ofReal_re]; nlinarith [t0 j, Real.pi_gt_three]))
      have z0 := (IsMvpolyPolyCardExistsPred10 _ (ArtinGaloisNs78.matrix_eq_lem_724 m j (mem_closedBall_self (zero_le_one.trans r.le)))).2 z ⟨j, update_self ..⟩
      have := dist_le_div_mul_dist_of_mapsTo_ball ((ArtinGaloisNs78.diff_on_diff_eq_lem_22 d m j).mono ball_subset_closedBall) (R₂ := (F^[12] R : ℕ)) (fun w' v' => by
        beta_reduce; rw [z0, mem_closedBall_zero_iff]; exact (IsMvpolyPolyCardExistsPred10 _ (ArtinGaloisNs78.matrix_eq_lem_724 m j (ball_subset_closedBall v'))).1.trans w)
        (mem_ball_zero_iff.2 ((v.trans (Real.exp_le_one_iff.2 (neg_nonpos.2 (t0 j)))).trans_lt r))
      beta_reduce at this
      rw [z0, update_eq_self, dist_zero_right, dist_zero_right] at this
      exact this.trans (mul_le_mul (div_le_self (Nat.cast_nonneg _) r.le) v (norm_nonneg _) (Nat.cast_nonneg _))
    have B := (pow_le_pow_left₀ (norm_nonneg _) ((matrixDetDef_42 n hx im).1.trans (norm_le_lem_1142 (exp_norm_le_lem_120 t))) k).trans (norm_le_lem_62 (polynomial_rings_eq_lem_2 g s 4))
    rw [Finset.prod_singleton, div_eq_mul_inv, e _ _ im tr, mul_assoc]
    exact mul_le_mul A ((mul_le_mul B (((one_div _).ge.trans (div_le_of_le_mul₀ (norm_nonneg _) p.le (u y tr.1).2)).trans
      (core_arithmetic_le_of_norm_lem_10 (core_arithmetic_le_lem_1694.trans (norm_le_lem_900 (polynomial_rings_eq_lem_2 g s 2))) (polynomial_rings_eq_lem_2 g s 6))) (by positivity) norm_le_lem_444.le).trans (artin_galois_eq_lem_318 (polynomial_rings_eq_lem_2 g s 7))) (by positivity) (by positivity)
  have c : (C.𝒯 3).card ≤ 2 ^ C.r 3 := (Finset.card_le_univ _).trans_eq (by simp)
  have mvpoly_poly_eq_lem_1986 : ((2 * F^[2] R : ℕ) : ℝ) ≤ b := Nat.cast_le.2 ((polynomial_rings_eq_lem_2 g s 3).trans (artin_galois_le_lem_1132 g l))
  have matrix_linear_eq_lem_4104 : (0 : ℝ) < b := Nat.cast_pos.2 ((polynomial_rings_eq_lem_2 g s 0 : 1 ≤ _).trans (artin_galois_le_lem_1132 g l))
  have v : ‖y‖ / b ≤ (1 + ‖t‖) / 2 := by
    rw [div_le_iff₀ matrix_linear_eq_lem_4104]
    push_cast at mvpoly_poly_eq_lem_1986
    nlinarith [norm_nonneg t]
  calc _ ≤ _ := Finset.sum_le_card_nsmul _ _ _ key
    _ ≤ (2 ^ C.r 3 : ℕ) * ((F^[12] R : ℕ) * Real.exp (-‖t‖) * (((2 * F^[7] R * F^[7] R) ^ F^[7] R : ℕ) * Real.exp ((1 + ‖t‖) / 2))) := by
      have := @norm_le_lem_444 (F^[7] R) _ _ t
      rw [nsmul_eq_mul]
      exact mul_le_mul (Nat.cast_le.2 c) (mul_le_mul_of_nonneg_left (exp_norm_le_lem_16 (polynomial_rings_eq_lem_2 g s 7)) (by positivity)) (by positivity) (by positivity)
    _ = (2 ^ C.r 3 * F^[12] R * (2 * F^[7] R * F^[7] R) ^ F^[7] R : ℕ) * Real.exp 1 * Real.exp (-((1 + ‖t‖) / 2)) := by
      rw [mul_assoc _ (Real.exp 1), ← Real.exp_add, show 1 + -((1 + ‖t‖) / 2) = -‖t‖ + (1 + ‖t‖) / 2 by ring, Real.exp_add,
        Nat.cast_mul, Nat.cast_mul]
      ring
    _ ≤ _ := mul_le_mul ((mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le (Nat.cast_nonneg _)).trans
      (by norm_cast; exact (polynomial_rings_eq_lem_2 g s 15).trans (artin_galois_le_lem_1132 g l))) (Real.exp_le_exp.2 (neg_le_neg v)) (by positivity) matrix_linear_eq_lem_4104.le

end PureShimuraBounds.PolynomialRingsNs736.CoreArithmeticNs2932
