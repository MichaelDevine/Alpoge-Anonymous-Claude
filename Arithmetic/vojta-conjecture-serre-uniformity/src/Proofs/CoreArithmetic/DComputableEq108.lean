import Proofs.CoreArithmetic.DCoreArithmeticEqPart8
import Proofs.CoreArithmetic.Arithmetic2CalculusMvpolyPolyDeriv

namespace Arithmetic2.D

section
variable {α : Type} [Primcodable α] {f g : α → ℕ}

private theorem computable_eq_lem_108 (hf : Computable f) (hg : Computable g) : Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem computable_abs_eq_lem_10 : Primrec Nat.factorial :=
  (Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.factorial_succ, ← ih]

private theorem computable_eq_lem_406 (hf : Computable f) : Computable fun a => (f a).factorial :=
  computable_abs_eq_lem_10.to_comp.comp hf
end

private theorem computable_eq_lem_34 : Computable fun q : ℕ × ℕ × ℕ => q.1 := Computable.fst
private theorem coreArithmeticDef_78 : Computable fun q : ℕ × ℕ × ℕ => q.2.1 := Computable.fst.comp Computable.snd
private theorem mvpoly_poly_coeff_ne_zero_lem_2 : Computable fun q : ℕ × ℕ × ℕ => q.2.2 := Computable.snd.comp Computable.snd

private theorem computable_eq_lem_1108 : Computable fun q : ℕ × ℕ × ℕ => polynomial_rings_ne_zero_lem_12 q.1 q.2.1 := by
  unfold polynomial_rings_ne_zero_lem_12 MatrixLinearNs1090
  exact mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 8) computable_eq_lem_34) (computable_eq_lem coreArithmeticDef_78 (computable_eq_lem_58 2))) (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 computable_eq_lem_34 coreArithmeticDef_78) (computable_eq_lem_58 2)))
    (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) computable_eq_lem_34) (computable_eq_lem_108 coreArithmeticDef_78 (computable_eq_lem_58 1)))

private theorem computable_eq_lem_610 : Computable fun q : ℕ × ℕ × ℕ => combinatoricsGraphDef_424 q.1 q.2.1 q.2.2 := by
  unfold combinatoricsGraphDef_424
  exact mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_406 coreArithmeticDef_78) (computable_eq_lem (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 coreArithmeticDef_78 (computable_eq_lem_58 1)) (mvpoly_poly_deriv_exists_lem_52 coreArithmeticDef_78 (computable_eq_lem_58 2)))
    (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 computable_eq_lem_34 coreArithmeticDef_78) (computable_eq_lem_58 1)) (computable_eq_lem_58 2))) (matrix_det_eq_zero_lem_2 coreArithmeticDef_78 (mvpoly_poly_deriv_exists_lem_52 coreArithmeticDef_78 (computable_eq_lem_58 1))))) (matrix_det_eq_zero_lem_2 coreArithmeticDef_78 (mvpoly_poly_deriv_exists_lem_52 coreArithmeticDef_78 (computable_eq_lem_58 1)))

private theorem computable_eq_lem_358 : Computable fun q : ℕ × ℕ × ℕ => combinatoricsGraphDef_656 q.1 q.2.1 q.2.2 := by
  unfold combinatoricsGraphDef_656
  exact mvpoly_poly_deriv_exists_lem_52 mvpoly_poly_coeff_ne_zero_lem_2 (matrix_det_eq_zero_lem_2 coreArithmeticDef_78 (matrix_det_eq_zero_lem_2 computable_eq_lem_34 (computable_eq_lem_108 coreArithmeticDef_78 (computable_eq_lem_58 1))))

private theorem computable_eq_lem_54 : Computable fun q : ℕ × ℕ × ℕ => combinatoricsGraphDef_468 q.1 q.2.1 q.2.2 := by
  unfold combinatoricsGraphDef_468
  exact matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 computable_eq_lem_34 coreArithmeticDef_78) (computable_eq_lem_58 2)) (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 computable_eq_lem_358 mvpoly_poly_coeff_ne_zero_lem_2) (computable_eq_lem_58 2))

private theorem computable_eq_lem_700 : Computable fun q : ℕ × ℕ × ℕ => matrixLinearDef_1194 q.1 q.2.1 := by
  unfold matrixLinearDef_1194
  exact mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 coreArithmeticDef_78 (computable_eq_lem_108 (matrix_det_eq_zero_lem_2 computable_eq_lem_34 coreArithmeticDef_78) (computable_eq_lem_58 1))) (matrix_det_eq_zero_lem_2 coreArithmeticDef_78 (matrix_det_eq_zero_lem_2 computable_eq_lem_34 (computable_eq_lem_108 coreArithmeticDef_78 (computable_eq_lem_58 1))))

private theorem computable_eq_lem_1016 : Computable fun q : ℕ × ℕ × ℕ => polynomialRingsDef_518 q.1 q.2.1 := by
  unfold polynomialRingsDef_518
  exact matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 64) (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 coreArithmeticDef_78 (computable_eq_lem_58 1)) (computable_eq_lem_58 6))) (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 computable_eq_lem_34 coreArithmeticDef_78) (computable_eq_lem_58 1)) (computable_eq_lem_58 4))

private theorem computable_eq_lem_1328 : Computable fun q : ℕ × ℕ × ℕ => polynomialRingsDef_742 q.1 q.2.1 := by
  unfold polynomialRingsDef_742
  exact mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_108 coreArithmeticDef_78 (computable_eq_lem_58 1)) (computable_eq_lem_58 1)) (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 computable_eq_lem_34 coreArithmeticDef_78) (computable_eq_lem_58 1)))
    (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) coreArithmeticDef_78) (computable_eq_lem_58 1)) (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) computable_eq_lem_34) coreArithmeticDef_78) (computable_eq_lem_58 1)))

private theorem computable_eq_lem_866 : Computable fun q : ℕ × ℕ × ℕ => matrixDef_812 q.1 q.2.1 := by
  unfold matrixDef_812
  exact mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_108 coreArithmeticDef_78 (computable_eq_lem_58 1)) (computable_eq_lem_58 1)) (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 computable_eq_lem_34 coreArithmeticDef_78) (computable_eq_lem_58 1)))
    (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_108 coreArithmeticDef_78 (computable_eq_lem_58 1)) (computable_eq_lem_58 1)) (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 computable_eq_lem_34 coreArithmeticDef_78) (computable_eq_lem_58 1)))

private theorem computable_eq_lem_846 : Computable fun q : ℕ × ℕ × ℕ => mvpolyPolyDef_704 q.1 q.2.1 q.2.2 := by
  unfold mvpolyPolyDef_704
  have h3 : Computable fun q : ℕ × ℕ × ℕ => (3 * q.2.1 + 1) * (3 * q.1 * q.2.1 + 1) :=
    matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 3) coreArithmeticDef_78) (computable_eq_lem_58 1)) (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 3) computable_eq_lem_34) coreArithmeticDef_78) (computable_eq_lem_58 1))
  have h2 : Computable fun q : ℕ × ℕ × ℕ => (2 * q.2.1 + 1) * (2 * q.1 * q.2.1 + 1) :=
    matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) coreArithmeticDef_78) (computable_eq_lem_58 1)) (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) computable_eq_lem_34) coreArithmeticDef_78) (computable_eq_lem_58 1))
  exact mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 mvpoly_poly_coeff_ne_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 h3 computable_eq_lem_1328)) (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 computable_eq_lem_1016 h3) computable_eq_lem_1328) (computable_eq_lem_58 3)))
    (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 mvpoly_poly_coeff_ne_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 h2 computable_eq_lem_866)) (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 computable_eq_lem_1016 h2) computable_eq_lem_866) (computable_eq_lem_58 3)))

theorem core_arithmetic_eq_lem_19726 : IsComputableEqPred76 := by
  intro matrix_linear_prop_of_prime_lem_26 h_le_hyp_2628
  have hr := computable_eq_lem_610
  have hm : Computable fun q : ℕ × ℕ × ℕ => IsCombinatoricsGraphLePred84 combinatoricsGraphDef_424 q.1 q.2.1 q.2.2 := by
    unfold IsCombinatoricsGraphLePred84
    exact mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 hr (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_58 1) coreArithmeticDef_78) computable_eq_lem_54)) (computable_eq_lem_58 1)) computable_eq_lem_358) computable_eq_lem_54
  have h1 : Computable fun q : ℕ × ℕ × ℕ =>
      IsAbelianHeightsLePred62 (IsCombinatoricsGraphLePred84 combinatoricsGraphDef_424) matrix_linear_prop_of_prime_lem_26 q.1 q.2.1 q.2.2 := by
    unfold IsAbelianHeightsLePred62
    exact mvpoly_poly_deriv_exists_lem_52 hm (matrix_det_eq_zero_lem_2 h_le_hyp_2628 (mvpoly_poly_deriv_exists_lem_52 hm (computable_eq_lem_58 1)))
  have hg : Computable fun q : ℕ × ℕ × ℕ => matrixLinearDef_1178 combinatoricsGraphDef_424 q.1 q.2.1 q.2.2 := by
    unfold matrixLinearDef_1178
    exact matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 mvpoly_poly_coeff_ne_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) computable_eq_lem_700) (computable_eq_lem_58 2)))
      (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 hr (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 computable_eq_lem_34 coreArithmeticDef_78) coreArithmeticDef_78) computable_eq_lem_34) (computable_eq_lem_58 6))) (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) computable_eq_lem_700)) (computable_eq_lem_58 3))
  have h3 : Computable fun q : ℕ × ℕ × ℕ => mvpolyPolyInjDef_10 (matrixLinearDef_1178 combinatoricsGraphDef_424) mvpolyPolyDef_704 q.1 q.2.1 q.2.2 := by
    unfold mvpolyPolyInjDef_10
    exact mvpoly_poly_deriv_exists_lem_52 hg computable_eq_lem_846
  have h5 : Computable fun q : ℕ × ℕ × ℕ => abelianHeightsDef_626 combinatoricsGraphDef_424 q.1 q.2.1 q.2.2 := by
    unfold abelianHeightsDef_626
    exact matrix_det_eq_zero_lem_2 mvpoly_poly_coeff_ne_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_58 1) (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 4) (matrix_det_eq_zero_lem_2 coreArithmeticDef_78 (matrix_det_eq_zero_lem_2 computable_eq_lem_34 (computable_eq_lem_108 coreArithmeticDef_78 (computable_eq_lem_58 1))))))
      (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) (matrix_det_eq_zero_lem_2 hr (mvpoly_poly_deriv_exists_lem_52 coreArithmeticDef_78 (computable_eq_lem_58 1)))))
  unfold coreArithmeticDef_2850 wittSubspaceDef_410
  exact matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 h1 (computable_eq_lem_58 1)) (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 h3 h5) (computable_eq_lem_58 1))) (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 4) computable_eq_lem_1108) (computable_eq_lem_58 4))

end Arithmetic2.D
