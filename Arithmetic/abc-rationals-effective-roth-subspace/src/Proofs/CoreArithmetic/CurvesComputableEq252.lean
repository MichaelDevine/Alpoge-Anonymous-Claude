import Proofs.PolynomialRings.CurvesPolynomialRingsEq
import Proofs.CoreArithmetic.Arithmetic2CalculusMvpolyPolyDerivPart2
import Proofs.CoreArithmetic.CoreArithmeticNs190CoreArithmeticEqPart9
import Proofs.CoreArithmetic.CoreArithmeticNs190ComputableEq276
import Proofs.CoreArithmetic.ExplicitBoundsCoreArithmeticLePart3

namespace ExplicitBounds.Curves

open Arithmetic2 Arithmetic2.D Arithmetic2.E

section
variable {α : Type} [Primcodable α]

private theorem computable_eq_lem_252 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun x => f x - g x :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem computable_eq_lem_838 {a N : α → ℕ} (ha : Computable a)
    (hN : Computable N) : Computable fun x => polynomialRingsDef_894 (a x) (N x) :=
  mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 8) ha) (computable_eq_lem hN (computable_eq_lem_58 2))) (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 ha hN) (computable_eq_lem_58 2)))
    (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) ha) (computable_eq_lem_252 hN (computable_eq_lem_58 1)))

theorem computable_eq_lem_322 {a N d : α → ℕ} (ha : Computable a) (hN : Computable N)
    (hd : Computable d) :
    Computable fun x => polynomialRingsDef_340 (a x) (N x) (d x) :=
  matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) (mvpoly_poly_deriv_exists_lem_52 hd (computable_eq_lem_58 1))) (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_838 ha hN)
    (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 100) (computable_eq_lem ha (computable_eq_lem_58 2))) (computable_eq_lem hN (computable_eq_lem_58 4)))) (computable_eq_lem_58 5))

theorem computable_eq_lem_1252 {B blockSize : ℕ → ℕ} {cont_deriv_norm_eq_lem_4 : ℕ → ℕ → ℕ → ℕ}
    (hB : Computable B) (hO : Computable blockSize)
    (h_step_hyp_41072 : Computable (fun q : ℕ × ℕ × ℕ => cont_deriv_norm_eq_lem_4 q.1 q.2.1 q.2.2))
    {a N d : α → ℕ} (ha : Computable a) (hN : Computable N) (hd : Computable d) :
    Computable fun x => polynomialRingsDef_756 B blockSize cont_deriv_norm_eq_lem_4 (a x) (N x) (d x) := by
  have hs : Computable fun x => blockSize (polynomialRingsDef_340 (a x) (N x) (d x)) :=
    hO.comp (computable_eq_lem_322 ha hN hd)
  have hb := hB.comp hs
  exact matrix_det_eq_zero_lem_2 (h_step_hyp_41072.comp (ha.pair (hN.pair hd)))
    (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 hb (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 hb (computable_eq_lem_58 1)) hs)) (computable_eq_lem_58 1))

private theorem core_arithmetic_eq_of_computable_lem_46 {a N d : α → ℕ} (ha : Computable a)
    (hN : Computable N) :
    Computable fun x => combinatoricsGraphDef_424 (a x) (N x) (d x) :=
  matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 hN (computable_eq_lem_58 1)) (computable_eq_lem_58 2))) (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 ha hN) hN) (computable_eq_lem_58 1))

private theorem computable_eq_lem_982 {a N d : α → ℕ} (ha : Computable a) (hN : Computable N)
    (hd : Computable d) :
    Computable fun x => combinatoricsGraphDef_656 (a x) (N x) (d x) :=
  mvpoly_poly_deriv_exists_lem_52 hd (matrix_det_eq_zero_lem_2 hN (matrix_det_eq_zero_lem_2 ha (computable_eq_lem_252 hN (computable_eq_lem_58 1))))

private theorem computable_eq_lem_1056 {a N d : α → ℕ} (ha : Computable a) (hN : Computable N)
    (hd : Computable d) :
    Computable fun x => combinatoricsGraphDef_468 (a x) (N x) (d x) :=
  matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 ha hN) (computable_eq_lem_58 2)) (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_982 ha hN hd) hd) (computable_eq_lem_58 2))

private theorem computable_eq_lem_1216 {a N : α → ℕ} (ha : Computable a)
    (hN : Computable N) :
    Computable fun x => matrixLinearDef_1194 (a x) (N x) :=
  mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 hN (computable_eq_lem_252 (matrix_det_eq_zero_lem_2 ha hN) (computable_eq_lem_58 1)))
    (matrix_det_eq_zero_lem_2 hN (matrix_det_eq_zero_lem_2 ha (computable_eq_lem_252 hN (computable_eq_lem_58 1))))

private theorem computable_eq_lem_678 {a N d : α → ℕ} (ha : Computable a) (hN : Computable N)
    (hd : Computable d) :
    Computable fun x => mvpolyPolyDef_704 (a x) (N x) (d x) := by
  have hS : Computable fun x => polynomialRingsDef_518 (a x) (N x) :=
    matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 64) (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 hN (computable_eq_lem_58 1)) (computable_eq_lem_58 6)))
      (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 ha hN) (computable_eq_lem_58 1)) (computable_eq_lem_58 4))
  have hcols (k : ℕ) : Computable fun x => (k * N x + 1) * (k * a x * N x + 1) :=
    matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 k) hN) (computable_eq_lem_58 1)) (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 k) ha) hN) (computable_eq_lem_58 1))
  have hN1 : Computable fun x => (N x - 1 + 1) * (a x * N x + 1) :=
    matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_252 hN (computable_eq_lem_58 1)) (computable_eq_lem_58 1)) (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 ha hN) (computable_eq_lem_58 1))
  have hR : Computable fun x => matrixLinearDef_140 (a x) (N x) := mvpoly_poly_deriv_exists_lem_52 hN1 (hcols 2)
  have hY : Computable fun x => matrixDef_850 (a x) (N x) := mvpoly_poly_deriv_exists_lem_52 hN1 hN1
  exact mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 hd (mvpoly_poly_deriv_exists_lem_52 (hcols 3) hR)) (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 hS (hcols 3)) hR) (computable_eq_lem_58 3)))
    (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 hd (mvpoly_poly_deriv_exists_lem_52 (hcols 2) hY)) (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 hS (hcols 2)) hY) (computable_eq_lem_58 3)))

end

private theorem computable_eq_lem_366 : Computable (fun q : ℕ × ℕ × ℕ => q.1) ∧
    Computable (fun q : ℕ × ℕ × ℕ => q.2.1) ∧
    Computable (fun q : ℕ × ℕ × ℕ => q.2.2) :=
  ⟨.fst, .comp .fst .snd, .comp .snd .snd⟩

theorem computable_eq_lem_240 : Computable IsCoreArithmeticLePred344 :=
  core_arithmetic_eq_lem_16116.to_comp

theorem core_arithmetic_eq_of_computable_lem_80 (matrix_linear_prop_of_prime_lem_26 : ℕ → ℕ → ℕ → ℕ)
    (h_le_hyp_2628 : Computable fun q : ℕ × ℕ × ℕ => matrix_linear_prop_of_prime_lem_26 q.1 q.2.1 q.2.2) :
    Computable fun q : ℕ × ℕ × ℕ => polynomialRingsDef_746 matrix_linear_prop_of_prime_lem_26 q.1 q.2.1 q.2.2 := by
  obtain ⟨ha, hN, hd⟩ := computable_eq_lem_366
  have hr := core_arithmetic_eq_of_computable_lem_46 (d := fun q : ℕ × ℕ × ℕ => q.2.2) ha hN
  have hm : Computable fun q : ℕ × ℕ × ℕ => IsCombinatoricsGraphLePred84 combinatoricsGraphDef_424 q.1 q.2.1 q.2.2 :=
    mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 hr (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_58 1) hN) (computable_eq_lem_1056 ha hN hd))) (computable_eq_lem_58 1))
      (computable_eq_lem_982 ha hN hd)) (computable_eq_lem_1056 ha hN hd)
  have hs := computable_eq_lem_1216 ha hN
  have hg : Computable fun q : ℕ × ℕ × ℕ => matrixLinearDef_1178 combinatoricsGraphDef_424 q.1 q.2.1 q.2.2 :=
    matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 hd (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) hs) (computable_eq_lem_58 2)))
      (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 hr (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 ha hN) hN) ha) (computable_eq_lem_58 6))) (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) hs))
        (computable_eq_lem_58 3))
  have hp : Computable fun q : ℕ × ℕ × ℕ => abelianHeightsDef_626 combinatoricsGraphDef_424 q.1 q.2.1 q.2.2 :=
    matrix_det_eq_zero_lem_2 hd (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_58 1) (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 4) (matrix_det_eq_zero_lem_2 hN (matrix_det_eq_zero_lem_2 ha (computable_eq_lem_252 hN (computable_eq_lem_58 1))))))
      (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) (matrix_det_eq_zero_lem_2 hr (mvpoly_poly_deriv_exists_lem_52 hN (computable_eq_lem_58 1)))))
  exact matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 hm (matrix_det_eq_zero_lem_2 h_le_hyp_2628 (mvpoly_poly_deriv_exists_lem_52 hm (computable_eq_lem_58 1)))) (computable_eq_lem_58 1))
      (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 hg (computable_eq_lem_678 ha hN hd)) hp) (computable_eq_lem_58 1)))
    (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 4) (computable_eq_lem_838 ha hN)) (computable_eq_lem_58 4))

theorem core_arithmetic_eq_lem_6462 : IsComputableExistsPred124 := by
  obtain ⟨ha, hN, hd⟩ := computable_eq_lem_366
  have h_le_hyp_2628 : Computable fun q : ℕ × ℕ × ℕ => IsAbelianHeightsLePred40 q.1 q.2.1 q.2.2 :=
    matrix_det_eq_zero_lem_2 (computable_eq_lem_58 100) (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 ha hN) hd) (computable_eq_lem_58 2)) (computable_eq_lem_58 3))
  exact ⟨polynomialRingsDef_236, computable_eq_lem_1252 computable_eq_lem_240
    (CoreArithmeticNs190.computable_eq_lem_276 CoreArithmeticNs190.core_arithmetic_eq_lem_10444 CoreArithmeticNs190.core_arithmetic_eq_lem_4956) (core_arithmetic_eq_of_computable_lem_80 _ h_le_hyp_2628) ha hN hd,
    core_arithmetic_eq_lem_4364⟩

end ExplicitBounds.Curves
