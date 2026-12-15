import Proofs.CoreArithmetic.PolynomialRingsNs1402MonoEq66
import Proofs.PolynomialRings.PolynomialRingsNs1318AbsLe1984
import Proofs.PolynomialRings.PolynomialRingsNs1318CoreArithmeticEq
import Proofs.PolynomialRings.KCoreArithmeticExists

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402.MatrixLinearNs416
open PureShimura PureShimuraBounds.K MvPolynomial
theorem matrix_linear_eq_of_mvpoly_poly_lem_500 {σ : Type} [Fintype σ] {j : ℕ} {P : MvPolynomial σ ℂ} (p : P.IsHomogeneous j) (s : ℂ) (x : σ → ℂ) :
    eval (fun i => s * x i) P = s ^ j * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i, d i = j := by rw [← p (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring
theorem det_ne_zero_of_mvpoly_poly_lem_8 {Z r : ℕ} {P : MvPolynomial (Fin r) ℂ} (z : ContainsSpecialLinear Z) (l : r ≤ Z) (p : PolynomialRingsNs8 Z P) {x : Fin r → ℂ} (s : ∀ i, PolynomialRingsNs410 Z (x i)) :
    PolynomialRingsNs410 (A 1 Z) (eval x P) := by
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) r 0 := ⟨l⟩
  have : LinearRecurrenceNs138 ℂ (witt_subspace_le_lem_560 z) x 0 := ⟨fun y => s y.1⟩
  have := CoreArithmeticNs226.poly_eq_of_mvpoly_lem_20 (s := witt_subspace_le_lem_560 z) p
  exact matrix_linear_le_lem_554 (K.core_arithmetic_le_lem (K := ℂ) (witt_subspace_le_lem_560 z) 99 (b := eval x P) (by decide) ()) (polynomial_rings_le_lem_248 z 99)
theorem prod_prop_lem_8 {Z j r : ℕ} (z : ContainsSpecialLinear Z) (l : j ≤ Z) {x : Fin r → ℂ} (s : ∀ i, PolynomialRingsNs410 Z (x i)) (I : Fin j → Fin r) :
    PolynomialRingsNs410 (A 1 Z) (∏ l, x (I l)) := by
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) j 0 := ⟨l⟩
  have : ∀ i, LinearRecurrenceNs138 ℂ (witt_subspace_le_lem_560 z) (x i) 0 := fun i => ⟨fun _ => s i⟩
  exact matrix_linear_le_lem_554 (K.core_arithmetic_le_lem (K := ℂ) (witt_subspace_le_lem_560 z) 99 (b := ∏ l, x (I l)) (by decide) ()) (polynomial_rings_le_lem_248 z 99)
theorem polynomial_rings_eq_lem_2768 (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (matrix_linear_le_of_matrix_lem_2 : PolynomialRingsNs1568.IsMvpolyPolyValIffPred2) (pr : CoreArithmeticNs3740.IsCompactEventuallyPred) (IsCoreArithmeticEqPred2272 : IsArtinGaloisExistsPred474) {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) (wr : IsMatrixDetDerivEqPred F) : IsPolynomialRingsEqPred1620 F := by
  intro D R q h B l M m v m0 coreArithmeticDef_2210
  obtain ⟨w, r, η, d, sz, matrixLinearDef_580, va⟩ := h B l M m v m0 coreArithmeticDef_2210
  obtain ⟨β, hβ⟩ := (matrix_linear_le_of_matrix_lem_2 D).1
  obtain ⟨cd, c⟩ := PolynomialRingsNs1568.K.ex matrix_linear_le_of_matrix_lem_2 hβ
  obtain ⟨t, P, t0, hP⟩ := wr D R q h (F B) (l.trans (abs_eq_lem_1510 g B)) M w r η β (core_arithmetic_le_lem_6596 v (abs_eq_lem_1510 g B)) sz matrixLinearDef_580
    (fun B' b => va B' ((abs_eq_lem_1510 g B).trans b)) hβ
  have mvpolyPolyDef_250 : PolynomialRingsNs712 (IsCombinatoricsGraphLePred60 F) := abs_le_lem_2042 g (j := 99) (by omega)
  have mvpolyPolyAbsDef_50 : ∀ x, F x ≤ IsCombinatoricsGraphLePred60 F x := polynomial_rings_le_lem_860 g (j := 1) (k := 99) (by omega)
  generalize IsCombinatoricsGraphLePred60 F = G at hP mvpolyPolyDef_250 mvpolyPolyAbsDef_50 ⊢
  have a1 : ∀ x, A 1 x ≤ G x := fun x => (core_arithmetic_le_lem_4240 (by omega) x).trans (mvpolyPolyDef_250.le x)
  have top : ∀ x, G (G (G x)) ≤ IsCombinatoricsGraphLePred60 G x := polynomial_rings_le_lem_860 mvpolyPolyDef_250 (j := 3) (k := 99) (by omega)
  have nz : ∀ y ∈ D.X, ∃ I, eval (η y) (P I) ≠ 0 := fun y x => (PolynomialRingsNs1318.core_arithmetic_eq_lem_19028 c poly_prop_of_coeff_lem_4 v.1 v.2.1 matrixLinearDef_580.2 x).imp fun I n =>
    right_ne_zero_of_mul (((hP I).2.2 y x).symm.trans_ne (pow_ne_zero w n))
  obtain ⟨k, linear_recurrence_eq_lem_486, e, u, θ, u0, norm_iff_lem_82, hθ⟩ := PolynomialRingsNs1318.card_norm_exists_of_mvpoly_poly_lem IsCoreArithmeticEqPred2272 v.1 v.2.1 matrixLinearDef_580.2 (Nat.succ_pos _) (Q := P) (fun I => ⟨(hP I).1, fun t' =>
    PolynomialRingsNs1318.abs_le_lem_1984 (pr D M w r η β I v.1 v.2.1 (PolynomialRingsNs1318.polynomial_rings_le_lem_340 matrixLinearDef_580.2) hβ).2.1 (t' / t) fun y x =>
      ((congrArg (t' / t * ·) ((hP I).2.2 y x)).trans (by rw [← mul_assoc, div_mul_cancel₀ _ t0])).symm⟩) nz
  have b : ContainsSpecialLinear (F B) := q.sd.1.trans (l.trans (abs_eq_lem_1510 g B))
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) w 0 := ⟨le_of_add_le_left sz⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) r 0 := ⟨le_of_add_le_right sz⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) (W.deriv_eq_zero_lem D) 0 := ⟨((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)).trans (q.sd.2.1.1.trans (l.trans (abs_eq_lem_1510 g B)))⟩
  have n1 : w * (W.deriv_eq_zero_lem D + 1) + 1 ≤ A 1 (F B) := polynomial_rings_le_of_abs_lem_2 b _
  have polynomial_rings_not_lem_24 : w * (w * (W.deriv_eq_zero_lem D + 1) + 1) + (Fintype.card (Fin (W.deriv_eq_zero_lem D + 1) → Fin r) + r ^ (w * (W.deriv_eq_zero_lem D + 1) + 1)) ≤ A 1 (F B) := polynomial_rings_le_of_abs_lem_2 b _
  refine ⟨_, k, θ, d.mul_right _, (((Nat.add_le_add_left linear_recurrence_eq_lem_486 _).trans polynomial_rings_not_lem_24).trans (a1 _)).trans
    ((mvpolyPolyDef_250.mono ((mvpolyPolyAbsDef_50 B).trans (abs_eq_lem_1510 mvpolyPolyDef_250 _))).trans (top B)), norm_iff_lem_82, fun B' l' y cm => ⟨fun z => ?_, ?_⟩⟩
  · obtain ⟨I, n⟩ := nz y cm.1.1
    obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := norm_iff_lem_82.1.2.2.2.2 1 (fun y => eval (η y) (P I)) (by rw [mul_one]; exact PolynomialRingsNs1318.polynomial_rings_eq_of_mvpoly_poly_lem_42 (PolynomialRingsNs1318.polynomial_rings_le_lem_340 matrixLinearDef_580.2) (hP I).1)
    refine n ((core_arithmetic_exists_lem_182 y cm.1.1).trans ?_)
    rw [z, eval_zero]
    exact witt_subspace_eq_lem_336.coeff_eq_zero (by simp)
  obtain ⟨-, s, s0, hs⟩ := va B' l' y cm
  have m1 : G (F B) ≤ G (F B') := mvpolyPolyDef_250.mono (g.mono l')
  have z : ContainsSpecialLinear (G (F B')) := b.trans ((abs_eq_lem_1510 mvpolyPolyDef_250 _).trans m1)
  have hs' := fun i => matrix_linear_le_lem_554 (hs i) (abs_eq_lem_1510 mvpolyPolyDef_250 _)
  refine ⟨s ^ (w * (W.deriv_eq_zero_lem D + 1) + 1) / u, div_ne_zero (pow_ne_zero _ s0) u0, fun i =>
    matrix_linear_le_lem_554 (R := A 1 (G (F B'))) ?_ ((a1 _).trans ((mvpolyPolyDef_250.mono (mvpolyPolyDef_250.mono (mvpolyPolyAbsDef_50 B'))).trans (top B')))⟩
  rw [hθ, ← mul_assoc, div_mul_cancel₀ _ u0]
  rcases e i with I | I
  · rw [Sum.elim_inl, ← matrix_linear_eq_of_mvpoly_poly_lem_500 (hP I).1]
    exact det_ne_zero_of_mvpoly_poly_lem_8 z ((le_of_add_le_right sz).trans ((abs_eq_lem_1510 mvpolyPolyDef_250 _).trans m1))
      ⟨(hP I).1.totalDegree_le.trans (n1.trans ((a1 _).trans m1)), fun μ => matrix_linear_le_lem_554 ((hP I).2.1 μ) m1⟩ hs'
  · have := prod_prop_lem_8 z (n1.trans ((a1 _).trans m1)) hs' I
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin] at this
    simpa only [Sum.elim_inr, map_prod, eval_X] using this

end PureShimuraBounds.PolynomialRingsNs1402.MatrixLinearNs416
