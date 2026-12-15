import Proofs.MatrixLinear.BMatrixLinearExpansion
import Proofs.CoreArithmetic.UCoreArithmeticLe

set_option autoImplicit false
namespace CoreArithmeticNs1418.U
open MatrixLinearNs2372

theorem abs_sum_le_of_matrix_det_lem (key : PolynomialRingsNs954) (lv : CoreArithmeticNs2850) (par : MatrixLinearNs1244) (down : MatrixLinearNs2428) (artin_galois_eq_lem_7748 : ArtinGaloisNs3128) (matrix_linear_eq_lem_11058 : IsMatrixLinearLtPred68) (cut : PolynomialRingsNs1500) (good : IsAbelianHeightsLtPred4) (core_arithmetic_eq_lem_1910 : IsAbelianHeightsEqPred984) (prod_eq_of_matrix_sum_lem : IsDiffOnDiffCardEqZeroPred) :
    PureShimuraBounds.B.IsFinrankNcardAbsLePred := fun g M hM hd => by
  obtain ⟨bM, polynomialRingsDef_390⟩ := core_arithmetic_le_lem_6266 hM hd
  obtain ⟨convexMeasureDef_642, eq, -⟩ := matrix_linear_eq_lem_11058.1 g M 0 hM hd
  have mvpoly_poly_eq_lem_1986 : E 1 M ≤ ackermannBound M := (submodule_le_lem_128 1 M).trans (ack_le_ack le_rfl (by omega))
  have t := artin_galois_eq_lem_7748 g M _ (fun e => ack 6 (e + M + 40)) convexMeasureDef_642 eq ((bM.E 1).mono mvpoly_poly_eq_lem_1986)
    ((matrix_linear_prop_of_surj_lem_4 bM (Le.pow (Le.coreArithmeticDef_56 le_rfl) (Le.mul Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 polynomialRingsDef_390)))).trans mvpoly_poly_eq_lem_1986)
    (fun a b h => ack_le_ack le_rfl (by omega)) (fun x => le_trans (by omega) (lt_ack_right 6 _).le)
    (core_arithmetic_prop_lem_934 key lv par down matrix_linear_eq_lem_11058 hM hd)
  have tac_step_4 := good g M hM hd
  have t' := prod_eq_of_matrix_sum_lem g M _ (core_arithmetic_le_lem_5026 _ (tac_step_4.low.trans tac_step_4.le.1)) (core_arithmetic_eq_lem_1910 g M _ tac_step_4)
  rw [abs_le_lem_1444, abs_le_lem_1444] at t'
  refine ⟨convexMeasureDef_642, t', fun δ V hc => ?_⟩
  obtain ⟨a, b, c⟩ := t δ V hc
  have n : ((fun e => E 1 (ack 6 (e + M + 40)))^[ackermannBound M + 2] (δ + ackermannBound M + 1)) ^ 2 ≤ ack 8 (δ + M) := by
    have mk : M ≤ ackermannBound M := (core_arithmetic_le_lem_4468 1 M).trans mvpoly_poly_eq_lem_1986
    have it : ∀ y, ContainsSpecialLinear y → M ≤ y → ∀ n, A 1 y (5 * n) ((fun e => E 1 (ack 6 (e + M + 40)))^[n] y) := fun y h_eq_hyp_7280 my n => by
      induction n with
      | zero => exact A.coreArithmeticDef_56 le_rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact A.CoreArithmeticNs3744 h_eq_hyp_7280 (A.linearRecurrenceDef h_eq_hyp_7280 (Le.add (Le.add (Le.coreArithmeticDef_56 ih) (Le.coreArithmeticDef_56 (A.coreArithmeticDef_56 my))) Le.abelian_heights_le_lem_14)).core_arithmetic_le_lem_54
    have my : M ≤ δ + ackermannBound M + 1 := mk.trans ((Nat.le_add_left _ δ).trans (Nat.le_succ _))
    have h1 := A.linearRecurrenceDef (bM.mono my) (Le.pow (Le.coreArithmeticDef_56 (it _ (bM.mono my) my (ackermannBound M + 2))) (Le.abelian_heights_le_lem_14 (a := 2)))
    refine h1.trans ?_
    have artin_galois_eq_lem_2998 : ContainsSpecialLinear (δ + M) := bM.mono (Nat.le_add_left _ _)
    have h_step_hyp_41234 : A 0 (δ + M) 3 (ackermannBound M) := (A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.add (Le.coreArithmeticDef_56 (A.coreArithmeticDef_56 (Nat.le_add_left M δ))) Le.abelian_heights_le_lem_14)).core_arithmetic_le_lem_54
    have h2 : A 0 (δ + M) 5 (δ + ackermannBound M + 1 + (5 * (ackermannBound M + 2) + 2)) :=
      A.linearRecurrenceDef artin_galois_eq_lem_2998 (Le.add (Le.add (Le.add (Le.coreArithmeticDef_56 (A.coreArithmeticDef_56 (Nat.le_add_right δ M))) (Le.coreArithmeticDef_56 h_step_hyp_41234)) Le.abelian_heights_le_lem_14)
        (Le.add (Le.mul Le.abelian_heights_le_lem_14 (Le.add (Le.coreArithmeticDef_56 h_step_hyp_41234) Le.abelian_heights_le_lem_14)) Le.abelian_heights_le_lem_14))
    generalize δ + ackermannBound M + 1 + (5 * (ackermannBound M + 2) + 2) = z at h2 ⊢
    obtain ⟨w, hw⟩ : ∃ w, δ + M = w + 1 + 1 := ⟨δ + M - 2, by have : 65536 ≤ δ + M := artin_galois_eq_lem_2998; omega⟩
    rw [hw] at h2 ⊢
    refine core_arithmetic_le_lem_980 7 (h2.trans ((ack_le_ack (show 0 + 6 ≤ 7 by norm_num) le_rfl).trans (core_arithmetic_le_lem_980 7 ?_)))
    exact le_trans (by omega) (add_lt_ack (7 + 1) w).le
  replace n := (Nat.le_self_pow two_ne_zero _).trans n
  have artin_galois_eq_lem_2998 : ContainsSpecialLinear (δ + M) := bM.mono (Nat.le_add_left _ _)
  have m1 : A 2 (δ + M) 1 (M ^ (2 * g)) := (matrix_linear_prop_of_surj_lem_4 bM (Le.pow (Le.coreArithmeticDef_56 le_rfl) (Le.mul Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 polynomialRingsDef_390)))).trans ((submodule_le_lem_128 1 M).trans
    ((ack_le_ack (show 5 ≤ 7 by norm_num) le_rfl).trans (core_arithmetic_le_lem_980 7 (le_trans (by omega) (add_lt_ack (7 + 1) (δ + M)).le))))
  refine ⟨a, b.trans (n.trans (ack_le_ack le_rfl (Nat.le_add_right _ 3))), fun W hW => ?_⟩
  obtain ⟨𝒢, g1, g2⟩ := cut g M _ _ W convexMeasureDef_642 (A.matrix_linear_mem_of_mvpoly_poly_lem_134 artin_galois_eq_lem_2998) m1 (n.trans (ack_le_ack le_rfl (Nat.le_add_right _ 1))) hW.1 (c W hW)
  exact ⟨𝒢, fun P p => ⟨(g1 P p).1.imp fun _ h => ⟨h.1.trans (A.abelian_heights_eq_lem_14 artin_galois_eq_lem_2998 le_rfl), h.2⟩, (g1 P p).2⟩, g2⟩

end CoreArithmeticNs1418.U
