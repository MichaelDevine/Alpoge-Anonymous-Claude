import Proofs.CoreArithmetic.PolynomialRingsNs736MatrixLe198
import Proofs.MatrixLinear.KMatrixLinearEqPart6
import Proofs.CoreArithmetic.RArtinGaloisLt

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs736
open PureShimura K

theorem core_arithmetic_mem_lem_538 {D : PolynomialRingsNs280} {R : ℕ} (hs : ArtinGaloisNs818 D R) :
    MatrixLinearNs1698 (A 99 R) fun z : IsPolynomialRingsEqPred490 D.n ℝ => z ∈ matrix_linear_nonempty_lem_12 D.L ∧ N.mvpolyPolyDef_720 D z = N.mvpolyPolyDef_720 D D.y₀ := by
  have := CoreArithmeticNs186.core_arithmetic_eq_lem_4836.coreArithmeticDef_2880 hs.1
  have : complexAnalyticDef_62 (coreArithmeticDef_2880 hs.1) D 0 := ⟨hs⟩
  exact matrix_linear_prop_lem_1002 (coreArithmeticDef_2880 hs.1) 99

theorem core_arithmetic_eq_lem_13068 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) : IsDedekindZetaDiffOnDiffExistsPred (IsCombinatoricsGraphLePred60 F) := fun D R b hs l => by
  have B : ContainsSpecialLinear (A 99 R) := (coreArithmeticDef_2880 hs.1).abs_lt_lem_418 99
  have c : diff_deriv_eq_lem ℝ (IsPolynomialRingsEqPred490 D.n ℝ) ≤ A 99 R := by
    show Fintype.card (Fin D.n × Unit) ≤ _
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, mul_one]
    exact hs.2.1.1.trans (Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) 99 R)
  obtain ⟨-, w⟩ := ncard_abs_exists_lem_8 B c (core_arithmetic_mem_lem_538 hs) (x := D.y₀) ⟨D.mem, rfl⟩
  have fin : {z ∈ matrix_linear_nonempty_lem_12 D.L | N.mvpolyPolyDef_720 D z = N.mvpolyPolyDef_720 D D.y₀}.Finite := PureShimura.R.matrix_linear_eventually_of_mvpoly_poly_lem D.mem
  have k := (w fin.countable).2
  have e : A 5 (A 99 R) = A 104 R := by unfold A; rw [← Function.iterate_add_apply]
  rw [e] at k
  exact k.trans ((K.core_arithmetic_le_lem_2526 g (n := 12) (by norm_num) R).trans ((J.abs_le_of_mono_lem_12 g (by norm_num) R).trans l))

end PureShimuraBounds.PolynomialRingsNs736
