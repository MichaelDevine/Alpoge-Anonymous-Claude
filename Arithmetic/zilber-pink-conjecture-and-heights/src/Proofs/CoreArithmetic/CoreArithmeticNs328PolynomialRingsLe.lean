import Proofs.CoreArithmetic.CoreArithmeticNs328CoreArithmetic1390
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe
import Proofs.MatrixLinear.CoreArithmeticNs1418Mono
import Proofs.MatrixLinear.MatrixLinearNs2372SubmoduleAbsExists
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixCardStruct6

set_option autoImplicit false
namespace PureShimuraBounds.CoreArithmeticNs328
open MatrixLinearNs2372 CoreArithmeticNs1418

theorem polynomial_rings_le_lem_1056 {x : ℕ} : ack 5 (x + 999) ≤ A 2 x ∨ x < 999 := (lt_or_ge x 999).symm.imp_left fun h => by
  have : x + 999 ≤ ack 6 x := le_trans (by nlinarith [Nat.pow_le_pow_right (show 0 < x by omega) (show 2 ≤ x by omega)]) (ArtinGaloisNs2270.matrix_linear_le_lem_32 x)
  exact ack_le_ack (by decide) this
theorem convexMeasureDef_40 {x : ℕ} (B : ContainsSpecialLinear x) {k : ℕ} (h : k ≤ 400 := by decide) : E k x ≤ A 2 x :=
  ((abs_le_lem_1778 (lt_ack_right 5 x).le k).trans (ack_le_ack le_rfl (by omega))).trans (polynomial_rings_le_lem_1056.resolve_right (not_lt.2 (le_trans (by decide) B)))
theorem mvpoly_poly_ne_zero_of_finrank_compact_lem (core_arithmetic_iff_lem_596 : ∀ g M, 0 < M → ∀ T, T ∈ IsCoreArithmeticIffPred24 g M ↔ MatrixLinearNs2372.ComplexAnalyticNs108.IsCardExistsPred94 T) (good : IsAbelianHeightsLtPred4) (norm_le_lem_740 : IsAbelianHeightsEqPred1150) (eqn : IsAbelianHeightsEqPred796) (core_arithmetic_eq_lem_4152 : IsAbelianHeightsEqPred770) (finrank_exists_lem_56 : IsAbelianHeightsLePred10)
    (polyIdealPrimeDef : IsSubmoduleAbsExistsPred40) (n1 : MatrixCardStruct6) (polynomial_rings_le_lem_1608 : IsAbsExistsPred98) (polynomial_rings_le_lem_1756 : SubmoduleMatrixCardStruct8) : IsMvpolyPolyDerivExistsPred10 := fun g R B h => by
  have hM : 0 < 3 * CoreArithmeticNs1418.core_arithmetic_eq_of_matrix_lem_476 g := mul_pos three_pos (Nat.factorial_pos _)
  have m : 3 * CoreArithmeticNs1418.core_arithmetic_eq_of_matrix_lem_476 g ≤ A 4 R := ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)) (ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B ((ack_le_ack le_rfl (by omega)).trans
    (polynomial_rings_le_lem_1056.resolve_right (not_lt.2 (le_trans (by decide) B)))))
  have d3 : 3 ∣ 3 * CoreArithmeticNs1418.core_arithmetic_eq_of_matrix_lem_476 g := dvd_mul_right _ _
  have tac_step_4 := good g _ hM (dvd_mul_left _ _)
  generalize 3 * CoreArithmeticNs1418.core_arithmetic_eq_of_matrix_lem_476 g = M at *
  have matrix_linear_eq_lem_4104 : E 20 M ≤ A 6 R := ((matrix_linear_le_lem_1746 20 m).trans (convexMeasureDef_40 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B))).trans_eq ArtinGaloisNs2270.core_arithmetic_le_lem_2860
  generalize E 20 M = b at tac_step_4 matrix_linear_eq_lem_4104
  have abs_lt_lem_418 := tac_step_4.matrix_linear_mem_of_mvpoly_poly_lem_134
  have u : ∀ {a k}, a ≤ E k b → k ≤ 400 → a ≤ A 9 R := fun p q =>
    ArtinGaloisNs2270.up ((p.trans ((matrix_linear_le_lem_1746 _ matrix_linear_eq_lem_4104).trans (convexMeasureDef_40 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B) q))).trans_eq ArtinGaloisNs2270.core_arithmetic_le_lem_2860)
  obtain ⟨e1, e2⟩ := norm_le_lem_740 g M b tac_step_4
  have lv : MatrixLinearNs2372.ComplexAnalyticNs108.ConvexMeasureSitesNs g M := ⟨dvd_trans ⟨4, rfl⟩ tac_step_4.dvd, ⟨_, tac_step_4.polynomial_rings_prop_lem_952, core_arithmetic_iff_lem_596 g M hM⟩, tac_step_4.galois_mem_lem_4, _, e1⟩
  have t := core_arithmetic_eq_lem_4152 g M _ lv ⟨tac_step_4.mono (core_arithmetic_le_lem_4468 30 b), e1, (eqn g M b tac_step_4 lv).mono (up le_rfl)⟩
  rw [abs_le_lem_1444] at t
  have c := finrank_exists_lem_56 g M _ (abs_lt_lem_418.E _) (core_arithmetic_le_lem_5026 _ tac_step_4.core_arithmetic_le_lem_1050) hM (core_arithmetic_le_lem_5026 _ tac_step_4.le.1) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) t
  rw [abs_le_lem_1444] at c
  have io : Fintype.card (artinGaloisDef_1040 g) ≤ E 1 b := by
    rw [Fintype.card_sum, Fintype.card_fin]; exact matrix_linear_prop_of_surj_lem_4 abs_lt_lem_418 (.add (.coreArithmeticDef_56 tac_step_4.core_arithmetic_le_lem_1050) (.coreArithmeticDef_56 tac_step_4.core_arithmetic_le_lem_1050))
  have IsMvpolyPolyCoeffEventuallyPred : (0 : ℝ) < 1 / MatrixLinearNs2372.N.zmodZmodDef g := one_div_pos.2 (by exact_mod_cast MatrixLinearNs2372.N.abelian_heights_lt_lem_88 g)
  obtain ⟨c₁, p1, witt_subspace_eq_lem_3180⟩ := polynomial_rings_le_lem_1608 g _ IsMvpolyPolyCoeffEventuallyPred b abs_lt_lem_418 tac_step_4.core_arithmetic_le_lem_1050 (by rw [one_div, inv_inv]; exact_mod_cast tac_step_4.red.2.2)
  obtain ⟨c₂, p2, s1⟩ := n1 (artinGaloisDef_1040 g) c₁ witt_subspace_eq_lem_3180.1 _ (abs_lt_lem_418.E 2) (up io) p1
  rw [abs_le_lem_1444] at p2
  have matrix_linear_eq_lem_12938 := lt_min witt_subspace_eq_lem_3180.1 s1.1
  obtain ⟨C, core_arithmetic_ne_zero_lem_70, witt_subspace_le_lem_560⟩ := polynomial_rings_le_lem_1756 (artinGaloisDef_1040 g × artinGaloisDef_1040 g) _ (pow_pos matrix_linear_eq_lem_12938 2) _ (abs_lt_lem_418.E 4) (by
    rw [Fintype.card_prod]; exact matrix_linear_eq_lem_192 abs_lt_lem_418 (.mul (.coreArithmeticDef_56 (up io)) (.coreArithmeticDef_56 (up io)))) (by
    rw [← inv_pow]
    refine core_arithmetic_le_lem_968 abs_lt_lem_418 (.pow (.coreArithmeticDef_56 (inv_pos.2 matrix_linear_eq_lem_12938).le ?_) .abelian_heights_le_lem_14)
    rcases min_choice c₁ c₂ with e | e <;> rw [e]
    exacts [core_arithmetic_le_lem_6560 p1, p2])
  rw [abs_le_lem_1444] at core_arithmetic_ne_zero_lem_70
  exact ⟨u io (by decide), ⟨M, ArtinGaloisNs2270.up m, hM, (Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 3) (n := 4) (by decide) d3
    (dvd_trans ⟨16, rfl⟩ tac_step_4.dvd) :), ⟨_, _, tac_step_4.base⟩, tac_step_4.galois_mem_lem_4, _, u le_rfl (by decide), _, u le_rfl (by decide), c⟩,
    (polyIdealPrimeDef g b abs_lt_lem_418 tac_step_4.core_arithmetic_le_lem_1050).imp fun _ p => ⟨u p.1 (by decide), p.2⟩, _, c₁, c₂, C,
    ⟨IsMvpolyPolyCoeffEventuallyPred, fun τ m => (tac_step_4.red.1 τ m).imp fun _ => tac_step_4.red.2.1 _⟩, witt_subspace_eq_lem_3180, s1, witt_subspace_le_lem_560, core_arithmetic_ne_zero_lem_70.trans (Nat.cast_le.2 (u le_rfl (by decide)))⟩
end PureShimuraBounds.CoreArithmeticNs328
