import Proofs.CoreArithmetic.MatrixLinearNs44MvpolyPolyAnalytic
import Proofs.MatrixLinear.CoreArithmeticNs2796SumExistsLin

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs44.CoreArithmeticNs2796
open Set PureShimura.AbelianHeightsNs16

theorem linear_recurrence_le_lem : IsComplexAnalyticEqPred90 := fun v cone norm_sum_exists_of_compact_lem matrix_linear_eq_lem_12148 ⟨S⟩ D Γ M M0 l le => by
  classical
  have m : ∀ N, N ∣ 3 * M → D.core_arithmetic_eq_of_matrix_lem_476 (3 * M) ≤ D.core_arithmetic_eq_of_matrix_lem_476 N := fun N d γ g => ((v.lv D N).1 γ).2 ⟨polynomial_rings_eq_lem_90 v.lv g, fun i j =>
    (Int.natCast_dvd_natCast.2 d).trans ((((v.lv D _).1 γ).1 g).2 i j)⟩
  have p : 0 < 3 * M := Nat.mul_pos three_pos M0
  have f : ∀ H ≤ D.core_arithmetic_eq_of_matrix_lem_476 1, ((D.core_arithmetic_eq_of_matrix_lem_476 (3 * M)).subgroupOf H).FiniteIndex := fun H h => ⟨fun z => ((v.primeDef_258 D).1 _ p).2.1
    (Subgroup.relIndex_eq_zero_of_le_right h z)⟩
  obtain ⟨w, u, G⟩ := IsMatrixLinearPropPred v.lv v.ho v.nu cone norm_sum_exists_of_compact_lem ((S.C D).base 3 three_pos dvd_rfl).1 ((S.C D).base _ p (dvd_mul_right 3 M)).1
    ⟨m 3 (dvd_mul_right 3 M), f _ fun _ g => matrix_linear_iff_lem_886 v.lv (polynomial_rings_eq_lem_90 v.lv g)⟩ ((m M (dvd_mul_left M 3)).trans l)
    fun y h => ⟨matrix_linear_eq_lem_9136 v.a2 v.abs_subset_lem matrix_linear_eq_lem_12148 _ three_pos dvd_rfl h, matrix_linear_eq_lem_9136 v.a2 v.abs_subset_lem matrix_linear_eq_lem_12148 _ p (dvd_mul_right 3 M) h⟩
  have := f Γ le
  obtain ⟨N, t, T⟩ := G.norm v.lv v.ho v.nu le fun γ g y => polynomial_rings_prop_of_abs_lem_42 v.lv v.core_arithmetic_le_lem_6338 v.complex_analytic_eq_lem_634 v.abs_subset_lem (le g)
  obtain ⟨r, t, T⟩ := T.fin
  exact ⟨r, _, t, ⟨fun i => ⟨matrix_linear_mem_lem_2300 v.nu (T.polynomial_rings_iff_lem_218 i).1 (T.polynomial_rings_iff_lem_218 i).2.2, (T.polynomial_rings_iff_lem_218 i).2.1⟩, T.ne, T.sep⟩, fun i => (T.polynomial_rings_iff_lem_218 i).2.2,
    fun y h => (T.alg y h).core_arithmetic_eq_lem_300⟩
end PureShimura.MatrixLinearNs44.CoreArithmeticNs2796
