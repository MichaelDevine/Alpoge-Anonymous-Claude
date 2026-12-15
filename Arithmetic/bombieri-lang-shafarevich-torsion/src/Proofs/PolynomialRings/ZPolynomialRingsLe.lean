import Proofs.PolynomialRings.PolynomialRingsNs1198PolynomialRingsExists
import Proofs.AbelianHeights.ZAbsLe828
set_option autoImplicit false

namespace PolynomialRingsNs1198.Z
open MvPolynomial hiding funext
open ArtinGaloisNs3042 PolynomialRingsNs MatrixLinearNs2160 MatrixLinearNs2160.Y PolynomialRingsNs1172 PolynomialRingsNs1172.C MatrixLinearNs2554 MatrixLinearNs2554.Z Matrix
open Module (finrank)
attribute [local irreducible] absDef_436

theorem polynomial_rings_le_lem_214 {i c : ℕ} {f : ℕ → ℕ} (b : AbelianHeightsNs314 i c f) (h : c ≤ 65536) (x : ℕ) : f x ≤ ack (i + 1) (ack 6 x) :=
  ((b x).trans (abs_le_lem_828 _ _ _)).trans (ack_mono_right _ (((Nat.add_le_add_left h x).trans (core_arithmetic_le_lem_5336 0 _)).trans (abelian_heights_le_lem_842 0 x)))
theorem polynomial_rings_le_lem_732 (k : ℕ) : k ≤ core_arithmetic_eq_of_matrix_lem_476 k := mono_le_lem_36 (Nat.zero_le _) le_rfl
theorem polynomial_rings_le_lem_468 {k : ℕ} (h : 2 ≤ k) : (T 50 k * core_arithmetic_eq_of_matrix_lem_476 k + 2) * W (core_arithmetic_eq_of_matrix_lem_476 k) ≤ ack 7 k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
  have l : n + 2 ≤ core_arithmetic_eq_of_matrix_lem_476 (n + 2) := mono_le_lem_36 (Nat.zero_le _) le_rfl
  have b : AbelianHeightsNs314 5 _ fun x => T 3 (W (core_arithmetic_eq_of_matrix_lem_476 x)) := (abelian_heights_eq_lem_142 (by omega) 3).comp (AbelianHeightsNs314.comp (c := 17) (f := W) (fun x => (abelian_heights_eq_lem_200 x).trans
    (Monotone.le_iterate_of_le (ack_mono_right 5) (fun y => ack_mono_left y (by omega)) 17 x)) (abelian_heights_eq_lem_200.mvpoly_poly_tot_deg_ne_zero_lem (by omega) 110))
  rw [ack_succ_succ, ack_succ_succ]
  exact ((tensorLiouvilleDef_134 3 0 (.mul (.add (.mul (.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0 (MatrixLinearNs310 50 l))) (.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0 (matrix_linear_le_lem_1430 _)))) .abelian_heights_le_lem_14) (.coreArithmeticDef_56 (core_arithmetic_le_lem_3080 0 _)))).trans
    (polynomial_rings_le_lem_214 b (by omega) _)).trans (ack_mono_right _ (ack_mono_right _ (by have := add_lt_ack (6 + 1) n; omega)))
theorem polynomial_rings_le_lem_48 {s δ n : ℕ} (h : 3 ≤ s) (d : δ ≤ s) (l : n ≤ W (s + ack 7 s)) : ack 7 s * δ ^ n ≤ ack 8 s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  have a := (lt_ack_right 7 (m + 3)).le
  have w := (core_arithmetic_le_lem_3080 1 _).trans (matrix_linear_le_lem_1430 (T 1 (ack 7 (m + 3))))
  replace l := l.trans (submodule_abs_mem_lem_28 (tensorLiouvilleDef_134 1 0 (.add (.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0 a)) (.coreArithmeticDef_56 (core_arithmetic_le_lem_3080 0 _))) le_rfl))
  refine ((tensorLiouvilleDef_134 3 0 (.mul (.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0 w)) (.pow (.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0 (d.trans (a.trans w)))) (.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0 l))))).trans
    (polynomial_rings_le_lem_214 ((abelian_heights_eq_lem_142 (by omega) 3).comp (abelian_heights_eq_lem_200.comp (abelian_heights_eq_lem_142 (by omega) 1))) (by omega) _)).trans ?_
  rw [ack_succ_succ 7, ack_succ_succ 7, ack_succ_succ 7]
  exact ack_le_ack (by omega) (ack_le_ack (by omega) (ack_mono_right _ (by have := add_lt_ack (7 + 1) m; omega)))

end PolynomialRingsNs1198.Z
