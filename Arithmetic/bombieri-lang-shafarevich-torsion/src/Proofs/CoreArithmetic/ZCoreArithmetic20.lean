import Proofs.CoreArithmetic.MCoreArithmeticEqPart3
import Proofs.CoreArithmetic.PCoreArithmeticNe
import Proofs.PolynomialRings.KPolynomialRingsEq
import Proofs.MatrixLinear.MatrixLinearNs540AbsSumLe
import Proofs.MatrixLinear.MatrixLinearNs2610MatrixLinearEqPart2
import Proofs.MatrixLinear.MatrixLinearNs728MvpolyPolyEqPart2
import Proofs.CoreArithmetic.MatrixLinearNs2554MatrixLinearNot
set_option autoImplicit false

namespace CoreArithmeticNs1970.Z
open MatrixLinearNs2554 MatrixLinearNs2554.Z PolynomialRingsNs1172 PolynomialRingsNs1172.C Function Matrix
attribute [local irreducible] absDef_436
theorem coreArithmeticDef_20 {k b c d w m G ω : ℝ} (linear_recurrence_eq_lem_486 : 1 ≤ k) (x0 : 0 ≤ b * c) (d1 : 1 ≤ d) (m1 : 1 ≤ m) (polynomial_rings_lt_lem_158 : 0 ≤ w) (prop_fld_754 : 0 ≤ ω) (c1 : 4 * (k * k * (b * c) * d) ≤ m)
    (c2 : m * (w + 1) ≤ G) : b * (c * ((d * (k * (G * ω)) + w * ω) / m + ω)) ≤ G * ω / k := by
  have m0 := one_pos.trans_le m1
  have linear_recurrence_eq_lem_476 := one_pos.trans_le linear_recurrence_eq_lem_486
  have MatrixLinearNs1222 : 0 ≤ G := le_trans (by positivity) c2
  have a0 := mul_nonneg linear_recurrence_eq_lem_476.le x0
  have a1 : k * (b * c) ≤ k * (b * c) * (k * d) := le_mul_of_one_le_right a0 (one_le_mul_of_one_le_of_one_le linear_recurrence_eq_lem_486 d1)
  have a2 : w + m ≤ G := le_trans (by linarith [le_mul_of_one_le_left polynomial_rings_lt_lem_158 m1]) c2
  have a3 : k * (b * c) * (d * (k * G) + w + m) ≤ G * m := by
    linarith [mul_le_mul_of_nonneg_right c1 MatrixLinearNs1222, mul_le_mul a1 a2 (add_nonneg polynomial_rings_lt_lem_158 m0.le) (a0.trans a1), mul_nonneg MatrixLinearNs1222 m0.le]
  rw [le_div_iff₀ linear_recurrence_eq_lem_476, div_add' _ _ _ m0.ne', ← mul_div_assoc, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ m0]
  linarith [mul_le_mul_of_nonneg_right a3 prop_fld_754]
theorem core_arithmetic_eq_lem_11266 (f : ℕ → ℕ) (x : ℕ) : f^[3] x = f (f (f x)) := rfl
theorem det_exists_lem_12 (f : ℕ → ℕ) (x : ℕ) : f^[4] x = f (f (f (f x))) := rfl
theorem det_exists_lem_6 [MatrixLinearNs16] (artin_galois_exists_lem_806 : IsArtinGaloisExistsPred554) (core_arithmetic_ne_zero_lem_70 : MatrixLinearNs1854) (cr : CoreArithmeticNs3844) (en : IsPolynomialRingsEqPred1350) {M κ δ k G : ℕ} {D : PolynomialRingsNs2078 M κ δ} (o : D.ConvexMeasureSitesNs2 k G) (IsMatrixLinearLePred76 : D.CombinatoricsGraphNs978) (a : W (core_arithmetic_eq_of_matrix_lem_476 k) ≤ G)
    (lo : D.AbelianHeightsNs112 1 (k * (G * MatrixLinearNs16.ω))) : ∃ g, g.det ≠ 0 ∧ D.AbelianHeightsNs112 g (G * MatrixLinearNs16.ω / k) := by
  obtain ⟨J, matrix_eq_zero_lem_168⟩ : ∃ x, x = W^[3 * T 42 k] k := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ x, x = W (W (W (W J))) := ⟨_, rfl⟩
  have a2 : k ≤ J := matrix_eq_zero_lem_168 ▸ mono_le_lem_36 (Nat.zero_le _) le_rfl
  have a3 : J ≤ u := ((matrix_linear_le_lem_1430 J).trans ((matrix_linear_le_lem_1430 _).trans ((matrix_linear_le_lem_1430 _).trans (matrix_linear_le_lem_1430 _)))).trans_eq hu.symm
  have polynomial_rings_le_lem_1128 := matrix_linear_le_lem_1430 u
  have a0 : u ≤ core_arithmetic_eq_of_matrix_lem_476 k := by
    rw [hu, matrix_eq_zero_lem_168]
    exact ((iterate_add_apply W 4 (3 * T 42 k) k).trans (det_exists_lem_12 W _)).ge.trans (mono_le_lem_36 (tensorLiouvilleDef_134 2 42 (Le.add Le.abelian_heights_le_lem_14 (Le.mul Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 le_rfl)))) le_rfl)
  have polynomial_rings_le_lem_1056 := (submodule_abs_mem_lem_28 a0).trans a
  have abelianHeightsDef_260 := MatrixLinearNs16.one
  have polynomial_rings_lt_lem_158 := one_pos.trans_le abelianHeightsDef_260
  have linear_recurrence_eq_lem_500 : 1 ≤ k := by have := o.le; have := D.two; omega
  have linear_recurrence_eq_lem_486 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 linear_recurrence_eq_lem_500
  have PolynomialRingsNs994 : (1 : ℝ) ≤ k * (G * MatrixLinearNs16.ω) := one_le_mul_of_one_le_of_one_le linear_recurrence_eq_lem_486 (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (by omega)) abelianHeightsDef_260)
  obtain ⟨j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, ⟨artin_galois_le_lem_818⟩⟩ := artin_galois_exists_lem_806 _ _ _ D _ _ o ((MatrixLinearNs310 40 (a2.trans a3)).trans polynomial_rings_le_lem_1056) _ (fun x => W (W (T 95 x))) PolynomialRingsNs994 lo
    (fun _ _ h => submodule_abs_mem_lem_28 (submodule_abs_mem_lem_28 (core_arithmetic_le_lem_3260 le_rfl h))) fun x => (core_arithmetic_le_lem_3260 (by omega) le_rfl).trans ((matrix_linear_le_lem_1430 _).trans (matrix_linear_le_lem_1430 _))
  replace core_arithmetic_eq_lem_9840 := (core_arithmetic_eq_lem_9840.trans (abs_le_of_mono_lem_12 (c := 3) submodule_abs_mem_lem_28 (fun x => (submodule_abs_mem_lem_28 (submodule_abs_mem_lem_28 (MatrixLinearNs310 95 (le_refl x)))).trans_eq (core_arithmetic_eq_lem_11266 W x).symm) _ _)).trans matrix_eq_zero_lem_168.ge
  have mvpoly_poly_eq_lem_1986 : W (W (W (T 95 j))) ≤ u := hu ▸ submodule_abs_mem_lem_28 (submodule_abs_mem_lem_28 (submodule_abs_mem_lem_28 (MatrixLinearNs310 95 core_arithmetic_eq_lem_9840)))
  have polynomial_rings_eq_lem_4406 := (matrix_linear_le_lem_1430 _).trans (matrix_linear_le_lem_1430 (W (T 95 j)))
  have polynomial_rings_eq_lem_3516 := matrix_linear_le_lem_1430 (W (W (T 95 j)))
  have polynomial_rings_exists_lem_690 : T 50 j ≤ T 95 j := core_arithmetic_le_lem_3260 (by omega) le_rfl
  have core_arithmetic_le_lem_4402 := core_arithmetic_le_lem_3080 40 k
  have val_fld_2500 := core_arithmetic_le_lem_3080 50 j
  have val_fld_2352 : 65536 ≤ T 95 j := core_arithmetic_le_lem_6122 _ _
  obtain ⟨core_arithmetic_ne_zero_lem_632⟩ := core_arithmetic_ne_zero_lem_70 _ _ _ D _ _ o _ j _ _ _ core_arithmetic_le_lem_4402 mvpolyPolyDef_950 polynomial_rings_exists_lem_690 le_rfl (by omega) PolynomialRingsNs994 lo artin_galois_le_lem_818
  have c1 : 4 * (k * k * (T 40 (T 50 j) * T 20 (T 50 j)) * T 7 (T 40 k)) ≤ T 95 j := tensorLiouvilleDef_134 4 91 (Le.mul Le.abelian_heights_le_lem_14
    ((((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 91 (core_arithmetic_le_lem_4402.trans mvpolyPolyDef_950))).mul (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 91 (core_arithmetic_le_lem_4402.trans mvpolyPolyDef_950)))).mul ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_1384 91 le_rfl)).mul (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_1384 91 le_rfl)))).mul
      (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_3260 (by omega) mvpolyPolyDef_950))))
  have c2 : T 95 j * (W (W (T 95 j)) + 1) ≤ G :=
    (((tensorLiouvilleDef_134 2 0 ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0 polynomial_rings_eq_lem_4406)).mul ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_3080 0 _)).add Le.abelian_heights_le_lem_14)) le_rfl).trans (MatrixLinearNs310 _ le_rfl)).trans mvpoly_poly_eq_lem_1986).trans (polynomial_rings_le_lem_1128.trans polynomial_rings_le_lem_1056)
  obtain ⟨A, B, Y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172, IsWittSubspaceLtPred50, h_eventually_hyp_96⟩ := cr _ _ _ D _ _ o _ _ _ _ (by omega) (by omega) ((core_arithmetic_le_lem_1384 33 (tensorLiouvilleDef_134 2 0 (((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 (x := u) 0)).add
    (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0))).add (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0 mvpoly_poly_eq_lem_1986))) le_rfl)).trans ((MatrixLinearNs310 33 le_rfl).trans polynomial_rings_le_lem_1056)) (by positivity) core_arithmetic_ne_zero_lem_632
  have p : ∀ a x, (1 : ℝ) ≤ (T a x : ℕ) := fun a x => Nat.one_le_cast.2 (le_trans (by norm_num) (core_arithmetic_le_lem_6122 a x))
  replace c1 := (Nat.cast_le (α := ℝ)).2 c1
  replace c2 := (Nat.cast_le (α := ℝ)).2 c2
  push_cast at c1 c2
  obtain ⟨g, g1, g2⟩ := en _ _ _ D _ _ o (T 50 j) _ (by omega) ((le_add_of_nonneg_left (by positivity)).trans
    (le_mul_of_one_le_left (by positivity) (p 20 (T 50 j)))) IsMatrixLinearLePred76 ⟨A, B, Y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172, IsWittSubspaceLtPred50, fun x h => ⟨(h_eventually_hyp_96 x h).1, fun a z t =>
      ((h_eventually_hyp_96 x h).2 a z t).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl abelianHeightsDef_260) (Nat.cast_nonneg _))⟩⟩
  exact ⟨g, g1, fun z hz => (g2 z hz).trans (coreArithmeticDef_20 linear_recurrence_eq_lem_486 (by positivity) (p _ _) (p _ _) (Nat.cast_nonneg _) polynomial_rings_lt_lem_158.le c1 c2)⟩
end CoreArithmeticNs1970.Z
