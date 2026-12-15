import Proofs.MatrixLinear.LocMatrixDetInj

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_7496 : IsMatrixLinearEqPred1834 := by
  intro T L Ω F _ _ _ _ _ _ t₀ hB X b S M hM β a h
  have hC := T.matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem
  have polynomial_rings_eq_of_inj_prod_lem := T.loc.val_fld_4610 L Ω F t₀ hB X b
  obtain ⟨u, u0, u1, -, core_arithmetic_eq_lem_20322⟩ := (T.matrix_linear_eq_lem_7804.form.val_fld_4822 L Ω F t₀ hB X b S M hM β 1 (X.D a)).2.2.2
  have e := core_arithmetic_eq_lem_20322 (by
    rw [ComplexAnalyticNs64.val_le_lem_110, zpow_one]
    exact ((polynomial_rings_eq_of_inj_prod_lem.1 _ _ (polynomial_rings_eq_of_inj_prod_lem.2 S M.toCoreArithmeticNs3360 hM.toCoreArithmeticNs1792 _).1).2 a).trans h.2.1)
  rw [zpow_one, zpow_one, mul_comm, T.loc.val_fld_5176 L Ω F t₀ hB X b S M hM _ a h.2.1] at e
  obtain ⟨matrixLinearDef_936, g1⟩ := (T.loc.skel L S).2.2.1 β
  rw [(T.loc.skel L S).2.1] at g1
  rw [e]
  refine ⟨fun h1 => ?_, fun hn h1 => ?_⟩
  · have d0 : (S.X β.1).D (M.red β.1 a) ≠ 0 :=
      (S.X β.1).matrix_linear_ne_zero_lem_434 hC.val_fld_270 hC.val_fld_2444 hC.val_fld_2134 β.2 h1
    refine ⟨mul_ne_zero (mul_ne_zero d0 matrixLinearDef_936) u0, ?_⟩
    rw [hC.val_eq_lem_308 _ _ _ _ _ (mul_ne_zero d0 matrixLinearDef_936) u0, hC.val_eq_lem_308 _ _ _ _ _ d0 matrixLinearDef_936, u1, g1, hC.val_fld_2682 _ _ _ _ _ h1]
    split_ifs <;> simp
  · obtain ⟨-, -, -, -, c1, c2, -, -, matrix_linear_eq_lem_12938, -⟩ := T.matrix_linear_eq_lem_7804.val_fld_4356 L _ (S.X β.1) β.2 _ (β.2.matrix_linear_exists_lem_1188 hC.val_fld_3306)
    have := (matrix_linear_eq_lem_12938 1 1 ((S.X β.1).D (M.red β.1 a))).mpr ((c1 _ _).mpr fun l hl => by
      rw [zpow_one, c2, (c1 2 _).mp h1 _ (by omega), mul_zero])
    rw [if_pos hn] at g1
    exact β.2.sum_mem_lem_1812 (by omega) (β.2.matrix_linear_le_lem_176 hC.val_eq_lem_308 (β.2.matrix_linear_le_lem_176 hC.val_eq_lem_308 this (.inr g1.ge)) (.inr u1.ge))

end Arithmetic2.Parshin.Loc
