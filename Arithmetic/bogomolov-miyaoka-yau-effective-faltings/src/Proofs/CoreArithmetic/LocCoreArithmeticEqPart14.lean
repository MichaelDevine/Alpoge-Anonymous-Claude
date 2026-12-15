import Proofs.MatrixLinear.LocMatrixDetInj

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_17184 : IsMatrixLinearEqPred1216 := by
  intro T hI L Ω F _ _ _ _ _ _ t₀ hB X b S M hM β
  have hC := T.matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem
  have matrixLinearDef_1292 := T.matrix_linear_eq_lem_7804.form.val_fld_4822 L Ω F t₀ hB X b S M hM β 1
  have polynomial_rings_eq_of_inj_prod_lem := T.loc.val_fld_4610 L Ω F t₀ hB X b
  have val_le_lem_110 : ∀ i a, M.val_le_lem_110 X 1 i (X.D a) ≤ M.v i a := fun i a => by
    rw [ComplexAnalyticNs64.val_le_lem_110, zpow_one]
    exact (polynomial_rings_eq_of_inj_prod_lem.1 _ _ (polynomial_rings_eq_of_inj_prod_lem.2 S M.toCoreArithmeticNs3360 hM.toCoreArithmeticNs1792 i).1).2 a
  simp only [zpow_one] at matrixLinearDef_1292
  have h1 : ∀ a ∈ M.ring hC β, M.gen X β * X.D a ∈ M.ring hC β := fun a h => by
    refine ⟨fun x hx => ?_, by rw [mul_comm, (matrixLinearDef_1292 _).1]; exact (val_le_lem_110 _ a).trans h.2.1,
      by rw [mul_comm, (matrixLinearDef_1292 _).2.1]; exact (val_le_lem_110 _ a).trans h.2.2⟩
    obtain ⟨-, -, -, -, c1, c2, -, -, matrix_linear_eq_lem_12938, -⟩ := T.matrix_linear_eq_lem_7804.val_fld_4356 Ω F X x _ (x.matrix_linear_exists_lem_1188 hC.val_fld_3306)
    have := (matrix_linear_eq_lem_12938 1 0 (X.D a)).mpr ((c1 _ _).mpr fun l hl => by
      rw [zpow_one, c2]
      rcases (show l + 1 = 0 ∨ l + 1 < 0 by omega) with h' | h'
      · simp [h']
      · rw [(c1 0 a).mp (h.1 x hx) _ h', mul_zero])
    simpa using x.matrix_linear_le_lem_176 hC.val_eq_lem_308 (.inr ((T.loc.complex_analytic_eq_lem_98 L Ω F t₀ hB X b S M hM β).1 x hx).ge) this
  refine fun a h => ⟨h1 a h, fun hn => ?_⟩
  obtain ⟨e, -, u, hu, v, core_arithmetic_eq_lem_15176, rfl⟩ := (T.loc.split L Ω F t₀ hB X b S M hM β).2 a h
  have g1 : ∀ γ ∈ S.convexMeasureDef_14, M.gen X γ * X.D (M.par γ) = M.par γ := fun γ h => by
    have := (T.val_fld_6154 L Ω F t₀ hB X b S M hM).1.1.ne γ
    rw [Pi.inv_apply, ComplexAnalyticNs64.gen, if_pos h] at this
    rw [ComplexAnalyticNs64.gen, if_pos h, div_mul_cancel₀ _ fun h' => this (by simp [h'])]
  have g2 := g1 _ (S.artin_galois_ne_zero_lem_92.mpr hn)
  rw [(T.loc.val_fld_974 L Ω F t₀ hB X b S M hM β hn).1] at g2
  refine ⟨_, add_mem (h1 u hu) hu, _, sub_mem (h1 v core_arithmetic_eq_lem_15176) core_arithmetic_eq_lem_15176, ?_⟩
  simp only [map_add, X.D.map_algebraMap, X.D.leibniz, smul_eq_mul]
  linear_combination u * g1 β hn - v * g2

end Arithmetic2.Parshin.Loc
