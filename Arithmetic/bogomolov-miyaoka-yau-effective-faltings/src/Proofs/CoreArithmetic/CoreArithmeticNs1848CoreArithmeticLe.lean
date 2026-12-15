import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticNs1656
import Proofs.CoreArithmetic.CoreArithmeticNs1714CoreArithmetic884

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
open Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.TensorLiouvilleTellNs Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714

namespace CoreArithmeticNs1544

theorem core_arithmetic_le_lem_1330 {A G' : ℕ → ℕ} (hG' : ∀ b, jump^[8] A b ≤ G' b) (b : ℕ) :
    jump^[4] (jump^[4] A) b ≤ G' b := by
  rw [← Function.iterate_add_apply]
  exact hG' b

theorem core_arithmetic_prop_lem_2008 {G : ℕ → ℕ} (h : CoreArithmeticNs3170 G) (loc : CoreArithmeticNs3494 G Local2) (tower : CoreArithmeticNs3956 G) :
    CoreArithmeticNs3494 (jump^[4] G) WittSubspacePointNs2 := fun G' hG' => by
  obtain ⟨⟨la, -, -, ta, -⟩, -, -, -, -, -, -, -, -, -, -, -, core_arithmetic_eq_lem_17194, -⟩ := loc _ fun _ => le_rfl
  have top : ∀ b, (jump^[3] G)^[99 ^ (0 + 1)] b ≤ G' b := fun b =>
    ((h.abs_le_lem_2052 3).core_arithmetic_le_lem_926 (by norm_num) b).trans (by
      rw [← Function.iterate_succ_apply' jump 3 G]
      exact hG' b)
  exact core_arithmetic_prop_lem_962.val_fld_6622 core_arithmetic_prop_lem_884.mono core_arithmetic_prop_lem_962.base core_arithmetic_prop_lem_962.minpoly core_arithmetic_eq_lem_13762.tangent _ _ _ _
    (core_arithmetic_prop_lem_648 h 0 top) la ta core_arithmetic_eq_lem_17194 tower (core_arithmetic_eq_lem_6000 core_arithmetic_prop_lem_962 h loc)

end CoreArithmeticNs1544

theorem core_arithmetic_eq_lem_19378 (tower : IsCoreArithmeticEqPred784) : CoreArithmeticNs1544 := fun A base G' hG' => by
  have hA : CoreArithmeticNs3170 A := base.1
  have loc : CoreArithmeticNs3494 (jump^[4] A) Local2 := core_arithmetic_eq_lem_15268 hA base.2.2.1 4
  exact CoreArithmeticNs1544.core_arithmetic_prop_lem_2008 (hA.abs_le_lem_2052 4) loc (tower A base _ fun _ => le_rfl) G'
    (CoreArithmeticNs1544.core_arithmetic_le_lem_1330 hG')

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
