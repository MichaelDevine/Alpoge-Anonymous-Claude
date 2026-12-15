module

public import Proofs.MatrixLinear.CoreArithmeticNs1176NormNeZero
public import Proofs.CombinatoricsGraph.CoreArithmeticNs1176CombinatoricsGraphLe

@[expose] public section

open UpperHalfPlane

open scoped MatrixGroups

noncomputable section

namespace CoreArithmeticNs1176

theorem log_sum_le_lem_4 {m : ℕ} (hm : 0 < m) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd)
    (hτ2 : τ.im ≤ 2) :
    ∑ x ∈ coreArithmeticDef_1772 m, coreArithmeticDef_2598 (coreArithmeticDef_1466 x τ) ≤
      10 ^ 4 * ArithmeticFunction.sigma 1 m * Real.log (2 * m) := by
  classical
  have key : ∀ x ∈ coreArithmeticDef_1772 m, ∃ w : ℤ × ℤ, w ≠ 0 ∧
      coreArithmeticDef_2598 (coreArithmeticDef_1466 x τ) * ‖(w.1 : ℂ) * (x.1 * τ + x.2.1) + w.2 * x.2.2‖ ^ 2 =
        m * τ.im := by
    intro x hx
    obtain ⟨c, e, hce, h⟩ := norm_ne_zero_lem_26 hx τ
    exact ⟨(c, e), hce, h⟩
  choose! w hw0 hw using key
  have hpos : (0 : ℝ) < m * τ.im := mul_pos (by exact_mod_cast hm) τ.im_pos
  calc ∑ x ∈ coreArithmeticDef_1772 m, coreArithmeticDef_2598 (coreArithmeticDef_1466 x τ)
      = ∑ x ∈ coreArithmeticDef_1772 m,
          m * τ.im / ‖((w x).1 : ℂ) * (x.1 * τ + x.2.1) + (w x).2 * x.2.2‖ ^ 2 := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have coeff_ne_zero_of_val_lem : ‖((w x).1 : ℂ) * (x.1 * τ + x.2.1) + (w x).2 * x.2.2‖ ^ 2 ≠ 0 := by
          intro h0
          have := hw x hx
          rw [h0, mul_zero] at this
          exact hpos.ne' this.symm
        rw [eq_div_iff coeff_ne_zero_of_val_lem, hw x hx]
    _ ≤ 10 ^ 4 * ArithmeticFunction.sigma 1 m * Real.log (2 * m) :=
        log_norm_sum_le_lem hm hτ hτ2 w hw0

end CoreArithmeticNs1176
