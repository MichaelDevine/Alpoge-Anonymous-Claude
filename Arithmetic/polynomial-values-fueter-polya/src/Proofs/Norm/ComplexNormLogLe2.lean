module

public import Proofs.Matrix.MatrixComplexNormNeZero2
public import Proofs.Norm.ComplexNormLog

@[expose] public section

open UpperHalfPlane

open scoped MatrixGroups

noncomputable section

namespace aux_sym_3002

theorem log_sum_le_lem_2 {m : ℕ} (hm : 0 < m) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd)
    (hτ2 : τ.im ≤ 2) :
    ∑ x ∈ aux_sym_6642 m, iSupDef_5 (aux_sym_5569 x τ) ≤
      10 ^ 4 * ArithmeticFunction.sigma 1 m * Real.log (2 * m) := by
  classical
  have key : ∀ x ∈ aux_sym_6642 m, ∃ w : ℤ × ℤ, w ≠ 0 ∧
      iSupDef_5 (aux_sym_5569 x τ) * ‖(w.1 : ℂ) * (x.1 * τ + x.2.1) + w.2 * x.2.2‖ ^ 2 =
        m * τ.im := by
    intro x hx
    obtain ⟨c, e, hce, h⟩ := complex_norm_ne_zero_lem_6 hx τ
    exact ⟨(c, e), hce, h⟩
  choose! w hw0 hw using key
  have hpos : (0 : ℝ) < m * τ.im := mul_pos (by exact_mod_cast hm) τ.im_pos
  calc ∑ x ∈ aux_sym_6642 m, iSupDef_5 (aux_sym_5569 x τ)
      = ∑ x ∈ aux_sym_6642 m,
          m * τ.im / ‖((w x).1 : ℂ) * (x.1 * τ + x.2.1) + (w x).2 * x.2.2‖ ^ 2 := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have aux_sym_8036 : ‖((w x).1 : ℂ) * (x.1 * τ + x.2.1) + (w x).2 * x.2.2‖ ^ 2 ≠ 0 := by
          intro h0
          have := hw x hx
          rw [h0, mul_zero] at this
          exact hpos.ne' this.symm
        rw [eq_div_iff aux_sym_8036, hw x hx]
    _ ≤ 10 ^ 4 * ArithmeticFunction.sigma 1 m * Real.log (2 * m) :=
        complex_norm_le_lem_6 hm hτ hτ2 w hw0

end aux_sym_3002
