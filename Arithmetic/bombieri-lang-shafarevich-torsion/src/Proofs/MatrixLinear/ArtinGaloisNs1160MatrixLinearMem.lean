import Proofs.PolynomialRings.UniformBoundsMatrixLinearNs556
import Proofs.MatrixLinear.ArtinGaloisNs1604ComplexAnalytic6

set_option autoImplicit false
noncomputable section
namespace UniformBounds.ArtinGaloisNs1160
open Submodule Set ArtinGaloisNs1604
theorem matrix_linear_mem_lem_714 : UniformBounds.IsSubmoduleExistsPred64 := by
  intro Ω R _ _ _ _ M x θ core_arithmetic_exists_lem_50 x1 top τ _ δ V ρ hδ fg
  have o : 1 ∈ coreArithmeticDef_62 Ω x := subset_span x1
  obtain ⟨c, d, d0, d1, h⟩ := abs_sum_eq_lem_10 x rfl o top core_arithmetic_exists_lem_50 δ hδ fg
  refine ⟨3 * c * ρ, d ^ (3 * (ρ - 0)), pow_ne_zero _ d0, fun l => ⟨fun i => (coreArithmeticDef_62 Ω x ^ (3 * c * i)).map (LinearMap.mulLeft Ω (θ ^ l * d ^ (3 * (ρ - i)))), ?_, ?_, 1, matrix_linear_le_lem_2040 o _, mul_one _⟩⟩
  · rintro i hi v core_arithmetic_eq_lem_15176 _ ⟨u, hu, rfl⟩
    have e1 : 3 * (ρ - i) = 3 * (ρ - (i + 1)) + 3 := by omega
    have := h l (3 * (ρ - (i + 1))) (3 * c * i) v core_arithmetic_eq_lem_15176 u hu
    rw [← e1, ← Nat.mul_succ] at this
    exact this
  · rintro i hi _ ⟨u, hu, rfl⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
    have := Submodule.mul_mem_mul (mem_span_singleton_self (R := Ω) (θ ^ l)) (mvpolyPolyDef_182 o (complexAnalyticDef_6 (pm d1 (3 * (i + t - i))) hu) (j := 3 * c * (i + t)) (by rw [Nat.add_sub_cancel_left]; exact le_of_eq (by ring)))
    rw [← mul_assoc] at this
    exact this
end UniformBounds.ArtinGaloisNs1160
