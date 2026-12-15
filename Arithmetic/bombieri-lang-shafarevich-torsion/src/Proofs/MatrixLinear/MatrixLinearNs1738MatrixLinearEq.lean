import Proofs.PolynomialRings.UniformBoundsCoreArithmeticNs812
import Proofs.MatrixLinear.MatrixLinearNs1738TensorPower

set_option autoImplicit false
noncomputable section
namespace UniformBounds.MatrixLinearNs1738
open Submodule Set

theorem matrix_linear_eq_lem_2380 (matrix_linear_eq_lem_1048 : UniformBounds.IsSubmoduleSubsetPred) : UniformBounds.IsSubmoduleExistsPred38 := by
  intro F K S β σ κ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s ξ y D Δ hs h1 h2 M x Ψ a m n g lam W matrixLinearDef_184 ⟨hy, top, b, l, X, e, h, δ, ch, polynomial_rings_iff_lem_290⟩ hW matrixDef_896
  obtain ⟨N, polynomial_rings_iff_lem_290⟩ := polynomial_rings_iff_lem_290 ((l + 1) * (m * W) + W + W * l * m)
  have st := matrix_linear_eq_lem_1048 F K S β σ κ s ξ y D Δ hs h1 h2 M x Ψ a
  have z : ∀ c, span F (range x) ^ c ≤ (Ψ 0 c).comap (IsScalarTower.toAlgHom F K S).toLinearMap := fun c => by
    induction c with
    | zero => rw [pow_zero]; exact Submodule.one_le.2 (show algebraMap K S 1 ∈ Ψ 0 0 by rw [map_one]; exact matrixLinearDef_184.one.1)
    | succ c ih =>
      rw [pow_succ]
      refine Submodule.mul_le.2 fun u hu v core_arithmetic_eq_lem_15176 => ?_
      have a1 : algebraMap K S u ∈ Ψ 0 c := ih hu
      have a2 : algebraMap K S v ∈ Ψ 0 1 :=
        (span_le (p := (Ψ 0 1).comap (IsScalarTower.toAlgHom F K S).toLinearMap)).2 (by rintro _ ⟨i, rfl⟩; exact matrixLinearDef_184.one.2 i) core_arithmetic_eq_lem_15176
      change algebraMap K S (u * v) ∈ Ψ (0 + 0) (c + 1)
      rw [map_mul]
      exact matrixLinearDef_184.mul 0 c 0 1 (Submodule.mul_mem_mul a1 a2)
  refine ⟨(l + 1) * (m * W) + W + W * l * m + N, fun J f hf => ?_⟩
  have := matrix_linear_prop_of_matrix_lem (fun w => (Ψ w ((l + 1) * (m * W) + W + W * l * m + N)).comap (IsScalarTower.toAlgHom F K S).toLinearMap) (V := span F (range x)) (G := span F (range g))
    (X := X) (E := fun i => ∏ j, e i j ^ (δ i j / W)) (L := fun i => matrixLinearDef_900 D (e i) (h i)) (a := a) (p := l + 1) (q := lam + 1) (m := m) (W := W) (r := W * l) (N := N)
    (fun i ρ w c H v core_arithmetic_eq_lem_15176 => by
      have := st (X i) l (e i) (h i) (δ i) lam W ρ w c _ matrixLinearDef_184 hy top (ch i).1 (ch i).2.1 hW matrixDef_896 H 0 (fun _ => zero_le_one) v core_arithmetic_eq_lem_15176
      simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one] at this
      exact this)
    (fun i => div_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => (ch i).1.ne.2 j) (ch i).2.1) (Finset.prod_ne_zero_iff.2 fun k _ => by
      obtain ⟨A, hA⟩ := (ch i).1.mon.2 k
      rw [hA]
      exact Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ ((ch i).1.ne.2 j)))
    (fun i f hf => (span_le (p := (span F (range x)).comap (LinearMap.mulLeft F (X i / matrixLinearDef_900 D (e i) (h i) ^ m)))).2 (by
      rintro _ ⟨j, rfl⟩
      change X i / matrixLinearDef_900 D (e i) (h i) ^ m * g j ∈ span F (range x)
      rw [div_mul_eq_mul_div]
      exact subset_span ((ch i).2.2 j)) hf)
    (fun i => by
      have := prod_eq_lem_2 (V := span F (range x)) hW (δ i) (ch i).1.ne.2 (subset_span (ch i).1.mem.1) fun j => subset_span ((ch i).1.mem.2 j)
      rw [← (ch i).1.mon.1] at this
      exact this)
    polynomial_rings_iff_lem_290 (z _) J f hf 1 (by simpa only [one_pow] using Submodule.pow_mem_pow (span F (range x)) (subset_span (hy (mem_insert 1 _))) ((l + 1) * (m * W) + W + W * l * m + N))
  rw [mul_one] at this
  exact this

end UniformBounds.MatrixLinearNs1738
