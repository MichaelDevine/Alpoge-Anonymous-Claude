import Proofs.ConvexMeasure.CoreArithmeticNs3214Size
set_option autoImplicit false

open MvPolynomial
open scoped InnerProductSpace
namespace SmoothHypersurfaces.CoreArithmeticNs3214.EuclideanPlaneR2
variable {n : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

theorem matrix_linear_eq_lem_192 (M : ArtinGaloisNs80 n S) (h : M.ConvexMeasureStruct114) {u v : S} (hu : ∀ i, M.c i u = 0) (core_arithmetic_eq_lem_15176 : ∀ i, M.c i v = 0) (i : Fin n) (g g' : MatrixLinearNs2040 n) :
    ⟪M.m (X i * g') v, M.m g u⟫_ℂ = ⟪M.m g' v, M.m (pderiv i g) u⟫_ℂ := by
  have h1 : M.c (.inr i) (M.m g' v) = 0 := (LinearMap.congr_fun (h.cm i g').2.1.eq v).trans (by rw [Module.End.mul_apply, core_arithmetic_eq_lem_15176, map_zero])
  rw [map_mul, M.prop_fld_1412, Module.End.mul_apply, LinearMap.add_apply, h1, add_zero, (M.alg.adj _).symm, ← (h.cm i g).1, LinearMap.sub_apply,
    Module.End.mul_apply, Module.End.mul_apply, hu, map_zero, sub_zero]

theorem split (α : Fin n →₀ ℕ) (i : Fin n) (h : α i ≠ 0) : ∃ α', α = α' + Finsupp.single i 1 :=
  ⟨_, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h))).symm⟩

theorem prod_eq_lem_2 (α : Fin n →₀ ℕ) (i : Fin n) : (monomial (α + Finsupp.single i 1) 1 : MatrixLinearNs2040 n) = X i * monomial α 1 := by
  rw [monomial_add_single, pow_one, mul_comm]

theorem computable_abs_exists_lem (α : Fin n →₀ ℕ) (i : Fin n) :
    ∏ j, (((α + Finsupp.single i 1 : Fin n →₀ ℕ) j).factorial : ℂ) = (α + Finsupp.single i 1 : Fin n →₀ ℕ) i * ∏ j, ((α j).factorial : ℂ) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finsupp.add_apply, Finsupp.single_eq_same,
    Nat.factorial_succ, Nat.cast_mul, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun j hj => by rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero]

theorem deg_prod_eq_lem (M : ArtinGaloisNs80 n S) (h : M.ConvexMeasureStruct114) {u v : S} (hu : ∀ i, M.c i u = 0) (core_arithmetic_eq_lem_15176 : ∀ i, M.c i v = 0) (k : ℕ) : ∀ α β : Fin n →₀ ℕ, β.degree = k →
    ⟪M.m (monomial β 1) v, M.m (monomial α 1) u⟫_ℂ = (if α = β then ∏ i, ((α i).factorial : ℂ) else 0) * ⟪v, u⟫_ℂ := by
  induction k with
  | zero =>
    intro α β e
    obtain rfl := (Finsupp.degree_eq_zero_iff β).1 e
    by_cases z : α = 0
    · simp [z]
    · obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 z
      obtain ⟨α', rfl⟩ := split α i hi
      rw [prod_eq_lem_2, ← inner_conj_symm, matrix_linear_eq_lem_192 M h core_arithmetic_eq_lem_15176 hu, ite_eq_right z]
      simp
  | succ k ih =>
    intro α β e
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (show β ≠ 0 by rintro rfl; simp at e)
    obtain ⟨β', rfl⟩ := split β i hi
    have e1 : pderiv i (monomial α 1 : MatrixLinearNs2040 n) = (α i : ℂ) • monomial (α - Finsupp.single i 1) 1 := by
      rw [pderiv_monomial, smul_monomial, one_mul, smul_eq_mul, mul_one]
    rw [prod_eq_lem_2, matrix_linear_eq_lem_192 M h hu core_arithmetic_eq_lem_15176, e1, map_smul, LinearMap.smul_apply, inner_smul_right, ih _ β' (by simpa using e), ← mul_assoc]
    congr 1
    by_cases z : α i = 0
    · rw [z, Nat.cast_zero, zero_mul, ite_eq_right]
      rintro rfl
      exact hi z
    · obtain ⟨α', rfl⟩ := split α i z
      simp only [add_tsub_cancel_right, add_left_inj, computable_abs_exists_lem, mul_ite, mul_zero]

end SmoothHypersurfaces.CoreArithmeticNs3214.EuclideanPlaneR2

theorem SmoothHypersurfaces.CoreArithmeticNs3214.core_arithmetic_eq_lem_12156 : SmoothHypersurfaces.CoreArithmeticNs3214.CoreArithmeticNs134 → SmoothHypersurfaces.CoreArithmeticNs3214.IsProdEqZeroPred2 := fun h n S _ _ M α β _ _ hu core_arithmetic_eq_lem_15176 => SmoothHypersurfaces.CoreArithmeticNs3214.EuclideanPlaneR2.deg_prod_eq_lem M (h n S M) hu core_arithmetic_eq_lem_15176 _ α β rfl
