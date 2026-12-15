import Proofs.CoreArithmetic.CombinatoricsGraphNs184MatrixSumEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.CombinatoricsGraphNs184
open Matrix L
open PolynomialRingsNs1684 (CoreArithmeticNs3878 matrixMatrixDef_106)
open W (coreArithmeticDef_224 IsPolynomialRingsNeZeroPred)
variable {D : PolynomialRingsNs280} {M N : ℕ}
def ConvexMeasureGenNs (D : PolynomialRingsNs280) : Subgroup (∀ l : CoreArithmeticInjNs2, PolynomialRingsNs2040 D.n l) where
  carrier := {a | ∀ M, 0 < M → ∃ q ∈ Q D, ∀ l : CoreArithmeticInjNs2, (a l)⁻¹ * convexMeasureDef_662 l q ∈ MatrixLinearNs2890 D M l}
  one_mem' _ _ := ⟨1, one_mem _, fun l => by simp⟩
  mul_mem' {a b} p q M m := by
    obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := q M m
    obtain ⟨N, n⟩ := core_arithmetic_exists_lem_1152 y
    obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := p (M * N ^ 2) (mul_pos m (pow_pos n.1 2))
    refine ⟨x * y, mul_mem x1 core_arithmetic_le_lem_1694, fun l => ?_⟩
    convert mul_mem (y2 l) (core_arithmetic_mem_of_norm_lem_8 n.1 (norm_iff_of_prime_lem_8 core_arithmetic_le_lem_1694 l) ((matrix_eq_lem_202 n.1).2 n l) (core_arithmetic_le_lem_5742 l)) using 1
    rw [map_mul, Pi.mul_apply]; group
  inv_mem' {a} p M m := by
    obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := p 1 one_pos
    obtain ⟨N, n⟩ := core_arithmetic_exists_lem_1152 y
    obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := p (M * N ^ 2) (mul_pos m (pow_pos n.1 2))
    refine ⟨x⁻¹, inv_mem x1, fun l => ?_⟩
    convert core_arithmetic_mem_of_norm_lem_8 n.1 (mul_mem (core_arithmetic_mem_lem_1248 (y2 l)) (inv_mem (norm_iff_of_prime_lem_8 core_arithmetic_le_lem_1694 l))) (one_mul (‖(N : ℚ_[l])‖⁻¹) ▸ norm_le_lem_362 (core_arithmetic_le_lem_5676 (y2 l))
      (matrix_linear_eq_lem_13756 ((matrix_eq_lem_202 n.1).2 n l)) one_pos.le (by positivity)) (inv_mem (core_arithmetic_le_lem_5742 l)) using 1
    rw [map_inv, Pi.inv_apply]; group
theorem core_arithmetic_le_of_prime_lem_100 (core_arithmetic_exists_lem_338 : IsArtinGaloisExistsPred356) (l : ℕ) [Fact l.Prime] : IsSubmoduleAbsExistsPred80 D.L ℚ_[l] ≤ G D.L ℚ_[l] := by
  obtain ⟨C, h⟩ := core_arithmetic_exists_lem_338 (D.n + 2)
  exact (h _ D.L _ (polynomialRingsDef_1212 l) _ ⟨le_rfl, (inv_mul_cancel₀ ((polynomialRingsDef_1212 l).ν.ne_zero (mul_ne_zero
    (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) (det_ne_zero_lem_14 D.mem)))).ge⟩).1
theorem core_arithmetic_le_lem_2862 (matrix_linear_eq_lem_1756 : E.IsMatrixLinearExistsPred252) (core_arithmetic_exists_lem_338 : IsArtinGaloisExistsPred356) (s : IsPolynomialRingsNeZeroPred D) (l : CoreArithmeticInjNs2) : IsSubmoduleAbsExistsPred80 D.L ℚ_[l] ≤ (ConvexMeasureGenNs D).comap (MonoidHom.mulSingle _ l) := by
  refine (Subgroup.closure_le _).2 fun g ⟨y, core_arithmetic_le_lem_1694, y2⟩ M m => ?_
  obtain ⟨p, core_arithmetic_ne_zero_lem_70, hp⟩ := Nat.exists_infinite_primes (l.1 + 3)
  haveI := Fact.mk hp
  have c : p.Coprime l := (Nat.coprime_primes hp l.2).2 (by omega)
  obtain ⟨e, M', d, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m.ne' l l.2.ne_one
  obtain ⟨B, constantZero, hB⟩ := (Set.finite_range fun x : Fin D.n × Fin D.n => g⁻¹.1 x.1 x.2).isBounded.exists_pos_norm_le
  have o := fin_place_log_lt_lem (p := l) (mul_pos m l.2.pos)
  obtain ⟨α, ⟨a1, ⟨j, a2⟩, a3⟩, polynomial_rings_le_lem_1128⟩ := matrix_linear_eq_lem_1756 D l (p * M') y (core_arithmetic_le_lem_4224 s) (mul_pos hp.pos (Nat.pos_of_mul_pos_left m))
    (c.mul_left (l.2.coprime_iff_not_dvd.2 d).symm) core_arithmetic_le_lem_1694 _ (div_pos o constantZero)
  obtain ⟨q, witt_subspace_eq_lem_336, rfl⟩ := core_arithmetic_exists_of_prime_coprime_lem p (by omega) a1 c (dvd_mul_right _ _) a3
  refine ⟨q, witt_subspace_eq_lem_336, fun l' => ?_⟩
  rw [MonoidHom.mulSingle_apply]
  obtain rfl | o' := eq_or_ne l' l
  · rw [Pi.mulSingle_eq_same]
    have t := MatrixLinearNs2280.mul (v := polynomialRingsDef_1212 l') (A := g⁻¹.1) (B := (convexMeasureDef_662 l' q).1 - g.1) (fun i j => hB _ ⟨(i, j), rfl⟩)
      (fun i j => (y2 ▸ polynomial_rings_le_lem_1128 i j :).le) constantZero.le (div_pos o constantZero).le
    rw [mul_div_cancel₀ _ constantZero.ne', mul_sub, g.inv_mul] at t
    exact matrix_linear_eq_lem_5284 (norm_nonneg _) (witt_subspace_le_of_fin_place_lem_78 _) (mul_mem (inv_mem (core_arithmetic_le_of_prime_lem_100 core_arithmetic_exists_lem_338 _ (Subgroup.subset_closure ⟨y, core_arithmetic_le_lem_1694, y2⟩))) (norm_iff_of_prime_lem_8 witt_subspace_eq_lem_336 _))
      (matrix_eq_lem_2668 t (norm_le_lem_882 (dvd_mul_right _ _))) (core_arithmetic_prop_of_matrix_lem_36 t o.le ((norm_le_lem_882 (dvd_mul_left _ _)).trans_lt Padic.norm_p_lt_one)
        (g⁻¹ * convexMeasureDef_662 l' q).mul_inv mvpoly_poly_matrix_le_lem_16)
  · have c' := (Nat.coprime_primes l'.2 l.2).2 fun e => o' (Subtype.ext e)
    have u := Padic.norm_natCast_eq_one_iff.2 c'
    rw [Pi.mulSingle_eq_of_ne o', inv_one, one_mul]
    exact matrix_linear_eq_lem_5284 (norm_nonneg _) (witt_subspace_le_of_fin_place_lem_78 _) (norm_iff_of_prime_lem_8 witt_subspace_eq_lem_336 _) (matrix_eq_lem_2668 (norm_prop_of_prime_coprime_lem a3 c') ((norm_le_lem_882 (dvd_mul_left _ _)).trans (by simp [u])))
      (matrix_eq_lem_2668 ((matrix_eq_lem_202 a2.1).2 a2 l').2 (by simp [u]))
theorem artin_galois_exists_lem_670 (matrix_linear_eq_lem_1756 : E.IsMatrixLinearExistsPred252) (core_arithmetic_exists_lem_338 : IsArtinGaloisExistsPred356) : CoreArithmeticNs1770 := fun D s T g M m a b => by
  refine (?_ : g ∈ ConvexMeasureGenNs D) M m
  induction T using Finset.induction_on generalizing g with
  | empty => exact (funext fun l => b l (by simp) : g = 1) ▸ one_mem _
  | insert l T n ih =>
    convert mul_mem (Subgroup.mem_comap.1 (core_arithmetic_le_lem_2862 matrix_linear_eq_lem_1756 core_arithmetic_exists_lem_338 s l (a l (by simp)))) (ih (Function.update g l 1)
      (fun l' c => by rw [Function.update_of_ne (by rintro rfl; exact n c)]; exact a l' (by simp [c]))
      fun l' c => by by_cases e : l' = l <;> [(subst e; simp); (rw [Function.update_of_ne e]; exact b l' (by simp [c, e]))]) using 1
    funext l'
    rw [Pi.mul_apply, MonoidHom.mulSingle_apply]
    obtain rfl | e := eq_or_ne l' l <;> simp [*]
end PureShimura.CoreArithmeticNs2568.CombinatoricsGraphNs184
