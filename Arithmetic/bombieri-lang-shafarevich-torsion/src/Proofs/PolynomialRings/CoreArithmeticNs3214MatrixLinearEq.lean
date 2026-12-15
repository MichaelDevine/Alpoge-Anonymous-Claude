import Proofs.ConvexMeasure.CoreArithmeticNs3214Size
set_option autoImplicit false

noncomputable section
open MvPolynomial
open scoped InnerProductSpace

namespace SmoothHypersurfaces.CoreArithmeticNs3214
namespace CoreArithmeticNs124
variable {n : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {U U' V V' W W' : Module.End ℂ S}

theorem matrix_linear_eq_of_mvpoly_poly_lem_8 (h : MatrixLinearNs42 U V) (h' : MatrixLinearNs42 U V') : V = V' :=
  LinearMap.ext fun v => ext_inner_left ℂ fun u => (h u v).symm.trans (h' u v)

theorem add (h : MatrixLinearNs42 U U') (h' : MatrixLinearNs42 V V') : MatrixLinearNs42 (U + V) (U' + V') := fun u v => by
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, h, h']

theorem core_arithmetic_prop_lem_12 (h : MatrixLinearNs42 U U') (h' : MatrixLinearNs42 V V') : MatrixLinearNs42 (U - V) (U' - V') := fun u v => by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right, h, h']

theorem smul (a : ℂ) (h : MatrixLinearNs42 U U') : MatrixLinearNs42 (a • U) (starRingEnd ℂ a • U') := fun u v => by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right, h]

theorem mul (h : MatrixLinearNs42 U U') (h' : MatrixLinearNs42 V V') : MatrixLinearNs42 (U * V) (V' * U') := fun u v => (h (V u) v).trans (h' u (U' v))

theorem matrix_linear_le_of_matrix_lem_2 (h : MatrixLinearNs42 U U') (h' : MatrixLinearNs42 V V') (h'' : MatrixLinearNs42 W W') (e : U * V - V * U = W) : V' * U' - U' * V' = W' :=
  matrix_linear_eq_of_mvpoly_poly_lem_8 (e ▸ core_arithmetic_prop_lem_12 (mul h h') (mul h' h)) h''

theorem matrix_linear_mem_lem_14 (h : MatrixLinearNs42 U U') (h' : MatrixLinearNs42 V V') (c : Commute U V) : Commute U' V' :=
  matrix_linear_eq_of_mvpoly_poly_lem_8 (mul h' h) (c.eq ▸ mul h h')

theorem matrixNormSumDef (h : MatrixLinearNs42 U U') (u : S) : ((‖U u‖ ^ 2 : ℝ) : ℂ) = ⟪u, (U' * U) u⟫_ℂ := by
  rw [Complex.ofReal_pow]
  exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (U u)).symm.trans (h u (U u))

theorem mvpoly_poly_abs_eq_lem (h : MatrixLinearNs42 U U') (c : Commute U U') (u : S) : ‖U' u‖ = ‖U u‖ := by
  have e := matrixNormSumDef h.symm u
  rw [c.eq, ← matrixNormSumDef h u, Complex.ofReal_inj] at e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e

theorem poly_tot_deg_mem_of_mvpoly_lem (h : MatrixLinearNs42 U U') (e : U * U' + U' * U = 1) (u : S) : ‖U u‖ ≤ ‖u‖ ∧ ‖U' u‖ ≤ ‖u‖ := by
  have a : ‖U' u‖ ^ 2 + ‖U u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← Complex.ofReal_inj, Complex.ofReal_add, matrixNormSumDef h u, matrixNormSumDef h.symm u, ← inner_add_right, ← LinearMap.add_apply, e, Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
  exact ⟨abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖U' u‖]) (norm_nonneg u) |>.2, abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖U u‖]) (norm_nonneg u) |>.2⟩

theorem deriv_sum_eq_of_coeff_lem (m : MatrixLinearNs2040 n →ₐ[ℂ] Module.End ℂ S) (i : Fin n) (h : ∀ j, U * m (X j) - m (X j) * U = if i = j then 1 else 0) (g : MatrixLinearNs2040 n) :
    U * m g - m g * U = m (pderiv i g) := by
  induction g using MvPolynomial.induction_on with
  | C a => rw [pderiv_C, map_zero, algHom_C, Algebra.commutes, sub_self]
  | add p q hp hq => rw [map_add, map_add, map_add, ← hp, ← hq]; noncomm_ring
  | mul_X p j hp =>
    have e : m (pderiv i (X j)) = U * m (X j) - m (X j) * U := by
      rw [h]
      split_ifs with q
      · rw [q, pderiv_X_self, map_one]
      · rw [pderiv_X_of_ne (Ne.symm q), map_zero]
    rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, ← hp, e]
    noncomm_ring

theorem polynomialRingsDef_124 (m : MatrixLinearNs2040 n →ₐ[ℂ] Module.End ℂ S) (h : ∀ j, Commute U (m (X j))) (g : MatrixLinearNs2040 n) : Commute U (m g) := by
  induction g using MvPolynomial.induction_on with
  | C a => rw [algHom_C]; exact (Algebra.commutes a U).symm
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | mul_X p j hp => rw [map_mul]; exact hp.mul_right (h j)
end CoreArithmeticNs124

open CoreArithmeticNs124 in
theorem convex_measure_eq_lem_6496 : CoreArithmeticNs134 := by
  intro n S _ _ M
  have ad := M.alg.adj
  have matrix_eq_lem_2602 := M.artin_galois_exists_lem_864
  have primeDef_224 : ∀ i j, Commute (M.c (.inl i)) (M.c' (.inr j)) := fun i j => sub_eq_zero.1 ((M.alg.prop_fld_104 _ _).trans (by simp))
  have matrix_linear_iff_lem_120 : ∀ i j, Commute (M.c (.inr i)) (M.c' (.inl j)) := fun i j => sub_eq_zero.1 ((M.alg.prop_fld_104 _ _).trans (by simp))
  have matrix_linear_eq_lem_6526 : ∀ i j, M.c (.inl i) * M.c' (.inl j) - M.c' (.inl j) * M.c (.inl i) = if i = j then 1 else 0 := fun i j => (M.alg.prop_fld_104 _ _).trans (by simp)
  have rr : ∀ i j, M.c (.inr j) * M.c' (.inr i) - M.c' (.inr i) * M.c (.inr j) = if i = j then 1 else 0 := fun i j => (M.alg.prop_fld_104 _ _).trans (by simp [eq_comm])
  have pa : ∀ i, MatrixLinearNs42 (M.p i) (M.p' i) := fun i => by
    have := smul (1 / 2 : ℂ) (core_arithmetic_prop_lem_12 (ad (.inl i)) (ad (.inr i)).symm)
    rwa [map_div₀, map_one, map_ofNat] at this
  have mm : ∀ g h, Commute (M.m g) (M.m h) := fun g h => (Commute.all g h).map M.m
  have c1 : ∀ i g, M.c (.inl i) * M.m g - M.m g * M.c (.inl i) = M.m (pderiv i g) := fun i => deriv_sum_eq_of_coeff_lem M.m i fun j => by
    rw [M.prop_fld_1412, ← matrix_linear_eq_lem_6526, mul_add, add_mul, (M.alg.comm _ _).eq]
    abel
  have c2 : ∀ i g, Commute (M.c (.inr i)) (M.m g) := fun i => polynomialRingsDef_124 M.m fun j => M.prop_fld_1412 j ▸ (matrix_linear_iff_lem_120 i j).add_right (M.alg.comm _ _)
  have matrix_linear_eq_lem_12938 : ∀ i g, Commute (M.c' (.inl i)) (M.m g) := fun i => polynomialRingsDef_124 M.m fun j => M.prop_fld_1412 j ▸ (M.alg.comm' _ _).add_right (matrix_linear_iff_lem_120 j i).symm
  have combinatoricsGraphDef_634 : ∀ i g, M.m g * M.c' (.inr i) - M.c' (.inr i) * M.m g = M.m (pderiv i g) := fun i g => by
    rw [← deriv_sum_eq_of_coeff_lem (U := -M.c' (.inr i)) M.m i (fun j => by
      rw [M.prop_fld_1412, ← rr, neg_mul, mul_neg, mul_add, add_mul, (M.alg.comm' _ _).eq]
      abel) g]
    noncomm_ring
  have d1 := fun i g => matrix_linear_le_of_matrix_lem_2 (matrix_eq_lem_2602 g) (ad (.inr i)).symm (matrix_eq_lem_2602 _) (combinatoricsGraphDef_634 i g)
  have core_arithmetic_le_lem_3474 := fun i g => matrix_linear_le_of_matrix_lem_2 (ad (.inl i)) (matrix_eq_lem_2602 g) (matrix_eq_lem_2602 _) (c1 i g)
  have log_sum_prod_exists_lem : ∀ g h, Commute (M.m g) (M.m' h) := fun g h => (polynomialRingsDef_124 M.m (fun j => sub_eq_zero.1 (by
    rw [M.prop_fld_1412, ← sub_self (M.m' (pderiv j h))]
    nth_rw 1 [← core_arithmetic_le_lem_3474 j h]
    rw [← d1 j h]
    noncomm_ring)) g).symm
  have p1 : ∀ i g, M.p i * M.m g - M.m g * M.p i = M.m (pderiv i g) := fun i g => by
    have e : (M.c (.inl i) - M.c' (.inr i)) * M.m g - M.m g * (M.c (.inl i) - M.c' (.inr i)) = M.m (pderiv i g) + M.m (pderiv i g) := by
      nth_rw 1 [← c1 i g]
      rw [← combinatoricsGraphDef_634 i g]
      noncomm_ring
    rw [ArtinGaloisNs80.p, smul_mul_assoc, mul_smul_comm, ← smul_sub, e, smul_add, ← add_smul, add_halves, one_smul]
  have p2 : ∀ i g, Commute (M.p' i) (M.m g) := fun i g => ((matrix_linear_eq_lem_12938 i g).sub_left (c2 i g)).smul_left _
  have witt_subspace_eq_lem_336 : ∀ i j, Commute (M.p i) (M.p j) := fun i j =>
    ((((M.alg.comm _ _).sub_right (primeDef_224 i j)).sub_left ((primeDef_224 j i).symm.sub_right (M.alg.comm' _ _))).smul_left _).smul_right _
  have core_arithmetic_exists_lem_182 : ∀ i j, Commute (M.p i) (M.p' j) := fun i j => by
    have e : Commute (M.c (.inl i) - M.c' (.inr i)) (M.c' (.inl j) - M.c (.inr j)) := sub_eq_zero.1 (by
      rw [← sub_eq_zero.2 ((matrix_linear_eq_lem_6526 i j).trans (rr i j).symm), mul_sub, sub_mul, sub_mul, mul_sub, sub_mul, sub_mul, (M.alg.comm (.inl i) (.inr j)).eq, (M.alg.comm' (.inr i) (.inl j)).eq]
      abel)
    exact (e.smul_left _).smul_right _
  have e1 : ∀ s g, Commute (M.e s) (M.m g) := fun s => polynomialRingsDef_124 M.m fun j => M.prop_fld_1412 j ▸ (M.mvpoly_poly_eq_lem_1066 s _).2.1.add_right (M.mvpoly_poly_eq_lem_1066 s _).1
  have matrix_linear_eq_lem_9940 : ∀ s g, Commute (M.e' s) (M.m g) := fun s => polynomialRingsDef_124 M.m fun j => M.prop_fld_1412 j ▸ (M.mvpoly_poly_eq_lem_1066 s _).2.2.2.add_right (M.mvpoly_poly_eq_lem_1066 s _).2.2.1
  exact
    { prop_fld_1238 := pa
      add' := fun g h => matrix_linear_eq_of_mvpoly_poly_lem_8 (matrix_eq_lem_2602 _) (map_add M.m g h ▸ add (matrix_eq_lem_2602 g) (matrix_eq_lem_2602 h))
      convex_measure_prop_lem_1232 := fun a g => matrix_linear_eq_of_mvpoly_poly_lem_8 (matrix_eq_lem_2602 _) (map_smul M.m a g ▸ smul a (matrix_eq_lem_2602 g))
      mul' := fun g h => matrix_linear_eq_of_mvpoly_poly_lem_8 (matrix_eq_lem_2602 _) (by rw [mul_comm g, map_mul]; exact mul (matrix_eq_lem_2602 h) (matrix_eq_lem_2602 g))
      one' := matrix_linear_eq_of_mvpoly_poly_lem_8 (matrix_eq_lem_2602 _) (by rw [map_one]; exact fun _ _ => rfl)
      X' := fun i => matrix_linear_eq_of_mvpoly_poly_lem_8 (matrix_eq_lem_2602 _) (M.prop_fld_1412 i ▸ add (ad _).symm (ad _))
      mm := fun g h => ⟨mm g h, log_sum_prod_exists_lem g h, matrix_linear_mem_lem_14 (matrix_eq_lem_2602 g) (matrix_eq_lem_2602 h) (mm g h)⟩
      cm := fun i g => ⟨c1 i g, c2 i g, matrix_linear_eq_lem_12938 i g, combinatoricsGraphDef_634 i g⟩
      val_le_lem_230 := fun i g => ⟨d1 i g, matrix_linear_mem_lem_14 (ad _).symm (matrix_eq_lem_2602 g) (matrix_linear_eq_lem_12938 i g), matrix_linear_mem_lem_14 (ad _) (matrix_eq_lem_2602 g) (c2 i g), core_arithmetic_le_lem_3474 i g⟩
      pm := fun i g => ⟨p1 i g, p2 i g, matrix_linear_mem_lem_14 (pa i).symm (matrix_eq_lem_2602 g) (p2 i g), matrix_linear_le_of_matrix_lem_2 (pa i) (matrix_eq_lem_2602 g) (matrix_eq_lem_2602 _) (p1 i g)⟩
      pp := fun i j => ⟨witt_subspace_eq_lem_336 i j, core_arithmetic_exists_lem_182 i j, matrix_linear_mem_lem_14 (pa i) (pa j) (witt_subspace_eq_lem_336 i j)⟩
      em := fun s g => ⟨e1 s g, matrix_linear_mem_lem_14 (M.matrix_linear_le_lem_378.adj s).symm (matrix_eq_lem_2602 g) (matrix_linear_eq_lem_9940 s g), matrix_linear_eq_lem_9940 s g, matrix_linear_mem_lem_14 (M.matrix_linear_le_lem_378.adj s) (matrix_eq_lem_2602 g) (e1 s g)⟩
      tensor_liouville_eq_lem := fun s i => ⟨((M.mvpoly_poly_eq_lem_1066 s _).1.sub_right (M.mvpoly_poly_eq_lem_1066 s _).2.1).smul_right _, ((M.mvpoly_poly_eq_lem_1066 s _).2.1.sub_right (M.mvpoly_poly_eq_lem_1066 s _).1).smul_right _,
        ((M.mvpoly_poly_eq_lem_1066 s _).2.2.1.sub_right (M.mvpoly_poly_eq_lem_1066 s _).2.2.2).smul_right _, ((M.mvpoly_poly_eq_lem_1066 s _).2.2.2.sub_right (M.mvpoly_poly_eq_lem_1066 s _).2.2.1).smul_right _⟩
      enorm := fun s => poly_tot_deg_mem_of_mvpoly_lem (M.matrix_linear_le_lem_378.adj s) ((M.matrix_linear_le_lem_378.matrix_linear_le_lem_378 s s).trans (by simp))
      artinGaloisDef_1494 := fun g => mvpoly_poly_abs_eq_lem (matrix_eq_lem_2602 g) (log_sum_prod_exists_lem g g)
      matrixLinearDef_206 := fun i => mvpoly_poly_abs_eq_lem (pa i) (core_arithmetic_exists_lem_182 i i) }

end SmoothHypersurfaces.CoreArithmeticNs3214
