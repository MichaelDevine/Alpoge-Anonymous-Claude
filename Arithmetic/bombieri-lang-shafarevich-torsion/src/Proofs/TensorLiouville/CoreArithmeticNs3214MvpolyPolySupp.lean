import Proofs.TensorLiouville.CoreArithmeticNs3214GradingCoreArithmetic22

set_option autoImplicit false
noncomputable section
open Filter Topology Asymptotics Polynomial
open Matrix hiding vec
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214
namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace PolynomialRingsNs2220
theorem mvpoly_poly_supp_le_lem_98 {A : Type} [Ring A] [Algebra ℂ A] {T T' X : A} (h : T' * X = X * T) (p : ℂ[X]) : aeval T' p * X = X * aeval T p := by
  induction p using Polynomial.induction_on' with
  | add p q a b => simp only [map_add, add_mul, mul_add, a, b]
  | monomial n c =>
    have : T' ^ n * X = X * T ^ n := (SemiconjBy.pow_right (show SemiconjBy X T T' from h.symm) n).symm
    rw [aeval_monomial, aeval_monomial, mul_assoc, this, ← mul_assoc, Algebra.commutes, mul_assoc]
theorem val_lt_lem_128 {A : Type} [Ring A] {U U' : A} (h : U' * U = 1) (X Y : A) : U * X * U' * (U * Y * U') = U * (X * Y) * U' := by
  simp only [mul_assoc]
  rw [← mul_assoc U' U, h, one_mul]
theorem tensor_liouville_mem_lem_24 {A : Type} [Ring A] [Algebra ℂ A] {U U' N X : A} {c : ℂ} (h : U' * U = 1) (w : ConvexMeasureNs1494 N X c) : ConvexMeasureNs1494 (U * N * U') (U * X * U') c := by
  unfold ConvexMeasureNs1494 at *
  rw [val_lt_lem_128 h, val_lt_lem_128 h, ← sub_mul, ← mul_sub, w, mul_smul_comm, smul_mul_assoc]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
theorem matrix_linear_mem_lem_14 [FiniteDimensional ℂ B] (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : IsTensorLiouvilleMemPred) {A : Type} [CStarAlgebra A] {n : ℕ} {O : Set B} {N U U' : B → A} {θ : B → B →ₗ[ℂ] A}
    (h : MatrixLinearNs2484 IsExpAbsExistsPred16 n O N θ U U') {s : B} (hs : s ∈ O) (v w : B) : Commute (θ s v) (θ s w) := by
  have m : ConvexMeasureNs1152 n O (fun t => U t * N t * U' t) (fun t => ⟨⟨fun v => U t * θ t v * U' t, fun a b => by simp [mul_add, add_mul]⟩, fun c a => by simp⟩)
      (fun t => ⟨⟨fun v => U t * -star (θ t v) * U' t, fun a b => by rw [map_add, star_add, neg_add, mul_add, add_mul]⟩, fun c a => by simp⟩) := by
    refine ⟨h.isOpen, fun t ht => ?_, fun t ht v => ⟨tensor_liouville_mem_lem_24 (h.inv t ht).2 (h.wt t ht v), tensor_liouville_mem_lem_24 (h.inv t ht).2 ?_⟩, fun t ht => (h.deriv t ht).congr_left fun x => ?_⟩
    · have a := mvpoly_poly_supp_le_lem_98 (T := N t) (T' := U t * N t * U' t) (X := U t) (by rw [mul_assoc, (h.inv t ht).2, mul_one]) (Lagrange.nodal (Finset.range (n + 1)) (coreArithmeticDef_22 n))
      rw [(h.matrixLinearDef_1292 t ht).1, mul_zero] at a
      have b := congrArg (· * U' t) a
      simp only [mul_assoc _ (U t) (U' t), (h.inv t ht).1, mul_one, zero_mul] at b
      exact b
    · have a := congrArg star (h.wt t ht v)
      rw [star_sub, star_mul, star_mul, (h.matrixLinearDef_1292 t ht).2, star_smul] at a
      unfold ConvexMeasureNs1494
      rw [mul_neg, neg_mul, neg_sub_neg, a]
      simp
    · show _ = _ - (2 : ℂ) • (U t * θ t (x - t) * U' t + U t * -star (θ t (x - t)) * U' t)
      rw [← add_mul, ← mul_add, ← sub_eq_add_neg]
  have c : U s * θ s v * U' s * (U s * θ s w * U' s) = U s * θ s w * U' s * (U s * θ s v * U' s) := linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B A n O _ _ _ m s hs v w
  rw [val_lt_lem_128 (h.inv s hs).2, val_lt_lem_128 (h.inv s hs).2] at c
  have d := congrArg (fun x => U' s * x * U s) c
  simp only [mul_assoc, (h.inv s hs).2, mul_one] at d
  simp only [← mul_assoc, (h.inv s hs).2, one_mul] at d
  exact d
variable {r : ℕ}
open scoped Matrix.Norms.L2Operator
def q (β : Fin r → ℂ) (Z : Matrix (Fin r) (Fin r) ℂ) : ℝ := (star β ⬝ᵥ Z *ᵥ β).re
theorem matrix_eq_lem_3006 (β : Fin r → ℂ) : matrixNormSumDef β = (star β ⬝ᵥ β).re := by
  simp [matrixNormSumDef, dotProduct, Complex.sq_norm, Complex.normSq_apply]
theorem matrix_norm_le_lem_12 (β : Fin r → ℂ) (X : Matrix (Fin r) (Fin r) ℂ) : q β (star X * X) = matrixNormSumDef (X *ᵥ β) := by
  rw [matrix_eq_lem_3006, q, star_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_eq_conjTranspose]
theorem core_arithmetic_eq_lem_5852 (β : Fin r → ℂ) (Z : Matrix (Fin r) (Fin r) ℂ) : q β Z ≤ ‖Z‖ * matrixNormSumDef β := by
  have a : ‖ev (Z *ᵥ β)‖ ≤ ‖Z‖ * ‖ev β‖ := l2_opNorm_mulVec Z (ev β)
  have b : matrixNormSumDef β = ‖ev β‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; rfl
  have c : star β ⬝ᵥ Z *ᵥ β = inner ℂ (ev β) (ev (Z *ᵥ β)) := by rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  have d := norm_inner_le_norm (𝕜 := ℂ) (ev β) (ev (Z *ᵥ β))
  rw [q, c, b]
  refine (Complex.re_le_norm _).trans (d.trans ((mul_le_mul_of_nonneg_left a (norm_nonneg _)).trans_eq (by ring)))
theorem sum_eq_lem_20 {X S T M : Matrix (Fin r) (Fin r) ℂ} {ε : ℝ} (e : M = 1 + star S * S - star T * T) (h : ‖star X * X - M‖ ≤ ε) (β : Fin r → ℂ) :
    matrixNormSumDef (X *ᵥ β) ≤ matrixNormSumDef β + matrixNormSumDef (S *ᵥ β) - matrixNormSumDef (T *ᵥ β) + ε * matrixNormSumDef β := by
  have a := (core_arithmetic_eq_lem_5852 β _).trans (mul_le_mul_of_nonneg_right h (show 0 ≤ matrixNormSumDef β by unfold matrixNormSumDef; positivity))
  have b : q β (star X * X - M) = q β (star X * X) - (matrixNormSumDef β + q β (star S * S) - q β (star T * T)) := by
    simp only [e, q, matrix_eq_lem_3006, sub_mulVec, add_mulVec, one_mulVec, dotProduct_sub, dotProduct_add, Complex.sub_re, Complex.add_re]
  rw [b, matrix_norm_le_lem_12, matrix_norm_le_lem_12, matrix_norm_le_lem_12] at a
  linarith
theorem small {f : B → Matrix (Fin r) (Fin r) ℂ} {s : B} (h : IsMatrixEqPred38 f s) : IsExpAbsExistsPred16 f s :=
  ((LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℂ : (Fin r → Fin r → ℂ) ≃ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ).toLinearMap).isBigO_comp
    (fun t i j => f t i j) _).trans_isLittleO (isLittleO_pi.2 fun i => isLittleO_pi.2 fun j => h i j)
theorem wittSubspaceDef_20 {f : B → Matrix (Fin r) (Fin r) ℂ} {s : B} (h : IsMatrixLinearEventuallyPred26 f s) (i j : Fin r) : IsMatrixLinearEventuallyPred26 (fun t => f t i j) s :=
  h.mono fun t a => (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).differentiableAt.comp t a
theorem row : TensorLiouvilleStruct28 → IsNormEventuallyPred8 → IsTensorLiouvilleMemPred → IsMatrixAbsEventuallyPred2 := by
  intro pl sum_exists_of_lin_indep_lem linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B _ _ _ n r O N θ U U' h
  have h' : MatrixLinearNs2484 IsExpAbsExistsPred16 n O N θ U U' := ⟨h.isOpen, h.matrixLinearDef_1292, h.wt, h.inv, h.flat, fun s hs => small (h.deriv s hs)⟩
  refine ⟨h.isOpen, fun t ht => matrix_linear_mem_lem_14 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 h' ht, fun t ht l hl => ?_, fun t ht => ⟨N t, (h.matrixLinearDef_1292 t ht).1, (h.matrixLinearDef_1292 t ht).2, h.wt t ht⟩, fun s hs => ?_⟩
  · refine ((pl _ n (N t)).2.2.1 (h.matrixLinearDef_1292 t ht).1).2.2.2.2.2.2.2.2 _ (fun X m => ?_) (by rwa [List.length_map])
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 m
    exact h.wt t ht v
  · obtain ⟨C, X, Y, c0, x1, core_arithmetic_le_lem_1694, artin_galois_prop_lem_1672, ev⟩ := sum_exists_of_lin_indep_lem B (Matrix (Fin r) (Fin r) ℂ) n O N θ U U' h' s hs
    refine ⟨C, X, Y, c0, x1, core_arithmetic_le_lem_1694, ev.mono fun t a => ⟨a.1, sum_eq_lem_20 (S := star (θ s (t - s))) (by rw [star_star]) a.2.2.1,
      sum_eq_lem_20 (T := star (θ s (t - s))) (by rw [star_star]; abel) a.2.2.2⟩, fun v => wittSubspaceDef_20 (artin_galois_prop_lem_1672 v), fun Ω m => ?_⟩
    have e : ∀ᶠ t in 𝓝 s, (Y t)ᴴ *ᵥ Ω t = (card_abs_prod_le_lem n 0 (N s) * U' s) *ᵥ (U t *ᵥ Ω t) := by
      filter_upwards [ev, m.1] with t a b
      have p : card_abs_prod_le_lem n 0 (N t) *ᵥ Ω t = Ω t := by
        simpa using ((pl _ n (N t)).2.2.2 (Fin r → ℂ) Matrix.toLinAlgEquiv'.toAlgHom 0 (Ω t) n.zero_le (by simpa [coreArithmeticDef_22] using b)).1 0 n.zero_le
      have := congrArg (· *ᵥ Ω t) a.2.1
      simp only [← mulVec_mulVec, p] at this
      rw [← mulVec_mulVec]
      exact this
    filter_upwards [e.eventually_nhds, m.2] with t a b
    exact ((LinearMap.toContinuousLinearMap (Matrix.toLin' (card_abs_prod_le_lem n 0 (N s) * U' s))).differentiableAt.comp t b).congr_of_eventuallyEq a
end PolynomialRingsNs2220
theorem polynomial_rings_eq_lem_354 : TensorLiouvilleStruct28 → IsNormEventuallyPred8 → IsTensorLiouvilleMemPred → IsMatrixAbsEventuallyPred2 := PolynomialRingsNs2220.row
end ProjectiveVarieties.CoreArithmeticNs3214
