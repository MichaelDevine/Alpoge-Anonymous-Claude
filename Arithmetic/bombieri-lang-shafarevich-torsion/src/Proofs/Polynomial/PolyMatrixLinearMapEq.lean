import Proofs.Polynomial.PolyMatrixSubmodule6

set_option autoImplicit false
noncomputable section
open Filter Topology Asymptotics Polynomial
open Matrix hiding vec
open aux_sym_4033 aux_sym_4033.aux_sym_8701
namespace aux_sym_7646.aux_sym_8701
namespace aux_sym_10471
theorem aux_sym_5461 {A : Type} [Ring A] [Algebra ℂ A] {T T' X : A} (h : T' * X = X * T) (p : ℂ[X]) : aeval T' p * X = X * aeval T p := by
  induction p using Polynomial.induction_on' with
  | add p q a b => simp only [map_add, add_mul, mul_add, a, b]
  | monomial n c =>
    have : T' ^ n * X = X * T ^ n := (SemiconjBy.pow_right (show SemiconjBy X T T' from h.symm) n).symm
    rw [aeval_monomial, aeval_monomial, mul_assoc, this, ← mul_assoc, Algebra.commutes, mul_assoc]
theorem aux_sym_4629 {A : Type} [Ring A] {U U' : A} (h : U' * U = 1) (X Y : A) : U * X * U' * (U * Y * U') = U * (X * Y) * U' := by
  simp only [mul_assoc]
  rw [← mul_assoc U' U, h, one_mul]
theorem of_complex_lem_360 {A : Type} [Ring A] [Algebra ℂ A] {U U' N X : A} {c : ℂ} (h : U' * U = 1) (w : aux_sym_7418 N X c) : aux_sym_7418 (U * N * U') (U * X * U') c := by
  unfold aux_sym_7418 at *
  rw [aux_sym_4629 h, aux_sym_4629 h, ← sub_mul, ← mul_sub, w, mul_smul_comm, smul_mul_assoc]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
theorem aux_lem_290 [FiniteDimensional ℂ B] (aux_sym_3081 : linearMapComplexDef_4) {A : Type} [CStarAlgebra A] {n : ℕ} {O : Set B} {N U U' : B → A} {θ : B → B →ₗ[ℂ] A}
    (h : AuxNs5872 auxDef_12699 n O N θ U U') {s : B} (hs : s ∈ O) (v w : B) : Commute (θ s v) (θ s w) := by
  have m : AuxNs3684 n O (fun t => U t * N t * U' t) (fun t => ⟨⟨fun v => U t * θ t v * U' t, fun a b => by simp [mul_add, add_mul]⟩, fun c a => by simp⟩)
      (fun t => ⟨⟨fun v => U t * -star (θ t v) * U' t, fun a b => by rw [map_add, star_add, neg_add, mul_add, add_mul]⟩, fun c a => by simp⟩) := by
    refine ⟨h.isOpen, fun t ht => ?_, fun t ht v => ⟨of_complex_lem_360 (h.inv t ht).2 (h.wt t ht v), of_complex_lem_360 (h.inv t ht).2 ?_⟩, fun t ht => (h.deriv t ht).congr_left fun x => ?_⟩
    · have a := aux_sym_5461 (T := N t) (T' := U t * N t * U' t) (X := U t) (by rw [mul_assoc, (h.inv t ht).2, mul_one]) (Lagrange.nodal (Finset.range (n + 1)) (aux_sym_118 n))
      rw [(h.aux_sym_8744 t ht).1, mul_zero] at a
      have b := congrArg (· * U' t) a
      simp only [mul_assoc _ (U t) (U' t), (h.inv t ht).1, mul_one, zero_mul] at b
      exact b
    · have a := congrArg star (h.wt t ht v)
      rw [star_sub, star_mul, star_mul, (h.aux_sym_8744 t ht).2, star_smul] at a
      unfold aux_sym_7418
      rw [mul_neg, neg_mul, neg_sub_neg, a]
      simp
    · show _ = _ - (2 : ℂ) • (U t * θ t (x - t) * U' t + U t * -star (θ t (x - t)) * U' t)
      rw [← add_mul, ← mul_add, ← sub_eq_add_neg]
  have c : U s * θ s v * U' s * (U s * θ s w * U' s) = U s * θ s w * U' s * (U s * θ s v * U' s) := aux_sym_3081 B A n O _ _ _ m s hs v w
  rw [aux_sym_4629 (h.inv s hs).2, aux_sym_4629 (h.inv s hs).2] at c
  have d := congrArg (fun x => U' s * x * U s) c
  simp only [mul_assoc, (h.inv s hs).2, mul_one] at d
  simp only [← mul_assoc, (h.inv s hs).2, one_mul] at d
  exact d
variable {r : ℕ}
open scoped Matrix.Norms.L2Operator
def q (β : Fin r → ℂ) (Z : Matrix (Fin r) (Fin r) ℂ) : ℝ := (star β ⬝ᵥ Z *ᵥ β).re
theorem aux_eq_lem_16508 (β : Fin r → ℂ) : aux_sym_1914 β = (star β ⬝ᵥ β).re := by
  simp [aux_sym_1914, dotProduct, Complex.sq_norm, Complex.normSq_apply]
theorem eq_of_matrix_lem_335 (β : Fin r → ℂ) (X : Matrix (Fin r) (Fin r) ℂ) : q β (star X * X) = aux_sym_1914 (X *ᵥ β) := by
  rw [aux_eq_lem_16508, q, star_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_eq_conjTranspose]
theorem aux_sym_2672 (β : Fin r → ℂ) (Z : Matrix (Fin r) (Fin r) ℂ) : q β Z ≤ ‖Z‖ * aux_sym_1914 β := by
  have a : ‖ev (Z *ᵥ β)‖ ≤ ‖Z‖ * ‖ev β‖ := l2_opNorm_mulVec Z (ev β)
  have b : aux_sym_1914 β = ‖ev β‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; rfl
  have c : star β ⬝ᵥ Z *ᵥ β = inner ℂ (ev β) (ev (Z *ᵥ β)) := by rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  have d := norm_inner_le_norm (𝕜 := ℂ) (ev β) (ev (Z *ᵥ β))
  rw [q, c, b]
  refine (Complex.re_le_norm _).trans (d.trans ((mul_le_mul_of_nonneg_left a (norm_nonneg _)).trans_eq (by ring)))
theorem aux_sym_110 {X S T M : Matrix (Fin r) (Fin r) ℂ} {ε : ℝ} (e : M = 1 + star S * S - star T * T) (h : ‖star X * X - M‖ ≤ ε) (β : Fin r → ℂ) :
    aux_sym_1914 (X *ᵥ β) ≤ aux_sym_1914 β + aux_sym_1914 (S *ᵥ β) - aux_sym_1914 (T *ᵥ β) + ε * aux_sym_1914 β := by
  have a := (aux_sym_2672 β _).trans (mul_le_mul_of_nonneg_right h (show 0 ≤ aux_sym_1914 β by unfold aux_sym_1914; positivity))
  have b : q β (star X * X - M) = q β (star X * X) - (aux_sym_1914 β + q β (star S * S) - q β (star T * T)) := by
    simp only [e, q, aux_eq_lem_16508, sub_mulVec, add_mulVec, one_mulVec, dotProduct_sub, dotProduct_add, Complex.sub_re, Complex.add_re]
  rw [b, eq_of_matrix_lem_335, eq_of_matrix_lem_335, eq_of_matrix_lem_335] at a
  linarith
theorem small {f : B → Matrix (Fin r) (Fin r) ℂ} {s : B} (h : matrixComplexNhdsDef_5 f s) : auxDef_12699 f s :=
  ((LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℂ : (Fin r → Fin r → ℂ) ≃ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ).toLinearMap).isBigO_comp
    (fun t i j => f t i j) _).trans_isLittleO (isLittleO_pi.2 fun i => isLittleO_pi.2 fun j => h i j)
theorem aux_sym_201 {f : B → Matrix (Fin r) (Fin r) ℂ} {s : B} (h : complexEventuallyNhdsDef_25 f s) (i j : Fin r) : complexEventuallyNhdsDef_25 (fun t => f t i j) s :=
  h.mono fun t a => (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).differentiableAt.comp t a
theorem row : algHomComplexListDef → linearMapComplexEventuallyDef_2 → linearMapComplexDef_4 → matrixLinearMapComplexDef_16 := by
  intro pl aux_sym_1319 aux_sym_3081 B _ _ _ n r O N θ U U' h
  have h' : AuxNs5872 auxDef_12699 n O N θ U U' := ⟨h.isOpen, h.aux_sym_8744, h.wt, h.inv, h.flat, fun s hs => small (h.deriv s hs)⟩
  refine ⟨h.isOpen, fun t ht => aux_lem_290 aux_sym_3081 h' ht, fun t ht l hl => ?_, fun t ht => ⟨N t, (h.aux_sym_8744 t ht).1, (h.aux_sym_8744 t ht).2, h.wt t ht⟩, fun s hs => ?_⟩
  · refine ((pl _ n (N t)).2.2.1 (h.aux_sym_8744 t ht).1).2.2.2.2.2.2.2.2 _ (fun X m => ?_) (by rwa [List.length_map])
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 m
    exact h.wt t ht v
  · obtain ⟨C, X, Y, c0, x1, aux_sym_2778, aux_sym_5811, ev⟩ := aux_sym_1319 B (Matrix (Fin r) (Fin r) ℂ) n O N θ U U' h' s hs
    refine ⟨C, X, Y, c0, x1, aux_sym_2778, ev.mono fun t a => ⟨a.1, aux_sym_110 (S := star (θ s (t - s))) (by rw [star_star]) a.2.2.1,
      aux_sym_110 (T := star (θ s (t - s))) (by rw [star_star]; abel) a.2.2.2⟩, fun v => aux_sym_201 (aux_sym_5811 v), fun Ω m => ?_⟩
    have e : ∀ᶠ t in 𝓝 s, (Y t)ᴴ *ᵥ Ω t = (aux_sym_297 n 0 (N s) * U' s) *ᵥ (U t *ᵥ Ω t) := by
      filter_upwards [ev, m.1] with t a b
      have p : aux_sym_297 n 0 (N t) *ᵥ Ω t = Ω t := by
        simpa using ((pl _ n (N t)).2.2.2 (Fin r → ℂ) Matrix.toLinAlgEquiv'.toAlgHom 0 (Ω t) n.zero_le (by simpa [aux_sym_118] using b)).1 0 n.zero_le
      have := congrArg (· *ᵥ Ω t) a.2.1
      simp only [← mulVec_mulVec, p] at this
      rw [← mulVec_mulVec]
      exact this
    filter_upwards [e.eventually_nhds, m.2] with t a b
    exact ((LinearMap.toContinuousLinearMap (Matrix.toLin' (aux_sym_297 n 0 (N s) * U' s))).differentiableAt.comp t b).congr_of_eventuallyEq a
end aux_sym_10471
theorem aux_lem_1666 : algHomComplexListDef → linearMapComplexEventuallyDef_2 → linearMapComplexDef_4 → matrixLinearMapComplexDef_16 := aux_sym_10471.row
end aux_sym_7646.aux_sym_8701
