import Proofs.ArtinGalois.TensorLiouvilleNs194ArtinGaloisNs2926

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.TensorLiouvilleNs194.ComplexAnalyticNs70
open MvPolynomial Filter Topology
open MatrixLinearNs2372 (ConvexMeasureNs1122)
variable {B κ μ : Type} {x y z : κ → ℂ} {k : ℕ} {a : μ → MvPolynomial κ ℂ}
theorem mvpolyPolyIdealDef_138 : ConvexMeasureNs1122 x y → ConvexMeasureNs1122 y x := fun ⟨s, h, e⟩ => ⟨s⁻¹, inv_ne_zero h, by rw [e, inv_smul_smul₀ h]⟩
theorem IsConvexMeasureExistsPred2 : ConvexMeasureNs1122 x y → ConvexMeasureNs1122 y z → ConvexMeasureNs1122 x z := fun ⟨s, h, e⟩ ⟨t, h', e'⟩ => ⟨t * s, mul_ne_zero h' h, by rw [e', e, smul_smul]⟩
theorem mvpoly_poly_lin_indep_le_lem {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) : eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d m => ?_
  rw [← h (mem_support_iff.1 m), Finsupp.weight_apply, Finsupp.sum]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Pi.one_apply, mul_one]
  ring
theorem artin_galois_le_lem_2990 (P : MvPolynomial μ ℂ) : eval x (bind₁ a P) = eval (MatrixLinearNs98 a x) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q u v => simp only [map_add, u, v]
  | mul_X P i u => simp only [map_mul, u, bind₁_X_right, eval_X, MatrixLinearNs98]
section
variable (h : ∀ m, (a m).IsHomogeneous k)
include h
theorem artin_galois_eq_of_mvpoly_poly_lem_38 (s : ℂ) (x : κ → ℂ) : MatrixLinearNs98 a (s • x) = s ^ k • MatrixLinearNs98 a x := funext fun m => mvpoly_poly_lin_indep_le_lem (h m) s x
theorem polynomial_rings_eq_lem_6634 : ConvexMeasureNs1122 x y → ConvexMeasureNs1122 (MatrixLinearNs98 a x) (MatrixLinearNs98 a y) := fun ⟨s, n, e⟩ => ⟨_, pow_ne_zero k n, e ▸ artin_galois_eq_of_mvpoly_poly_lem_38 h s x⟩
theorem complex_analytic_eq_lem_754 (linear_recurrence_eq_lem_476 : 0 < k) (X : Set B) (θ : B → κ → ℂ) : MatrixLinearNs98 a '' ArtinGaloisNs2926 X θ = ArtinGaloisNs2926 X fun v => MatrixLinearNs98 a (θ v) := Set.ext fun q => ⟨by
  rintro ⟨x, ⟨y, m, r⟩, rfl⟩
  exact ⟨y, m, polynomial_rings_eq_lem_6634 h r⟩, fun ⟨y, m, s, n, e⟩ => by
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq s linear_recurrence_eq_lem_476
  exact ⟨_, ⟨y, m, t, ne_zero_pow linear_recurrence_eq_lem_476.ne' n, rfl⟩, (artin_galois_eq_of_mvpoly_poly_lem_38 h t _).trans e.symm⟩⟩
end
theorem inv' {X : Set B} {θ : B → κ → ℂ} {p : B → μ → ℂ} (h : MatrixLinearNs92 X θ p) {v} (m : v ∈ X) : ∃ (t : κ) (e : ℕ) (P : κ → MvPolynomial μ ℂ),
    (∀ i, (P i).IsHomogeneous e) ∧ (∀ q, ConvexMeasureNs1122 (p v) q → eval q (P t) ≠ 0) ∧ ∀ y ∈ X, ∀ q, ConvexMeasureNs1122 (p y) q →
      (∀ i, θ y i * eval q (P t) = θ y t * eval q (P i)) ∧ (eval q (P t) ≠ 0 → ConvexMeasureNs1122 (θ y) (MatrixLinearNs98 P q)) := by
  obtain ⟨-, t, e, P, a, b, c⟩ := h v m
  refine ⟨t, e, P, a, ?_, ?_⟩
  · rintro _ ⟨s, n, rfl⟩
    rw [mvpoly_poly_lin_indep_le_lem (a t)]; exact mul_ne_zero (pow_ne_zero _ n) b
  rintro y u _ ⟨s, n, rfl⟩
  have d : ∀ i, θ y i * eval (s • p y) (P t) = θ y t * eval (s • p y) (P i) := fun i => by
    rw [mvpoly_poly_lin_indep_le_lem (a t), mvpoly_poly_lin_indep_le_lem (a i), mul_left_comm, (c y u).1 i, mul_left_comm]
  refine ⟨d, fun o => ?_⟩
  have := (c y u).2 (right_ne_zero_of_mul (mvpoly_poly_lin_indep_le_lem (a t) s _ ▸ o))
  exact ⟨_, div_ne_zero o this, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_comm, d, mul_div_cancel_left₀ _ this]; rfl⟩
theorem tendsto_iff_of_inj_lem {N : ℕ} {Φ : (Fin N → ℂ) → Fin N → ℂ} {v} (h : AnalyticAt ℂ Φ v) (i : ∀ w, fderiv ℂ Φ v w = 0 → w = 0) :
    ∃ J, AnalyticAt ℂ J (Φ v) ∧ (∀ᶠ u in 𝓝 v, J (Φ u) = u) ∧ ∀ᶠ u in 𝓝 (Φ v), Φ (J u) = u := by
  let L := (LinearEquiv.ofInjectiveEndo (fderiv ℂ Φ v).toLinearMap ((injective_iff_map_eq_zero _).2 i)).toContinuousLinearEquiv
  have d : HasFDerivAt Φ (L : _ →L[ℂ] _) v := h.differentiableAt.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  have c : ContDiffAt ℂ ⊤ Φ v := h.contDiffAt
  exact ⟨_, (c.to_localInverse d (by simp)).analyticAt, (c.hasStrictFDerivAt' d (by simp)).eventually_left_inverse,
    (c.hasStrictFDerivAt' d (by simp)).eventually_right_inverse⟩
theorem poly_eq_lem_2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (v w : E) : ∃ l : ℂ → E, l 0 = v ∧ HasDerivAt l w 0 :=
  ⟨fun t => v + t • w, by simp, by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add v⟩
theorem convex_measure_eq_zero_lem_18 {f : ℂ → ℂ} {d : ℂ} (h : HasDerivAt f d 0) (e : ∀ᶠ t in 𝓝 0, f t = 0) : d = 0 :=
  h.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq e)
variable [Fintype κ]
theorem mvpoly_poly_coeff_ne_zero_lem_2 {γ : ℂ → κ → ℂ} (h : HasDerivAt γ y 0) (P : MvPolynomial κ ℂ) :
    HasDerivAt (fun t => eval (γ t) P) (∑ i, eval (γ 0) (pderiv i P) * y i) 0 := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0 : ℂ) a
  | add P Q a b => simpa [add_mul, Finset.sum_add_distrib] using a.fun_add b
  | mul_X P i a =>
    simp only [map_mul, eval_X]
    convert a.fun_mul (hasDerivAt_pi.1 h i) using 1
    simp only [pderiv_mul, pderiv_X, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Pi.single_apply,
      apply_ite (eval (γ 0)), map_one, map_zero, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      mul_right_comm]
theorem coeff_eq_lem_692 {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous k) (c : ℂ) : ∑ i, eval x (pderiv i P) * (c * x i) = c * k * eval x P := by
  have := congrArg (eval x) h.sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, nsmul_eq_mul, map_natCast] at this
  rw [mul_assoc, ← this, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
variable [Fintype μ]
theorem cont_eq_lem_212 (a : μ → MvPolynomial κ ℂ) (x : κ → ℂ) : AnalyticAt ℂ (MatrixLinearNs98 a) x :=
  analyticAt_pi_iff.2 fun m => AnalyticOnNhd.eval_mvPolynomial (a m) x trivial
theorem IsMatrixLinearPropPred {X : Set B} {θ : B → κ → ℂ} (linear_recurrence_eq_lem_476 : 0 < k) (h : ∀ m, (a m).IsHomogeneous k) (core_arithmetic_iff_lem_206 : MatrixLinearNs92 X θ fun v => MatrixLinearNs98 a (θ v)) :
    CoreArithmeticNs3170 (ArtinGaloisNs2926 X θ) (ArtinGaloisNs2926 X fun v => MatrixLinearNs98 a (θ v)) k a := ⟨h, complex_analytic_eq_lem_754 h linear_recurrence_eq_lem_476 X θ, fun x ⟨y, m, r⟩ x' ⟨y', m', r'⟩ e => by
  obtain ⟨t, -, P, -, b, c⟩ := inv' core_arithmetic_iff_lem_206 m
  have n := b _ (polynomial_rings_eq_lem_6634 h r)
  exact IsConvexMeasureExistsPred2 (mvpolyPolyIdealDef_138 r) (IsConvexMeasureExistsPred2 ((c y m _ (polynomial_rings_eq_lem_6634 h r)).2 n) (IsConvexMeasureExistsPred2 (mvpolyPolyIdealDef_138 ((c y' m' _ (IsConvexMeasureExistsPred2 (polynomial_rings_eq_lem_6634 h r') (mvpolyPolyIdealDef_138 e))).2 n)) r')), fun x ⟨y, m, r⟩ w u v => by
  obtain ⟨t, -, P, -, b, c⟩ := inv' core_arithmetic_iff_lem_206 m
  obtain ⟨l, rfl, d⟩ := poly_eq_lem_2 x w
  have n := b _ (polynomial_rings_eq_lem_6634 h r)
  have d1 : HasDerivAt (fun t => MatrixLinearNs98 a (l t)) 0 0 := hasDerivAt_pi.2 fun m => (mvpoly_poly_coeff_ne_zero_lem_2 d (a m)).congr_deriv (v m)
  have d2 : ∀ i, HasDerivAt (fun t => eval (MatrixLinearNs98 a (l t)) (P i)) 0 0 := fun i => (mvpoly_poly_coeff_ne_zero_lem_2 d1 (P i)).congr_deriv (by simp)
  have e : ∀ i x, eval x (MvPolynomial.X i * bind₁ a (P t) - MvPolynomial.X t * bind₁ a (P i)) =
      x i * eval (MatrixLinearNs98 a x) (P t) - x t * eval (MatrixLinearNs98 a x) (P i) := fun i x => by simp only [map_sub, map_mul, eval_X, artin_galois_le_lem_2990]
  have e1 : ∀ i, w i * eval (MatrixLinearNs98 a (l 0)) (P t) = w t * eval (MatrixLinearNs98 a (l 0)) (P i) := fun i => by
    have := mvpoly_poly_coeff_ne_zero_lem_2 d (MvPolynomial.X i * bind₁ a (P t) - MvPolynomial.X t * bind₁ a (P i))
    rw [u _ fun x ⟨y, m, s, o, r⟩ => (e i x).trans (by
      have := (c y m _ (polynomial_rings_eq_lem_6634 h ⟨s, o, r⟩)).1 i
      generalize MatrixLinearNs98 a x = q at this ⊢
      rw [r, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc, this, mul_assoc, sub_self])] at this
    simp only [e] at this
    simpa [sub_eq_zero] using (((hasDerivAt_pi.1 d i).fun_mul (d2 t)).fun_sub ((hasDerivAt_pi.1 d t).fun_mul (d2 i))).unique this
  obtain ⟨s, o, e2⟩ := IsConvexMeasureExistsPred2 (mvpolyPolyIdealDef_138 r) ((c y m _ (polynomial_rings_eq_lem_6634 h r)).2 n)
  have matrix_linear_eq_lem_9940 : ∀ i, w i = w t * s / eval (MatrixLinearNs98 a (l 0)) (P t) * l 0 i := fun i => by
    rw [div_mul_eq_mul_div, eq_div_iff n, e1, mul_assoc]; exact congrArg _ (congrFun e2 i)
  generalize w t * s / eval (MatrixLinearNs98 a (l 0)) (P t) = g at matrix_linear_eq_lem_9940
  obtain ⟨s', o', matrix_linear_eq_lem_662⟩ := polynomial_rings_eq_lem_6634 h r
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (matrix_linear_eq_lem_662.trans_ne (smul_ne_zero o' (core_arithmetic_iff_lem_206 y m).1))
  have := v j
  simp only [matrix_linear_eq_lem_9940, coeff_eq_lem_692 (h j)] at this
  exact funext fun i => by
    rw [matrix_linear_eq_lem_9940, (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hj)).resolve_right (Nat.cast_ne_zero.2 linear_recurrence_eq_lem_476.ne'), zero_mul]; rfl⟩

end PureShimuraBounds.TensorLiouvilleNs194.ComplexAnalyticNs70
