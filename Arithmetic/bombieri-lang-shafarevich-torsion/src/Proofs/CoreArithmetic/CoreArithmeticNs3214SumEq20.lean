import Proofs.MatrixLinear.CoreArithmeticNs3214CoreArithmeticExists
import Proofs.CoreArithmetic.CoreArithmeticNs2MatrixLinearExists
import Proofs.MatrixLinear.CoefficientNormArtinGaloisEq
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace CoreArithmeticNs1234
variable {n : ℕ}

theorem sum_eq_lem_20 {θ : E n → Fin n → ℂ} {τ : E n → E n} {y : E n} (hτ : ContDiffAt ℝ ∞ τ y) (hθ : ContDiffAt ℝ ∞ θ (τ y))
    (j : Fin n) (v : E n) : fderiv ℝ (fun z => (θ (τ z) ᵥ* matrix_linear_eq_lem_128 (fderiv ℝ τ z)) j) y v =
      ∑ i, (θ (τ y) i * fderiv ℝ (fderiv ℝ τ) y v (Pi.single j 1) i +
        fderiv ℝ τ y (Pi.single j 1) i * fderiv ℝ (fun z => θ z i) (τ y) (fderiv ℝ τ y v)) := by
  have h1 : HasFDerivAt τ (fderiv ℝ τ y) y := (hτ.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) y) y :=
    ((hτ.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)).hasFDerivAt
  have h3 : ∀ i, HasFDerivAt (fun z => θ (τ z) i) (fderiv ℝ (fun z => θ z i) (τ y) ∘L fderiv ℝ τ y) y := fun i =>
    HasFDerivAt.comp y (g := fun z => θ z i) ((contDiffAt_pi.1 hθ i).differentiableAt (by simp)).hasFDerivAt h1
  have h4 : ∀ i, HasFDerivAt (fun z => fderiv ℝ τ z (Pi.single j 1) i)
      ((mvpoly_poly_tot_deg_le_lem_236 i ∘L ContinuousLinearMap.apply ℝ (E n) (Pi.single j 1 : E n)) ∘L fderiv ℝ (fderiv ℝ τ) y) y := fun i =>
    (mvpoly_poly_tot_deg_le_lem_236 i ∘L ContinuousLinearMap.apply ℝ (E n) (Pi.single j 1 : E n)).hasFDerivAt.comp y h2
  have h5 := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (h3 i).mul (h4 i)
  have e : fderiv ℝ (fun z => (θ (τ z) ᵥ* matrix_linear_eq_lem_128 (fderiv ℝ τ z)) j) y = _ := h5.fderiv
  rw [e, ContinuousLinearMap.sum_apply]
  rfl

theorem deriv_eq_lem_570 {τ : E n → E n} {y : E n} (hτ : ContDiffAt ℝ ∞ τ y) (h : IsMatrixLinearEventuallyPred26 τ y) (v w : E n) :
    fderiv ℝ (fderiv ℝ τ) y (I • w) v = I • fderiv ℝ (fderiv ℝ τ) y w v := by
  have h2 : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) y) y :=
    ((hτ.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)).hasFDerivAt
  have s := (hτ.isSymmSndFDerivAt (by simp)).eq
  rw [s (I • w) v, s w v]
  have a : HasFDerivAt (fun z => fderiv ℝ τ z (I • w)) _ y :=
    (ContinuousLinearMap.apply ℝ (E n) (I • w)).hasFDerivAt.comp y h2
  have b : HasFDerivAt (fun z => I • fderiv ℝ τ z w) _ y :=
    ((ContinuousLinearMap.apply ℝ (E n) w).hasFDerivAt.comp y h2).const_smul I
  have e : (fun z => fderiv ℝ τ z (I • w)) =ᶠ[𝓝 y] fun z => I • fderiv ℝ τ z w :=
    Eventually.mono (p := fun t => DifferentiableAt ℂ τ t) h fun z hz => coefficientNorm.matrix_linear_prop_of_mvpoly_poly_lem_16 hz w
  exact congrArg (· v) (a.unique (b.congr_of_eventuallyEq e))

theorem deriv_sum_eq_lem_30 (φ : E n → ℂ) (y w : E n) :
    fderiv ℝ φ y w = ∑ k, (core_arithmetic_eq_zero_lem_70 k φ y * w k + polynomialRingsDef_2 k φ y * starRingEnd ℂ (w k)) := by
  rw [CoreArithmeticNs2.matrixLinearDef_1116, ContinuousLinearMap.sum_apply]
  rfl

theorem IsCoreArithmeticEqPred2 {φ : E n → ℂ} {y : E n} {k : Fin n} {a b : ℂ} (h1 : fderiv ℝ φ y (Pi.single k 1) = a + b)
    (h2 : fderiv ℝ φ y (Pi.single k I) = I * a - I * b) : polynomialRingsDef_2 k φ y = b ∧ core_arithmetic_eq_zero_lem_70 k φ y = a := by
  rw [polynomialRingsDef_2, core_arithmetic_eq_zero_lem_70, h1, h2]
  simp only [smul_eq_mul]
  constructor
  · linear_combination ((a - b) / 2) * I_mul_I
  · linear_combination (-(a - b) / 2) * I_mul_I

theorem both {θ : E n → Fin n → ℂ} {τ : E n → E n} {y : E n} (hτ : ContDiffAt ℝ ∞ τ y) (h : IsMatrixLinearEventuallyPred26 τ y)
    (hθ : ContDiffAt ℝ ∞ θ (τ y)) (j k : Fin n) :
    polynomialRingsDef_2 k (fun z => (θ (τ z) ᵥ* matrix_linear_eq_lem_128 (fderiv ℝ τ z)) j) y = (∑ i, ∑ l, fderiv ℝ τ y (Pi.single j 1) i *
      polynomialRingsDef_2 l (fun z => θ z i) (τ y) * starRingEnd ℂ (fderiv ℝ τ y (Pi.single k 1) l)) ∧
    core_arithmetic_eq_zero_lem_70 k (fun z => (θ (τ z) ᵥ* matrix_linear_eq_lem_128 (fderiv ℝ τ z)) j) y =
      ∑ i, θ (τ y) i * fderiv ℝ (fderiv ℝ τ) y (Pi.single k 1) (Pi.single j 1) i + ∑ i, ∑ l,
        fderiv ℝ τ y (Pi.single j 1) i * core_arithmetic_eq_zero_lem_70 l (fun z => θ z i) (τ y) * fderiv ℝ τ y (Pi.single k 1) l := by
  have e : (Pi.single k I : E n) = I • (Pi.single k 1 : E n) := by rw [← Pi.single_smul', smul_eq_mul, mul_one]
  have d : DifferentiableAt ℂ τ y := Eventually.self_of_nhds (p := fun t => DifferentiableAt ℂ τ t) h
  refine IsCoreArithmeticEqPred2 ?_ ?_
  · rw [sum_eq_lem_20 hτ hθ, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [deriv_sum_eq_lem_30, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun l _ => by ring)
  · rw [sum_eq_lem_20 hτ hθ, ← Finset.sum_add_distrib, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, e, deriv_eq_lem_570 hτ h,
      coefficientNorm.matrix_linear_prop_of_mvpoly_poly_lem_16 d]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [deriv_sum_eq_lem_30, Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib, mul_add, Finset.mul_sum]
    refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun l _ => ?_)
    · simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [Pi.smul_apply, smul_eq_mul, map_mul, conj_I]
      ring

end CoreArithmeticNs1234

theorem cont_eq_lem_254 : PolynomialRingsNs260 → IsDerivEqPred14 := fun L n g θ τ y₀ h p => by
  have c : ContinuousAt τ y₀ := (coefficientNorm.matrix_linear_prop_lem_10 L.PolynomialRingsNs498 h).continuousAt
  filter_upwards [eventually_eventually_nhds.2 (show ∀ᶠ t in 𝓝 y₀, DifferentiableAt ℂ τ t from h), c.eventually p]
    with y hy q
  have s : ContDiffAt ℝ ∞ τ y := coefficientNorm.matrix_linear_prop_lem_10 L.PolynomialRingsNs498 hy
  refine ⟨contDiffAt_pi.2 fun j => ?_, fun j k => ⟨?_, ?_⟩⟩
  · refine ContDiffAt.sum (s := Finset.univ) (f := fun i z => θ (τ z) i * fderiv ℝ τ z (Pi.single j 1) i) fun i _ => ?_
    exact (contDiffAt_pi.1 (q.1.comp y s) i).mul
      (contDiffAt_pi.1 ((s.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const) i)
  · rw [(CoreArithmeticNs1234.both s hy q.1 j k).1, Finset.sum_comm]
    simp only [pull, Matrix.mul_apply, Finset.sum_mul, (q.2 _ _).1]
    rfl
  · rw [(CoreArithmeticNs1234.both s hy q.1 j k).2, (CoreArithmeticNs1234.both s hy q.1 k j).2, (s.isSymmSndFDerivAt (by simp)).eq (Pi.single k 1),
      Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_)
    rw [(q.2 l i).2]
    ring

end ProjectiveVarieties.CoreArithmeticNs3214
