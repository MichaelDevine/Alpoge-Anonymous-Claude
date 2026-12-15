import Proofs.MatrixLinear.CoreArithmeticNs2402PolynomialRingsExists
import Proofs.CoreArithmetic.CoreArithmeticNs1734MatrixLinearNs1250

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
open Matrix
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l p N M : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k c G G' Γ Γ' : CoreArithmeticNs1920 n A} {Z : IsPolynomialRingsEqPred490 n A} {φ : A →+* A}

theorem core_arithmetic_prop_of_ideal_prime_lem_6 {Q : ∀ (_ : ℕ) {n l : ℕ}, ArtinGaloisNs1828 n l → (Fin l → ℤ) → MatrixLinearNs1452.ArtinGaloisFramesNs l → ℕ → Prop}
    (h : ∀ p n l (H : ArtinGaloisNs1828 n l) μ Λ c, p.Prime → 3 < p →
      (∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → ArtinGaloisNs636 H μ A) → Q p H μ Λ c) : MatrixLinearStruct116 Q :=
  fun n l H s => (IsMatrixLinearPropPred s).imp fun c a => ⟨a.1, fun Λ p μ hp b w => h p n l H μ Λ c hp (a.2 p μ hp b w).1 (a.2 p μ hp b w).2⟩
theorem matrix_linear_eq_lem_128 (h : MatrixLinearNs1720 p A) : (p : A) ∈ Ideal.jacobson ⊥ :=
  have := h.2
  IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self _)
theorem artin_galois_eq_lem_4024 (M : CoreArithmeticNs1920 n A) (N : ℕ) : (M.map (φ ^ N : A →+* A)).map φ = M.map (φ ^ (N + 1) : A →+* A) := by
  rw [pow_succ']; rfl
theorem matrix_abs_eq_lem_48 (h : ConvexMeasureCellNs6 φ G G' c) (N : ℕ) : IsAbsPropPred12 φ G' N * c = c.map (φ ^ N : A →+* A) * IsAbsPropPred12 φ G N := by
  induction N with
  | zero => exact (one_mul c).trans (mul_one c).symm
  | succ N ih => rw [IsAbsPropPred12, IsAbsPropPred12, mul_assoc, h, ← mul_assoc, ← Matrix.map_mul, ih, Matrix.map_mul, artin_galois_eq_lem_4024, mul_assoc]
theorem matrix_abs_eq_lem_30 (N : ℕ) : IsAbsPropPred12 φ G (N + 1) = G.map (φ ^ N : A →+* A) * IsAbsPropPred12 φ G N := by
  induction N with
  | zero => exact ((congrArg (· * G) (Matrix.map_one _ (map_zero φ) (map_one φ))).trans (one_mul G)).trans (mul_one G).symm
  | succ N ih => rw [← artin_galois_eq_lem_4024]; exact (congrArg (·.map φ * G) ih).trans ((congrArg (· * G) Matrix.map_mul).trans (mul_assoc _ _ _))
theorem matrix_det_eq_zero_lem_2 {G'' c' : CoreArithmeticNs1920 n A} (a : ConvexMeasureCellNs6 φ G G' c) (b : ConvexMeasureCellNs6 φ G' G'' c') : ConvexMeasureCellNs6 φ G G'' (c' * c) := by
  rw [ConvexMeasureCellNs6, ← mul_assoc, b, mul_assoc, a, Matrix.map_mul, mul_assoc]
theorem matrix_eq_lem_2070 (a : ConvexMeasureCellNs6 φ G G' c) (u : IsUnit c.det) : ConvexMeasureCellNs6 φ G' G c⁻¹ := by
  rw [ConvexMeasureCellNs6, ← mul_nonsing_inv_cancel_right c G' u, a, ← mul_assoc, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ u,
    Matrix.map_one _ (map_zero φ) (map_one φ), one_mul]
theorem wittSubspaceDef_846 {ψ : B →+* B} (a : ConvexMeasureCellNs6 φ G G' c) (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) : ConvexMeasureCellNs6 ψ (G.map τ) (G'.map τ) (c.map τ) := by
  rw [ConvexMeasureCellNs6, ← Matrix.map_mul, a, Matrix.map_mul]
  exact congrArg (· * _) (Matrix.ext fun i j => (DFunLike.congr_fun e _).symm)
theorem prime_eventually_lem_4 (a : coreArithmeticDef_382 p H μ Λ G) (τ : A →+* B) : coreArithmeticDef_382 p H μ Λ (G.map τ) :=
  let ⟨_, a, e⟩ := a; ⟨_, polynomial_rings_prop_lem_392 a τ, by rw [e, Matrix.map_mul, linear_recurrence_eq_lem_474]⟩
theorem schemes_curves_eq_lem_1120 (a : CoreArithmeticNs3786 p H Λ N Γ) (b : CoreArithmeticNs3786 p H Λ M Γ') : CoreArithmeticNs3786 p H Λ (N + M) (Γ * Γ') := by
  obtain ⟨a1, ⟨u, a2⟩, a3⟩ := a
  obtain ⟨mvpoly_poly_eq_lem_1986, ⟨v, polynomial_rings_eq_lem_4406⟩, polynomial_rings_eq_lem_3516⟩ := b
  refine ⟨fun x => ?_, ⟨v * u, ?_⟩, IsMultiplicativeSpectrumPoint.mul (H := H) (S := Λ) (T := Λ) (U := Λ) a3 polynomial_rings_eq_lem_3516 fun _ s _ t => Λ.add_mem s t⟩
  · rw [pow_add, mul_smul, mul_assoc, ← mul_smul_comm, mvpoly_poly_eq_lem_1986, ← mul_assoc, ← smul_mul_assoc, a1, mulVec_mulVec, mul_assoc]
  · rw [mul_assoc, ← mul_assoc Γ', polynomial_rings_eq_lem_4406, smul_mul_assoc, one_mul, mul_smul_comm, a2, smul_smul, ← pow_add, mul_add, add_comm]
theorem core_arithmetic_eq_lem_1586 (a : CoreArithmeticNs3786 p H Λ N Γ) (τ : A →+* B) : CoreArithmeticNs3786 p H Λ N (Γ.map τ) := by
  obtain ⟨a1, ⟨u, a2⟩, a3⟩ := a
  refine ⟨fun x => by simpa using linear_recurrence_eq_lem_36 τ a1 x, ⟨u.map τ, ?_⟩, IsMultiplicativeSpectrumPoint.map (H := H) (S := Λ) a3 τ⟩
  rw [← Matrix.map_mul, a2]
  ext i j
  simp [one_apply, apply_ite τ]
theorem core_arithmetic_eq_lem_7518 (a : IsArtinGaloisNeZeroPred6 H Λ g) : CoreArithmeticNs3786 p H Λ 0 g :=
  ⟨fun x => by rw [pow_zero, one_smul, a.1.2], ⟨g⁻¹, by rw [mul_nonsing_inv _ (det_eq_of_matrix_lem_126 a), pow_zero, one_smul]⟩, a.2⟩
theorem core_arithmetic_eq_lem_4844 (a : IsArtinGaloisNeZeroPred6 H Λ g) (b : CoreArithmeticNs3786 p H Λ N Γ) (d : IsArtinGaloisNeZeroPred6 H Λ g') : CoreArithmeticNs3786 p H Λ N (g * Γ * g') := by
  simpa using schemes_curves_eq_lem_1120 (schemes_curves_eq_lem_1120 (core_arithmetic_eq_lem_7518 a) b) (core_arithmetic_eq_lem_7518 (p := p) d)
theorem det_eq_lem_190 (r : IsRegular (p : A)) (a : CoreArithmeticNs3786 p H Λ N Γ) : IsRegular Γ.det := by
  obtain ⟨u, e⟩ := a.2.1
  have := congrArg det e
  rw [det_mul, det_smul, det_one, mul_one] at this
  exact (isRegular_mul_iff.1 (this ▸ (r.pow _).pow _)).1
theorem zmodZmodDef (l : Lift p φ) (r : IsCoreArithmeticDvdPred p A) {a : A} (h : (p : A) ∣ φ a) : (p : A) ∣ a :=
  r a ((dvd_sub_right h).1 (Ideal.mem_span_singleton.1 (l a)))
theorem core_arithmetic_eq_lem_1262 (mvpolyPolyIdealDef_138 : IsIdealPrimeExistsPred12) (hp : p.Prime) {m : ℕ} {ψ : MatrixLinearNs1250 m A →+* MatrixLinearNs1250 m A} (w : IsCoreArithmeticEqPred306 p φ ψ) :
    MvPowerSeries.constantCoeff.comp ψ = φ.comp MvPowerSeries.constantCoeff :=
  ((mvpolyPolyIdealDef_138 p m A φ hp w.1 w.2.1).2.2.2.2.1 A ⊥ inferInstance φ 0 fun _ => zero_mem _).unique
    ⟨RingHom.ext fun a => congrArg MvPowerSeries.constantCoeff (w.2.2.2 a), fun i => by simp [w.2.2.1, hp.ne_zero]⟩
    ⟨rfl, fun i => by simp⟩

end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
