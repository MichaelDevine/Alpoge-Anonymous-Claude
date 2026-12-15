import Proofs.CoreArithmetic.MatrixLinearNs6MatrixExistsPred248
import Proofs.MatrixLinear.LMatrixLinear406

set_option autoImplicit false
noncomputable section
namespace MixedShimura.MatrixLinearNs6.SchemesCurvesNs116
open Matrix Complex PureShimura PureShimura.L
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 PolynomialRingsNs660 artinGaloisDef_132 absDef_314 coefficientNorm)
open OptimalSubvarieties (linearRecurrenceDef matrixLinearDef_962 combinatorics_graph_eq_lem_20 core_arithmetic_eq_lem_17920 matrix_linear_eq_lem_9940 matrixMatrixDef_14 low absDef_574 matrixLinearDef_1370 tau_2 polynomial_rings_eq_lem_2610 IsConvexMeasureExistsPred2 IsMatrixLinearIffPred110 IsMatrixLinearIffPred122 IsMatrixLinearIffPred138 IsDetIffPred6 MatrixLinearNs2262 MatrixLinearNs1734)
variable {n g r : ℕ}

section
variable {γ X : AbelianHeightsNs14 g ℝ} (h : γ ∈ symplecticGroup (Fin g) ℝ)
include h
theorem core_arithmetic_le_lem_4728 : γ * γ⁻¹ = 1 := mul_nonsing_inv _ (SymplecticGroup.symplectic_det h)
theorem core_arithmetic_le_lem_2850 : γ⁻¹ * γ = 1 := nonsing_inv_mul _ (SymplecticGroup.symplectic_det h)
theorem matrix_linear_eq_of_ideal_lem {A B : AbelianHeightsNs14 g ℝ} (e : A * γ = B * γ) : A = B := by rw [← mul_one A, ← core_arithmetic_le_lem_4728 h, ← mul_assoc, e, mul_assoc, core_arithmetic_le_lem_4728 h, mul_one]
theorem IsCardProdExistsPred12 : γᵀ * J (Fin g) ℝ = J (Fin g) ℝ * γ⁻¹ := matrix_linear_eq_of_ideal_lem h (by rw [SymplecticGroup.mem_iff'.1 h, mul_assoc, core_arithmetic_le_lem_2850 h, mul_one])
theorem matrix_det_prod_ne_zero_lem : J (Fin g) ℝ * γ = γ⁻¹ᵀ * J (Fin g) ℝ := by
  conv_rhs => rw [← SymplecticGroup.mem_iff'.1 h, ← mul_assoc, ← mul_assoc, ← transpose_mul, core_arithmetic_le_lem_4728 h, transpose_one, one_mul]
theorem matrix_linear_mem_lem_1564 : γ⁻¹ ∈ symplecticGroup (Fin g) ℝ := SymplecticGroup.mem_iff'.2 (by rw [← matrix_det_prod_ne_zero_lem h, mul_assoc, core_arithmetic_le_lem_4728 h, mul_one])
theorem matrix_linear_eq_lem_504 (x : PolynomialRingsNs660 X) : PolynomialRingsNs660 (γ * X * γ⁻¹) := by
  rw [PolynomialRingsNs660] at x ⊢
  rw [transpose_mul, transpose_mul]
  linear_combination (norm := noncomm_ring) γ⁻¹ᵀ * x * γ⁻¹ + γ⁻¹ᵀ * Xᵀ * IsCardProdExistsPred12 h + matrix_det_prod_ne_zero_lem h * X * γ⁻¹
theorem matrix_linear_eq_lem_3602 (p q : MatrixLinearNs2262 g r ℝ) : matrixLinearDef_962 (γ * p) (γ * q) = matrixLinearDef_962 p q := by
  have e : ∀ p q : MatrixLinearNs2262 g r ℝ, (γ * p)ᵀ * J (Fin g) ℝ * (γ * q) = pᵀ * J (Fin g) ℝ * q := fun p q => by
    rw [transpose_mul, Matrix.mul_assoc pᵀ, IsCardProdExistsPred12 h, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc γ⁻¹, core_arithmetic_le_lem_2850 h, Matrix.one_mul,
      Matrix.mul_assoc]
  rw [matrixLinearDef_962, matrixLinearDef_962, e, e]
end
theorem matrix_eq_lem_1588 {X : AbelianHeightsNs14 g ℝ} (x : PolynomialRingsNs660 X) (p q : MatrixLinearNs2262 g r ℝ) : matrixLinearDef_962 p (X * q) = -(qᵀ * (J (Fin g) ℝ * X) * p) - pᵀ * (J (Fin g) ℝ * X) * q := by
  rw [matrixLinearDef_962, transpose_mul, Matrix.mul_assoc qᵀ, eq_neg_of_add_eq_zero_left x]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
theorem matrix_exists_lem_142 (p q : MatrixLinearNs2262 g r ℝ) : matrixLinearDef_962 p (-q) = -matrixLinearDef_962 p q := by
  simp only [matrixLinearDef_962, transpose_neg, Matrix.mul_neg, Matrix.neg_mul]; abel
theorem submodule_eq_lem_354 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : ∃ γ ∈ symplecticGroup (Fin g) ℝ, artinGaloisDef_132 τ * γ = γ * J (Fin g) ℝ := by
  obtain ⟨P', P, -, i', e, -⟩ := matrix_exists_lem_154 h.2 (T := 1) (by simp)
  have i := mul_eq_one_comm.1 i'
  have t : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, i', transpose_one]
  have t' := mul_eq_one_comm.1 t
  have x : (τ.map re)ᵀ = τ.map re := h.1.map re
  have y : (τ.map im)⁻¹ = P' * P'ᵀ := inv_eq_left_inv (by rw [e, mul_assoc, ← mul_assoc P'ᵀ, t', one_mul, i'])
  refine ⟨fromBlocks Pᵀ (τ.map re * P') 0 P', SymplecticGroup.mem_iff.2 ?_, ?_⟩
  · simp [J, fromBlocks_transpose, fromBlocks_multiply, mul_assoc, ← mul_assoc Pᵀ, i', t, x]
  · rw [artinGaloisDef_132, y, e]
    simp [J, fromBlocks_multiply, mul_assoc, add_mul, t', i]

theorem matrix_linear_eq_lem_2578 (c : ℝ) (a : AbelianHeightsNs14 g ℝ) (v : MatrixLinearNs2262 g r ℝ) (S : MatrixLinearNs1734 r ℝ) : matrixMatrixDef_14 (linearRecurrenceDef c a v S) = linearRecurrenceDef (c : ℂ) (matrixMatrixDef_14 a) (matrixMatrixDef_14 v) (matrixMatrixDef_14 S) := by
  have e : ∀ i j, ((J (Fin g) ℝ i j : ℝ) : ℂ) = J (Fin g) ℂ i j := by rintro (i | i) (j | j) <;> simp [J, one_apply, apply_ite ofReal]
  ext i j
  obtain ⟨i | i | i, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective j <;>
    simp [matrixMatrixDef_14, linearRecurrenceDef, core_arithmetic_eq_lem_17920, mul_apply, e, one_apply, apply_ite ofReal]
def matrixLinearDef_36 (X : AbelianHeightsNs14 g ℝ) (v : MatrixLinearNs2262 g r ℝ) (B : MatrixLinearNs1734 r ℝ) : AbelianHeightsNs14 (g + r) ℝ := linearRecurrenceDef 0 X (-(X * v)) (-((2 : ℝ) • B) - (2 : ℝ)⁻¹ • matrixLinearDef_962 v (X * v))
def matrixLinearDef_1312 (v : MatrixLinearNs2262 g r ℝ) (A : MatrixLinearNs1734 r ℝ) : AbelianHeightsNs14 (g + r) ℝ := linearRecurrenceDef 1 0 v ((2 : ℝ) • A)
def matrixLinearDef_1328 (μ : IsPolynomialRingsEqPred490 n ℂ) : IsPolynomialRingsEqPred490 n ℝ := fun i => -2 * (μ i).im
def IsMvpolyPolyMvpolyLePred2 (μ : IsPolynomialRingsEqPred490 n ℂ) : IsPolynomialRingsEqPred490 n ℝ := fun i => 2 * (μ i).re
theorem matrix_linear_eq_lem_9442 (a : CoreArithmeticNs1920 n ℝ) (μ : IsPolynomialRingsEqPred490 n ℂ) : matrixLinearDef_1328 (a.map ofReal *ᵥ μ) = a *ᵥ matrixLinearDef_1328 μ := by
  ext i; simp [matrixLinearDef_1328, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
theorem matrix_linear_eq_lem_9416 (a : CoreArithmeticNs1920 n ℝ) (μ : IsPolynomialRingsEqPred490 n ℂ) : IsMvpolyPolyMvpolyLePred2 (a.map ofReal *ᵥ μ) = a *ᵥ IsMvpolyPolyMvpolyLePred2 μ := by
  ext i; simp [IsMvpolyPolyMvpolyLePred2, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
theorem abs_prod_exists_lem_2 : PolynomialRingsNs660 (0 : AbelianHeightsNs14 g ℝ) := by simp [PolynomialRingsNs660]

variable {ρ : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] AbelianHeightsNs14 (g + r) ℚ} {T : ArtinGaloisNs1088 (g + r)} {μ : IsPolynomialRingsEqPred490 n ℂ} {p : AbelianHeightsNs14 (g + r) ℝ} {a : CoreArithmeticNs1920 n ℝ}
theorem schemes_curves_eq_lem_3040 (MatrixLinearNs328 : IsMatrixLinearIffPred110) (MatrixLinearNs2616 : IsDetIffPred6) : ArtinGaloisNs1958 ρ T μ ↔ T ∈ absDef_574 g r ∧ artinGaloisDef_56 ρ ℝ (matrixLinearDef_1328 μ) = matrixLinearDef_36 (artinGaloisDef_132 (tau_2 T)) (polynomial_rings_eq_lem_2610 T) ((matrixLinearDef_1370 T).map im) ∧
    artinGaloisDef_56 ρ ℝ (IsMvpolyPolyMvpolyLePred2 μ) = matrixLinearDef_1312 (polynomial_rings_eq_lem_2610 T) ((matrixLinearDef_1370 T).map re) := and_congr_right fun h => by
  have k : ∀ x : IsPolynomialRingsEqPred490 n ℝ, artinGaloisDef_56 ρ ℂ (mvpoly_poly_eq_lem_10 x) = matrixMatrixDef_14 (artinGaloisDef_56 ρ ℝ x) := fun x => by
    ext; simp [artinGaloisDef_56, matrixMatrixDef_14, mvpoly_poly_eq_lem_10, Fintype.linearCombination_apply, Matrix.sum_apply]
  have e : (2 * I) • μ = mvpoly_poly_eq_lem_10 (matrixLinearDef_1328 μ) + I • mvpoly_poly_eq_lem_10 (IsMvpolyPolyMvpolyLePred2 μ) := funext fun i => Complex.ext (by simp [mvpoly_poly_eq_lem_10, matrixLinearDef_1328, IsMvpolyPolyMvpolyLePred2]) (by simp [mvpoly_poly_eq_lem_10, matrixLinearDef_1328, IsMvpolyPolyMvpolyLePred2])
  have f : OptimalSubvarieties.matrixLinearDef_1292 T = matrixMatrixDef_14 (matrixLinearDef_36 (artinGaloisDef_132 (tau_2 T)) (polynomial_rings_eq_lem_2610 T) ((matrixLinearDef_1370 T).map im)) + I • matrixMatrixDef_14 (matrixLinearDef_1312 (polynomial_rings_eq_lem_2610 T) ((matrixLinearDef_1370 T).map re)) := by
    rw [(MatrixLinearNs2616 g r T h).2.2.1, matrixLinearDef_36, matrixLinearDef_1312, matrix_linear_eq_lem_2578, matrix_linear_eq_lem_2578, ((MatrixLinearNs328 g r).1 ℂ _ _ _ _ _ _ _ _ _).1]
    generalize matrixLinearDef_962 (polynomial_rings_eq_lem_2610 T) (artinGaloisDef_132 (tau_2 T) * polynomial_rings_eq_lem_2610 T) = K
    generalize artinGaloisDef_132 (tau_2 T) * polynomial_rings_eq_lem_2610 T = W
    congr 1
    · simp
    all_goals ext i j; refine Complex.ext ?_ ?_ <;> simp [matrixMatrixDef_14]
  rw [f, ← map_smul, e, map_add, map_smul, k, k, eq_comm]
  simp [← Matrix.ext_iff, matrixMatrixDef_14, Complex.ext_iff, forall_and]

theorem matrix_linear_eq_lem_120 (l : coefficientNorm) (MatrixLinearNs328 : IsMatrixLinearIffPred110) (M2 : IsMatrixLinearIffPred122) (LinearRecurrenceNs110 : IsMatrixLinearIffPred138) (MatrixLinearNs2616 : IsDetIffPred6) {γ : AbelianHeightsNs14 g ℝ} (s : γ ∈ symplecticGroup (Fin g) ℝ) {b : MatrixLinearNs2262 g r ℝ}
    {c : MatrixLinearNs1734 r ℝ} (cs : c.IsSymm) (A : MatrixLinearNs2008 ρ ℝ (combinatorics_graph_eq_lem_20 γ b c) a) (h : ArtinGaloisNs1958 ρ T μ) {τ : ArtinGaloisNs1088 g} (t : τ ∈ absDef_314 g) (e : artinGaloisDef_132 τ = γ * artinGaloisDef_132 (tau_2 T) * γ⁻¹) :
    ArtinGaloisNs1958 ρ (IsConvexMeasureExistsPred2 τ (γ * polynomial_rings_eq_lem_2610 T + b) (matrixLinearDef_1370 T + matrixMatrixDef_14 (c + (2 : ℝ)⁻¹ • matrixLinearDef_962 b (γ * polynomial_rings_eq_lem_2610 T)))) (a.map ofReal *ᵥ μ) := by
  obtain ⟨m, x, y⟩ := (schemes_curves_eq_lem_3040 MatrixLinearNs328 MatrixLinearNs2616).1 h
  obtain ⟨m', p1, p2, core_arithmetic_ne_zero_lem_70, -⟩ := (LinearRecurrenceNs110 g r).2.1 τ t (γ * polynomial_rings_eq_lem_2610 T + b) _ (((LinearRecurrenceNs110 g r).1 T m).2.1.add
    ((cs.add (((MatrixLinearNs328 g r).1 ℝ 0 0 0 0 0 b (γ * polynomial_rings_eq_lem_2610 T) 0 0).2.2.2.1.smul (2 : ℝ)⁻¹)).map ofReal))
  have k := (((M2 g r).1 ℝ).2.2 γ s b c).2.2
  have w : γ * (artinGaloisDef_132 (tau_2 T) * polynomial_rings_eq_lem_2610 T) = artinGaloisDef_132 τ * (γ * polynomial_rings_eq_lem_2610 T) := by
    rw [e, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc γ⁻¹, core_arithmetic_le_lem_2850 s, Matrix.one_mul]
  refine (schemes_curves_eq_lem_3040 MatrixLinearNs328 MatrixLinearNs2616).2 ⟨m', matrix_linear_eq_of_ideal_lem A.1 ?_, matrix_linear_eq_of_ideal_lem A.1 ?_⟩
  · erw [p1, p2, core_arithmetic_ne_zero_lem_70]
    rw [matrix_linear_eq_lem_9442, A.2.2, x, matrixLinearDef_36, k _ _ _ _ ((l g).1 (tau_2 T) m.2).2.1, matrixLinearDef_36, ← e, ← matrix_linear_eq_lem_3602 s (polynomial_rings_eq_lem_2610 T), Matrix.mul_neg, w, matrix_exists_lem_142]
    congr 2
    · rw [Matrix.mul_add]; module
    · rw [show (matrixLinearDef_1370 T + (c + (2 : ℝ)⁻¹ • matrixLinearDef_962 b (γ * polynomial_rings_eq_lem_2610 T)).map ofReal).map im = (matrixLinearDef_1370 T).map im from by ext; simp [-ofReal_add]]
      simp only [matrix_eq_lem_1588 ((l g).1 _ t).2.1]
      simp only [transpose_add, Matrix.add_mul, Matrix.mul_add]
      module
  · erw [p2, core_arithmetic_ne_zero_lem_70]
    rw [matrix_linear_eq_lem_9416, A.2.2, y, matrixLinearDef_1312, k _ _ _ _ abs_prod_exists_lem_2, matrixLinearDef_1312]
    congr 2
    · simp
    · simp
    · rw [show (matrixLinearDef_1370 T + (c + (2 : ℝ)⁻¹ • matrixLinearDef_962 b (γ * polynomial_rings_eq_lem_2610 T)).map ofReal).map re = (matrixLinearDef_1370 T).map re + (c + (2 : ℝ)⁻¹ • matrixLinearDef_962 b (γ * polynomial_rings_eq_lem_2610 T)) from by
        ext; simp [-ofReal_add], show matrixLinearDef_962 b (γ * 0 * γ⁻¹ * b) = 0 by simp [matrixLinearDef_962]]
      module

theorem matrix_linear_prop_lem_1086 (l : coefficientNorm) (MatrixLinearNs328 : IsMatrixLinearIffPred110) (M2 : IsMatrixLinearIffPred122) (LinearRecurrenceNs110 : IsMatrixLinearIffPred138) (MatrixLinearNs2616 : IsDetIffPred6)
    (ce : ∀ g (X : AbelianHeightsNs14 g ℝ), X * X = -1 → (-(J (Fin g) ℝ * X)).PosDef → ∃ τ ∈ absDef_314 g, artinGaloisDef_132 τ = X) (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4) (matrix_linear_nonempty_lem_12 : IsPolynomialRingsExistsPred100) : IsConvexMeasureEventuallyPred32 := by
  intro n g r 𝔲 D ρ T₀ μ₀ P h₀
  obtain ⟨inj, IsMatrixLinearLePred72, matrix_linear_le_of_matrix_lem_2, -, -, g2⟩ := complexAnalyticDef_134 n g r 𝔲 D ρ P ℝ
  have matrixLinearDef_510 := (matrix_linear_nonempty_lem_12 n g r 𝔲 D ρ T₀ μ₀ P h₀).2
  have keep : ∀ p a, MatrixLinearNs2008 ρ ℝ p a → ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, a.map ofReal *ᵥ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := fun p a A μ m => by
    obtain ⟨γ, s, b, c, cs, rfl⟩ := (((M2 g r).1 ℝ).1 p).1 ⟨A.1, A.2.1⟩
    obtain ⟨T, h⟩ := (matrixLinearDef_510 μ).1 m
    obtain ⟨witt_subspace_eq_lem_336, -, core_arithmetic_exists_lem_182, -⟩ := (l g).1 (tau_2 T) h.1.2
    obtain ⟨τ, t, e⟩ := ce g (γ * artinGaloisDef_132 (tau_2 T) * γ⁻¹) (by
      linear_combination (norm := noncomm_ring) γ * artinGaloisDef_132 (tau_2 T) * core_arithmetic_le_lem_2850 s * artinGaloisDef_132 (tau_2 T) * γ⁻¹ + γ * witt_subspace_eq_lem_336 * γ⁻¹ - core_arithmetic_le_lem_4728 s) (by
      have := core_arithmetic_exists_lem_182.conjTranspose_mul_mul_same (B := γ⁻¹) (mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ (core_arithmetic_le_lem_2850 s)))
      rwa [conjTranspose_eq_transpose_of_trivial, MatrixLinearNs2372.matrixMatrixDef_250, mul_neg, neg_mul, ← mul_assoc, ← matrix_det_prod_ne_zero_lem s, mul_assoc (J _ _), mul_assoc (J _ _)] at this)
    exact (matrixLinearDef_510 _).2 ⟨_, matrix_linear_eq_lem_120 l MatrixLinearNs328 M2 LinearRecurrenceNs110 MatrixLinearNs2616 s cs A h t e⟩
  have core_arithmetic_eq_of_matrix_lem_476 : ∀ T μ, ArtinGaloisNs1958 ρ T μ → artinGaloisDef_56 ρ ℝ (ad D.L ℝ (IsMvpolyPolyMvpolyLePred2 μ) *ᵥ matrixLinearDef_1328 μ) = linearRecurrenceDef 0 0 0 ((4 : ℝ) • (matrixLinearDef_1370 T).map im) := fun T μ h => by
    obtain ⟨m, x, y⟩ := (schemes_curves_eq_lem_3040 MatrixLinearNs328 MatrixLinearNs2616).1 h
    rw [matrix_linear_le_of_matrix_lem_2, x, y, matrixLinearDef_36, matrixLinearDef_1312, ((MatrixLinearNs328 g r).1 ℝ _ _ 0 _ _ _ _ _ _).2.2.2.2 abs_prod_exists_lem_2 ((l g).1 (tau_2 T) m.2).2.1, matrix_exists_lem_142]
    congr 1
    · simp
    · simp
    · module
  refine ⟨fun p a A => ?_, fun T μ h e => ?_, fun a A T μ T' h h' => ?_⟩
  · have u : IsUnit a := mulVec_injective_iff_isUnit.1 fun x y e => inj (by
      rw [← one_mul (artinGaloisDef_56 ρ ℝ x), ← core_arithmetic_le_lem_2850 A.1, mul_assoc, ← A.2.2, show a *ᵥ x = a *ᵥ y from e, A.2.2, ← mul_assoc, core_arithmetic_le_lem_2850 A.1, one_mul])
    have d := (isUnit_iff_isUnit_det a).1 u
    refine ⟨d.ne_zero, fun x => mulVec_injective (funext fun y => inj (matrix_linear_eq_of_ideal_lem A.1 ?_)), fun x m => inj (matrix_linear_eq_of_ideal_lem A.1 ?_),
      (Set.image_subset_iff.2 (keep p a A)).antisymm fun μ m => ⟨_, keep p⁻¹ a⁻¹ ⟨matrix_linear_mem_lem_1564 A.1, fun j => ?_, fun x => matrix_linear_eq_of_ideal_lem A.1 ?_⟩ μ m, ?_⟩⟩
    · rw [← mulVec_mulVec, ← mulVec_mulVec, A.2.2, matrix_linear_le_of_matrix_lem_2, matrix_linear_le_of_matrix_lem_2]
      linear_combination (norm := noncomm_ring) artinGaloisDef_56 ρ ℝ (a *ᵥ y) * A.2.2 x + A.2.2 y * artinGaloisDef_56 ρ ℝ x - artinGaloisDef_56 ρ ℝ (a *ᵥ x) * A.2.2 y - A.2.2 x * artinGaloisDef_56 ρ ℝ y
    · obtain ⟨S, e⟩ := (g2 x).1 m
      obtain ⟨γ, s, b, c, -, rfl⟩ := (((M2 g r).1 ℝ).1 p).1 ⟨A.1, A.2.1⟩
      rw [A.2.2, e, (((M2 g r).1 ℝ).2.2 γ s b c).2.2 _ _ _ _ abs_prod_exists_lem_2]
      simp [matrixLinearDef_962]
    · conv_lhs => rw [← A.2.1 j, mulVec_mulVec, core_arithmetic_le_lem_2850 A.1, one_mulVec]
    · have := A.2.2 (a⁻¹ *ᵥ x)
      rw [mulVec_mulVec, mul_nonsing_inv a d, one_mulVec] at this
      rw [mul_assoc, core_arithmetic_le_lem_2850 A.1, mul_one, mul_assoc, this, ← mul_assoc, core_arithmetic_le_lem_2850 A.1, one_mul]
    · show ofRealHom.mapMatrix a *ᵥ ofRealHom.mapMatrix a⁻¹ *ᵥ μ = μ
      rw [mulVec_mulVec, ← map_mul, mul_nonsing_inv a d, map_one, one_mulVec]
  · obtain ⟨α, s, f⟩ := submodule_eq_lem_354 (τ := tau_2 T) h.1.2
    obtain ⟨β, s', f'⟩ := submodule_eq_lem_354 (τ := tau_2 T₀) h₀.1.2
    obtain ⟨γ, s, f⟩ : ∃ γ ∈ symplecticGroup (Fin g) ℝ, artinGaloisDef_132 (tau_2 T₀) = γ * artinGaloisDef_132 (tau_2 T) * γ⁻¹ :=
      have k := mul_mem s' (matrix_linear_mem_lem_1564 s)
      ⟨_, k, matrix_linear_eq_of_ideal_lem k (by
        rw [mul_assoc _ _ (β * α⁻¹), core_arithmetic_le_lem_2850 k, mul_one, ← mul_assoc, f']
        exact matrix_linear_eq_of_ideal_lem s (by rw [mul_assoc, core_arithmetic_le_lem_2850 s, mul_one, mul_assoc, f, mul_assoc, ← mul_assoc α⁻¹, core_arithmetic_le_lem_2850 s, one_mul]))⟩
    have bs := fun p q : MatrixLinearNs2262 g r ℝ => ((MatrixLinearNs328 g r).1 ℝ 0 0 0 0 0 p q 0 0).2.2.2.1
    obtain ⟨b, artin_galois_le_lem_2990⟩ : ∃ b, γ * polynomial_rings_eq_lem_2610 T + b = polynomial_rings_eq_lem_2610 T₀ := ⟨_, add_sub_cancel _ _⟩
    obtain ⟨c, cs, mvpoly_poly_eq_lem_1066⟩ : ∃ c : MatrixLinearNs1734 r ℝ, c.IsSymm ∧ matrixLinearDef_1370 T + matrixMatrixDef_14 (c + (2 : ℝ)⁻¹ • matrixLinearDef_962 b (γ * polynomial_rings_eq_lem_2610 T)) = matrixLinearDef_1370 T₀ :=
      ⟨(matrixLinearDef_1370 T₀ - matrixLinearDef_1370 T).map re - _, ((((LinearRecurrenceNs110 g r).1 _ h₀.1).2.1.sub ((LinearRecurrenceNs110 g r).1 _ h.1).2.1).map re).sub ((bs _ _).smul _), by
        rw [sub_add_cancel]
        exact Matrix.ext fun i j => Complex.ext (by simp [matrixMatrixDef_14]) (by simpa [matrixMatrixDef_14] using congrFun₂ e i j)⟩
    have k : ∀ x, ∃ y, artinGaloisDef_56 ρ ℝ y * combinatorics_graph_eq_lem_20 γ b c = combinatorics_graph_eq_lem_20 γ b c * artinGaloisDef_56 ρ ℝ x := fun x => by
      obtain ⟨t, X, v, S, a, a', q⟩ := (IsMatrixLinearLePred72 _).1 ⟨x, rfl⟩
      rw [q, (((M2 g r).1 ℝ).2.2 γ s b c).2.2 _ _ _ _ a]
      exact ((IsMatrixLinearLePred72 _).2 ⟨_, _, _, _, matrix_linear_eq_lem_504 s a, ((a'.add (bs _ _)).sub ((bs _ _).smul _)).add (cs.smul _), rfl⟩).imp fun _ z => by rw [z]
    choose y hy using fun i => k (Pi.single i 1)
    have q := (((M2 g r).1 ℝ).1 _).2 ⟨γ, s, b, c, cs, rfl⟩
    have A : MatrixLinearNs2008 ρ ℝ (combinatorics_graph_eq_lem_20 γ b c) (of y)ᵀ := ⟨q.1, q.2, fun x => by
      conv_rhs => rw [pi_eq_sum_univ' x]
      rw [show (of y)ᵀ *ᵥ x = ∑ i, x i • y i from by ext; simp [mulVec, dotProduct, mul_comm]]
      simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hy]⟩
    have := matrix_linear_eq_lem_120 l MatrixLinearNs328 M2 LinearRecurrenceNs110 MatrixLinearNs2616 s cs A h h₀.1.2 f
    erw [artin_galois_le_lem_2990, mvpoly_poly_eq_lem_1066, ((LinearRecurrenceNs110 g r).1 _ h₀.1).1] at this
    exact ⟨_, _, A, (complexAnalyticDef_134 n g r 𝔲 D ρ P ℂ).1 (smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) (this.2.symm.trans h₀.2))⟩
  · have e := core_arithmetic_eq_of_matrix_lem_476 _ _ h'
    rw [matrix_linear_eq_lem_9442, matrix_linear_eq_lem_9416, mulVec_mulVec, ← A.2.1, ← mulVec_mulVec, A.2.2.1 _ ((g2 _).2 ⟨_, core_arithmetic_eq_of_matrix_lem_476 _ _ h⟩), core_arithmetic_eq_of_matrix_lem_476 _ _ h] at e
    exact smul_right_injective _ four_ne_zero (((MatrixLinearNs328 g r).1 ℝ _ _ 0 _ _ _ _ _ _).2.1.1 e).2.2.2.symm

end MixedShimura.MatrixLinearNs6.SchemesCurvesNs116
