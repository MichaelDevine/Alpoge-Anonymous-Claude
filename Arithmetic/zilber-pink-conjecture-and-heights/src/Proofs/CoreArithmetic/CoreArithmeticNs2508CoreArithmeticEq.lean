import Proofs.CoreArithmetic.CoreArithmeticNs322PolynomialRingsRing

set_option autoImplicit false
noncomputable section
namespace PureShimura.N.CoreArithmeticNs2508
open Matrix Complex Filter Topology PureShimura.PolynomialRingsNs280 MatrixLinearNs642.B PureShimura.N.CoreArithmeticNs322
variable {D : PolynomialRingsNs280}

theorem core_arithmetic_eq_lem_9906 {y : IsPolynomialRingsEqPred490 D.n ℝ} (h : y ∈ D.X) {ξ : IsPolynomialRingsEqPred490 D.n ℂ} (e : D.pm y *ᵥ ξ = ξ) :
    D.e2 ξ * D.pm y = D.pm y ∧ D.e2 ξ *ᵥ mvpoly_poly_eq_lem_10 y = mvpoly_poly_eq_lem_10 y + I • ξ := by
  have a : ad D.L ℂ ξ * D.pm y = 0 := core_arithmetic_eq_zero_lem_684 (convexMeasureDef_696 h) e
  have b : ad D.L ℂ ξ *ᵥ mvpoly_poly_eq_lem_10 y = I • ξ := by rw [matrix_eq_lem_1910, matrix_eq_zero_lem_152 (convexMeasureDef_696 h) e, neg_smul, neg_neg]
  constructor
  · rw [e2, add_mul, add_mul, one_mul, smul_mul_assoc, pow_two, mul_assoc, a, mul_zero, smul_zero, add_zero, add_zero]
  · rw [e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, b, mulVec_smul, matrix_linear_eq_zero_lem_986, smul_zero,
      smul_zero, add_zero]

variable (y₀ y₁ : IsPolynomialRingsEqPred490 D.n ℝ)
def complexAnalyticDef_2 (g : CoreArithmeticNs1920 D.n ℂ) : CoreArithmeticNs1920 D.n ℂ := (matrix_linear_mem_lem_2370 D.L ℂ)⁻¹ * gᵀ * matrix_linear_mem_lem_2370 D.L ℂ
def M (g : CoreArithmeticNs1920 D.n ℂ) : CoreArithmeticNs1920 D.n ℂ := D.pm y₁ * complexAnalyticDef_2 g * D.pm y₀ + (1 - D.pm y₁) * (1 - D.pm y₀)
def Φ (g : CoreArithmeticNs1920 D.n ℂ) : IsPolynomialRingsEqPred490 D.n ℂ := I • ((M y₀ y₁ g)⁻¹ *ᵥ ((D.pm y₁ * complexAnalyticDef_2 g) *ᵥ mvpoly_poly_eq_lem_10 y₀))
theorem matrix_linear_eq_lem_7212 : (matrix_linear_mem_lem_2370 D.L ℂ)⁻¹ * matrix_linear_mem_lem_2370 D.L ℂ = 1 := nonsing_inv_mul _ (det_ne_zero_lem_14 (R := ℂ) D.mem).isUnit
theorem log_height_finrank_eq_lem : complexAnalyticDef_2 (1 : CoreArithmeticNs1920 D.n ℂ) = 1 := by rw [complexAnalyticDef_2, transpose_one, mul_one, matrix_linear_eq_lem_7212]
theorem polynomial_rings_prop_lem_12 {g : CoreArithmeticNs1920 D.n ℂ} (a : MatrixLinearNs34 D g) : g * complexAnalyticDef_2 g = 1 := mul_eq_one_comm.1 (by
  rw [complexAnalyticDef_2, mul_assoc, mul_assoc, ← mul_assoc gᵀ, core_arithmetic_mem_lem_822 a, matrix_linear_eq_lem_7212])
theorem ht (t : ℂ) (Z : IsPolynomialRingsEqPred490 D.n ℂ) : complexAnalyticDef_2 (1 + t • ad D.L ℂ Z) = 1 - t • ad D.L ℂ Z := by
  rw [complexAnalyticDef_2, transpose_add, transpose_one, transpose_smul, mul_assoc, add_mul, one_mul, smul_mul_assoc,
    eq_neg_of_add_eq_zero_left (matrix_eq_zero_lem_202 Z), mul_add, mul_smul_comm, mul_neg, ← mul_assoc, matrix_linear_eq_lem_7212, one_mul, smul_neg,
    sub_eq_add_neg]
theorem absSumDef_22 (x : CoreArithmeticNs2252 D.n) : PolynomialRingsRingNs (coreArithmeticDef_1116 x) fun g : CoreArithmeticNs2252 D.n => D.pm y₁ * complexAnalyticDef_2 g :=
  (PolynomialRingsRingNs.const _).mul (((PolynomialRingsRingNs.const _).mul (PolynomialRingsRingNs.mvpoly_poly_eq_lem_4 (A := fun g : CoreArithmeticNs2252 D.n => g) fun i j =>
    MatrixLinearNs642.MatrixLinearNs844.artinGaloisDef_934 (Φ := fun g : CoreArithmeticNs2252 D.n => g) analyticAt_id i j)).mul (PolynomialRingsRingNs.const _))
theorem AlgClosureLoc2 (x : CoreArithmeticNs2252 D.n) : PolynomialRingsRingNs (coreArithmeticDef_1116 x) fun g : CoreArithmeticNs2252 D.n => M y₀ y₁ g := ((absSumDef_22 y₁ x).mul (PolynomialRingsRingNs.const _)).add (PolynomialRingsRingNs.const _)
variable {y₀ y₁}
theorem coreArithmeticDef_1432 {x : CoreArithmeticNs2252 D.n} (d : (M y₀ y₁ x).det ≠ 0) : PolynomialRingsRingNs (coreArithmeticDef_1116 x) fun g : CoreArithmeticNs2252 D.n => (M y₀ y₁ g)⁻¹ :=
  fun i j => MatrixLinearNs642.MatrixLinearNs844.matrix_linear_eq_of_matrix_det_lem_94 (F := fun g : CoreArithmeticNs2252 D.n => M y₀ y₁ g) (AlgClosureLoc2 y₀ y₁ x) d i j
theorem core_arithmetic_mem_of_det_lem {x : CoreArithmeticNs2252 D.n} (d : (M y₀ y₁ x).det ≠ 0) : AnalyticAt ℂ (E := CoreArithmeticNs2252 D.n) (Φ y₀ y₁) x :=
  core_arithmetic_iff_lem_476.1 (((coreArithmeticDef_1432 d).matrix_linear_eq_lem_120 ((absSumDef_22 y₁ x).matrix_linear_eq_lem_120 (MatrixLinearNs2564.const _))).smul I)

variable (h₀ : y₀ ∈ D.X)
include h₀
theorem MatrixLinearNs328 : M y₀ y₀ 1 = 1 := by
  have s₀ : D.pm y₀ * D.pm y₀ = D.pm y₀ := core_arithmetic_eq_zero_lem_696 (convexMeasureDef_696 h₀)
  rw [M, log_height_finrank_eq_lem]
  linear_combination (norm := noncomm_ring) s₀ + s₀
theorem core_arithmetic_eq_zero_lem_616 (t : ℂ) (Z : IsPolynomialRingsEqPred490 D.n ℂ) :
    Φ y₀ y₀ (1 + t • ad D.L ℂ Z) = 0 + t • (M y₀ y₀ (1 + t • ad D.L ℂ Z))⁻¹ *ᵥ D.pm y₀ *ᵥ Z := by
  have p : D.pm y₀ * ad D.L ℂ (mvpoly_poly_eq_lem_10 y₀) = -I • D.pm y₀ := matrix_linear_eq_of_matrix_lem_1010 (convexMeasureDef_696 h₀)
  have p' : D.pm y₀ *ᵥ mvpoly_poly_eq_lem_10 y₀ = 0 := core_arithmetic_eq_zero_lem_154 (matrix_linear_eq_zero_lem_986 _)
  have := I_mul_I
  rw [Φ, ht, ← mulVec_mulVec, sub_mulVec, one_mulVec, smul_mulVec, matrix_eq_lem_1910 Z, mulVec_sub, p', mulVec_smul, mulVec_neg,
    mulVec_mulVec Z, p, smul_mulVec, zero_sub, smul_neg, neg_neg, mulVec_smul, mulVec_smul]
  match_scalars
  grind
theorem det_deriv_ne_zero_lem (Z : IsPolynomialRingsEqPred490 D.n ℂ) : fderiv ℂ (E := CoreArithmeticNs2252 D.n) (Φ y₀ y₀) (1 : CoreArithmeticNs1920 D.n ℂ) (ad D.L ℂ Z) = D.pm y₀ *ᵥ Z := by
  have d : (M y₀ y₀ 1).det ≠ 0 := by rw [MatrixLinearNs328 h₀, det_one]; exact one_ne_zero
  have l : ∀ A B : CoreArithmeticNs2252 D.n, (M y₀ y₀ A).det ≠ 0 →
      DifferentiableAt ℂ (fun t : ℂ => (M y₀ y₀ (A + t • B))⁻¹ *ᵥ D.pm y₀ *ᵥ Z) 0 := fun A B d =>
    DifferentiableAt.comp 0 (g := fun g : CoreArithmeticNs2252 D.n => (M y₀ y₀ g)⁻¹ *ᵥ D.pm y₀ *ᵥ Z) (f := fun t : ℂ => A + t • B) (by
      rw [zero_smul, add_zero]
      exact (core_arithmetic_iff_lem_476.1 ((coreArithmeticDef_1432 d).matrix_linear_eq_lem_120 (MatrixLinearNs2564.const _))).differentiableAt) (by fun_prop)
  refine (deriv_eq_lem_6 (core_arithmetic_mem_of_det_lem d).differentiableAt (l (1 : CoreArithmeticNs1920 D.n ℂ) (ad D.L ℂ Z) d) fun t => core_arithmetic_eq_zero_lem_616 h₀ t Z).trans ?_
  change (M y₀ y₀ (1 + (0 : ℂ) • ad D.L ℂ Z))⁻¹ *ᵥ D.pm y₀ *ᵥ Z = _
  rw [zero_smul, add_zero, MatrixLinearNs328 h₀, inv_one, one_mulVec]
theorem sum_eq_lem_20 (h₁ : y₁ ∈ D.X) {g : CoreArithmeticNs1920 D.n ℂ} (d : (M y₀ y₁ g).det ≠ 0) :
    D.pm y₀ *ᵥ Φ y₀ y₁ g = Φ y₀ y₁ g ∧ D.pm y₁ *ᵥ complexAnalyticDef_2 g *ᵥ (mvpoly_poly_eq_lem_10 y₀ + I • Φ y₀ y₁ g) = 0 := by
  have s₀ : D.pm y₀ * D.pm y₀ = D.pm y₀ := core_arithmetic_eq_zero_lem_696 (convexMeasureDef_696 h₀)
  have s₁ : D.pm y₁ * D.pm y₁ = D.pm y₁ := core_arithmetic_eq_zero_lem_696 (convexMeasureDef_696 h₁)
  have e : M y₀ y₁ g *ᵥ Φ y₀ y₁ g = I • D.pm y₁ *ᵥ complexAnalyticDef_2 g *ᵥ mvpoly_poly_eq_lem_10 y₀ := by
    rw [Φ, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ d.isUnit, one_mulVec, mulVec_mulVec]
  have c : M y₀ y₁ g * D.pm y₀ = D.pm y₁ * M y₀ y₁ g := by
    rw [M]
    linear_combination (norm := noncomm_ring) (D.pm y₁ * complexAnalyticDef_2 g - (1 - D.pm y₁)) * s₀ - s₁ * (complexAnalyticDef_2 g * D.pm y₀ - (1 - D.pm y₀))
  have a : D.pm y₀ *ᵥ Φ y₀ y₁ g = Φ y₀ y₁ g := sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero d (by
    rw [mulVec_sub, mulVec_mulVec, c, ← mulVec_mulVec, e, mulVec_smul, mulVec_mulVec, s₁, sub_self]))
  refine ⟨a, ?_⟩
  rw [M, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 (D.pm y₀), a, one_mulVec, sub_self,
    mulVec_zero, add_zero] at e
  rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, e, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel]
theorem matrix_linear_eq_lem_120 (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (h₁ : y₁ ∈ D.X) {g : CoreArithmeticNs1920 D.n ℂ} (d : (M y₀ y₁ g).det ≠ 0) (a : MatrixLinearNs34 D g) {y : IsPolynomialRingsEqPred490 D.n ℝ}
    (t : D.SchemesCurvesNs116 (Φ y₀ y₁ g) y₀ y) : IsTensorLiouvilleMemPred2 D g y₁ y := by
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := sum_eq_lem_20 h₀ h₁ d
  obtain ⟨m1, log_sum_prod_exists_lem⟩ := core_arithmetic_eq_lem_9906 h₀ linear_recurrence_eq_lem_486
  obtain ⟨-, n, -, c⟩ := (artinGaloisDef_260 D).2.2 y₀ h₀
  have b := matrix_linear_eq_lem_2506 (matrix_linear_eq_lem_110 a (polynomial_rings_prop_lem_12 a)) ((artinGaloisDef_260 D).1 _ (n _ linear_recurrence_eq_lem_486))
  refine ((c _ _ b (matrix_linear_iff_lem_826 h₀ h₁ b (by rw [mul_assoc, mul_assoc, m1, ← mul_assoc]; exact d)
    (by rwa [← mulVec_mulVec, log_sum_prod_exists_lem]))).2.1 g y a).2 ?_
  rw [← mul_assoc, polynomial_rings_prop_lem_12 a, one_mul]
  exact t

omit h₀
theorem abelian_heights_le_lem_94 : IsConvexMeasureEqPred46 := fun ch artinGaloisDef_260 D y₀ h₀ y₁ h₁ => by
  obtain ⟨-, -, d1, op⟩ := ((ch D).1 y₀ h₀).2 y₁ h₁
  have d : (M y₀ y₁ 1).det ≠ 0 := by rwa [M, log_height_finrank_eq_lem, mul_one]
  refine ⟨Φ y₀ y₁, core_arithmetic_mem_of_det_lem d, fun Z e => e ▸ det_deriv_ne_zero_lem h₀ Z, fun O hO => ?_⟩
  have ev : ∀ᶠ g in 𝓝 (1 : CoreArithmeticNs1920 D.n ℂ), (M y₀ y₁ g).det ≠ 0 :=
    (MatrixLinearNs642.MatrixLinearNs844.det_eq_of_matrix_lem_250 (F := fun g : CoreArithmeticNs2252 D.n => M y₀ y₁ g) (AlgClosureLoc2 y₀ y₁ (1 : CoreArithmeticNs1920 D.n ℂ))).continuousAt.eventually_ne d
  have e1 : Φ y₀ y₁ 1 = D.co y₀ y₁ := by rw [Φ, M, log_height_finrank_eq_lem, mul_one, co]
  have T : Tendsto (Φ y₀ y₁) (𝓝 1) (𝓝[{ξ | D.pm y₀ *ᵥ ξ = ξ}] D.co y₀ y₁) :=
    tendsto_nhdsWithin_iff.2 ⟨by rw [← e1]; exact (core_arithmetic_mem_of_det_lem d).continuousAt, ev.mono fun g d => (sum_eq_lem_20 h₀ h₁ d).1⟩
  filter_upwards [ev, T (op _ (inter_mem hO self_mem_nhdsWithin))] with g d m a
  obtain ⟨y, ⟨o, hy⟩, e⟩ := m
  exact ⟨y, o, matrix_linear_eq_lem_120 h₀ artinGaloisDef_260 h₁ d a (e ▸ (((ch D).1 y₀ h₀).2 y hy).2.1), e⟩

end PureShimura.N.CoreArithmeticNs2508
