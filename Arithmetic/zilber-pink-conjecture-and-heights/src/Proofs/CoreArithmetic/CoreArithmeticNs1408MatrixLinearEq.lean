import Proofs.MatrixLinear.MatrixLinearNs826MatrixDetPrime
import Proofs.CoreArithmetic.PMatrixEq1374
import Proofs.ComplexAnalytic.ComplexAnalyticNs144ComplexAnalyticNs176
import Proofs.CoreArithmetic.CoreArithmeticNs322PolynomialRingsRing
import Proofs.CoreArithmetic.LDerivEqCont

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826.CoreArithmeticNs1408
open Matrix Complex Filter Topology NormedSpace
open PureShimura.N (MatrixLinearNs34 IsTensorLiouvilleMemPred2 IsArtinGaloisExistsPred448 PolynomialRingsMapsNs)
open PureShimura.N.CoreArithmeticNs322 (PolynomialRingsRingNs MatrixLinearNs2564 coreArithmeticDef_1116 core_arithmetic_iff_lem_476 matrix_linear_eq_lem_2506 matrix_linear_eq_lem_110)
open PureShimura.CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62 artin_galois_eq_lem_7100 E core_arithmetic_eq_lem_25450)
open PureShimura.ComplexAnalyticNs6.ComplexAnalyticNs144 (ComplexAnalyticNs176)
variable {D : PolynomialRingsNs280} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {ξ η Z Z' : IsPolynomialRingsEqPred490 D.n ℂ} {f f' g : IsMatrixDetPrimeExistsPred2 D} {φ ψ : IsPolynomialRingsEqPred490 D.n ℂ → ℂ} {k l : ℕ}

section
variable {R S : Type} [CommRing R] [CommRing S] (τ : R →+* S)
theorem matrix_linear_eq_of_mvpoly_poly_lem (v : IsPolynomialRingsEqPred490 D.n R) : v = ∑ i, v i • Pi.single i (1 : R) := by ext j; simp [Pi.single_apply]
theorem matrix_sum_eq_lem_132 (v : IsPolynomialRingsEqPred490 D.n R) : ad D.L S (τ ∘ v) = (ad D.L R v).map τ := by
  ext i j; simp [ad, Matrix.sum_apply]
theorem linear_recurrence_eq_lem_50 (G : CoreArithmeticNs1920 D.n R) (v : IsPolynomialRingsEqPred490 D.n R) : G.map τ *ᵥ (τ ∘ v) = τ ∘ (G *ᵥ v) :=
  funext fun j => (RingHom.map_mulVec τ G v j).symm
theorem matrix_exists_lem_160 {G : CoreArithmeticNs1920 D.n R} (h : MatrixLinearNs34 D G) : MatrixLinearNs34 D (G.map τ) := ⟨by
    have := h.1.map τ
    rwa [RingHom.map_det] at this, fun v => by
  have k : ∀ i, G.map τ * ad D.L S (Pi.single i 1) = ad D.L S (G.map τ *ᵥ Pi.single i 1) * G.map τ := fun i => by
    rw [show (Pi.single i 1 : IsPolynomialRingsEqPred490 D.n S) = τ ∘ Pi.single i 1 from funext fun j => by simp [Pi.single_apply, apply_ite τ],
      linear_recurrence_eq_lem_50, matrix_sum_eq_lem_132, matrix_sum_eq_lem_132, ← Matrix.map_mul, ← Matrix.map_mul, h.2]
  rw [matrix_linear_eq_of_mvpoly_poly_lem v]
  simp only [mulVec_sum, mulVec_smul, L.sum_mem_lem_2116, L.matrix_linear_eq_zero_lem_1314, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc, k]⟩
end
theorem core_arithmetic_mem_lem_1164 {G : CoreArithmeticNs1920 D.n ℝ} (h : MatrixLinearNs34 D G) : MatrixLinearNs34 D (G.map ofReal) := matrix_exists_lem_160 ofRealHom h
theorem core_arithmetic_eq_lem_1526 {G : CoreArithmeticNs1920 D.n ℝ} (h : G *ᵥ x ∈ D.X) : IsTensorLiouvilleMemPred2 D (G.map ofReal) x (G *ᵥ x) :=
  ⟨h, by rw [← L.matrix_linear_eq_of_matrix_lem_1158, sub_self, mulVec_zero]⟩

theorem core_arithmetic_eq_zero_lem_14 (h : D.pm D.y₀ *ᵥ ξ = ξ) (k : D.pm D.y₀ *ᵥ η = η) : D.e2 ξ *ᵥ η = η := by
  have : ad D.L ℂ ξ *ᵥ η = 0 := by
    rw [← k, mulVec_mulVec]
    exact (congrArg (· *ᵥ η) (N.CoreArithmeticNs322.core_arithmetic_eq_zero_lem_684 (N.CoreArithmeticNs322.convexMeasureDef_696 mvpoly_poly_coeff_le_lem_62) h)).trans (zero_mulVec _)
  simp only [PolynomialRingsNs280.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, this, mulVec_zero, smul_zero, add_zero]
theorem core_arithmetic_eq_lem_22708 (h : D.pm D.y₀ *ᵥ ξ = ξ) : D.e2 ξ *ᵥ mvpoly_poly_eq_lem_10 D.y₀ = mvpoly_poly_eq_lem_10 D.y₀ + I • ξ := by
  have : ad D.L ℂ ξ *ᵥ mvpoly_poly_eq_lem_10 D.y₀ = I • ξ := by rw [L.matrix_eq_lem_1910, N.CoreArithmeticNs322.matrix_eq_zero_lem_152 (N.CoreArithmeticNs322.convexMeasureDef_696 mvpoly_poly_coeff_le_lem_62) h, neg_smul, neg_neg]
  simp only [PolynomialRingsNs280.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, this, mulVec_smul, N.CoreArithmeticNs322.matrix_linear_eq_zero_lem_986,
    smul_zero, add_zero]
theorem core_arithmetic_eq_zero_lem_122 (k : D.pm D.y₀ *ᵥ η = η) : D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * ad D.L ℂ η = 0 := by
  have a := CombinatoricsGraphNs1064.P.poly_prop_of_coeff_lem_4 mvpoly_poly_coeff_le_lem_62 k
  have b := CombinatoricsGraphNs1064.P.poly_prop_of_coeff_lem_4 mvpoly_poly_coeff_le_lem_62 (w := -η) (by rw [mulVec_neg, k])
  rw [PolynomialRingsNs280.e2, L.matrix_linear_eq_lem_11984, neg_sq, mul_add, mul_add, mul_neg] at b
  rw [PolynomialRingsNs280.e2, mul_add, mul_add] at a
  linear_combination (norm := module) (2 : ℂ)⁻¹ • a - (2 : ℂ)⁻¹ • b
theorem combinatorics_graph_prop_of_mvpoly_poly_lem_126 (A B : CoreArithmeticNs1920 D.n ℂ) {G : ℝ → CoreArithmeticNs1920 D.n ℂ} {G' : CoreArithmeticNs1920 D.n ℂ} (h : ∀ i j, HasDerivAt (fun t => G t i j) (G' i j) 0)
    (C : CoreArithmeticNs1920 D.n ℂ) : HasDerivAt (F := N.CoreArithmeticNs2252 D.n) (fun t => (A * G t * B + C : CoreArithmeticNs1920 D.n ℂ)) (A * G' * B : CoreArithmeticNs1920 D.n ℂ) 0 :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => by
    simp only [Matrix.add_apply, Matrix.mul_apply]
    exact (HasDerivAt.fun_sum fun p _ => (HasDerivAt.fun_sum fun q _ => (h q p).const_mul _).mul_const _).add_const _
section
open scoped Matrix.Norms.Operator
theorem has_deriv_eq_lem_22 {n : ℕ} (A : CoreArithmeticNs1920 n ℝ) (i j : Fin n) : HasDerivAt (fun t : ℝ => exp (t • A) i j) (A i j) 0 := by
  have := (LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j)).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_exp_smul_const A (0 : ℝ))
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at this
  exact this
end
variable (D) in
abbrev IsMatrixLinearLePred (v : IsPolynomialRingsEqPred490 D.n ℝ) (t : ℝ) : CoreArithmeticNs1920 D.n ℝ := exp (ad D.L ℝ (t • v))
theorem has_deriv_eq_lem_92 (v : IsPolynomialRingsEqPred490 D.n ℝ) : IsMatrixLinearLePred D v 0 = 1 := by rw [IsMatrixLinearLePred, zero_smul, L.sum_eq_zero_lem_176, NormedSpace.exp_zero]
theorem has_deriv_eq_lem_64 (v : IsPolynomialRingsEqPred490 D.n ℝ) (i j) : HasDerivAt (fun t => (IsMatrixLinearLePred D v t).map ofReal i j) (ad D.L ℂ (mvpoly_poly_eq_lem_10 v) i j) 0 := by
  simp only [IsMatrixLinearLePred, L.matrix_linear_eq_zero_lem_1314, L.matrix_eq_lem_400]
  exact (has_deriv_eq_lem_22 _ i j).ofReal_comp
theorem tendsto_mem_lem_12 (v : IsPolynomialRingsEqPred490 D.n ℝ) (t : ℝ) : CombinatoricsGraphNs1064.CoreArithmeticNs1730 D (IsMatrixLinearLePred D v t) := L.det_mem_lem_16 D _
theorem cont_det_tendsto_exists_lem (v : IsPolynomialRingsEqPred490 D.n ℝ) (hx : x ∈ D.X) : Tendsto (fun t => IsMatrixLinearLePred D v t *ᵥ x) (𝓝 0) (𝓝[D.X] x) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => (tendsto_mem_lem_12 v t).2 x hx⟩
  refine Continuous.tendsto' ?_ _ _ (by rw [has_deriv_eq_lem_92, one_mulVec])
  simp only [IsMatrixLinearLePred, L.matrix_linear_eq_zero_lem_1314]
  exact (L.core_arithmetic_eq_of_cont_lem_30 _).matrix_mulVec continuous_const
theorem det_has_deriv_eq_lem {n : ℕ} : ∃ T : (Fin n → Fin n → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun M : Fin n → Fin n → ℂ => det M) T (1 : CoreArithmeticNs1920 n ℂ) ∧
    ∀ V : CoreArithmeticNs1920 n ℂ, T V = V.trace := by
  have a : DifferentiableAt ℂ (fun M : Fin n → Fin n → ℂ => det M) (1 : CoreArithmeticNs1920 n ℂ) :=
    (ComplexAnalyticNs176.det (𝕜 := ℂ) (F := fun M : Fin n → Fin n → ℂ => M) fun i j =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => Fin n → ℂ) i)).analyticAt _).differentiableAt
  refine ⟨_, a.hasFDerivAt, fun V => ?_⟩
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℂ, ∀ t : ℂ, det (1 + t • V) = 1 + trace V * t + p.eval t * t ^ 2 :=
    ⟨_, fun t => det_one_add_smul t V⟩
  refine (N.CoreArithmeticNs322.deriv_eq_lem_6 (ψ := fun t => trace V + p.eval t * t) (c := 1) a
    ((p.differentiableAt.mul differentiableAt_id).const_add _) fun t => (hp t).trans ?_).trans (by simp)
  rw [smul_eq_mul]
  ring

variable (D) in
def V (Z ξ : IsPolynomialRingsEqPred490 D.n ℂ) : IsPolynomialRingsEqPred490 D.n ℂ := D.pm D.y₀ *ᵥ D.e2 (-ξ) *ᵥ Z
variable (D) in
def la (Z ξ : IsPolynomialRingsEqPred490 D.n ℂ) : ℂ := (D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * ad D.L ℂ Z * (D.e2 ξ * D.mvpoly_poly_coeff_ne_zero_lem D.y₀)).trace
variable (D) in
def T (k : ℕ) (Z : IsPolynomialRingsEqPred490 D.n ℂ) (φ : IsPolynomialRingsEqPred490 D.n ℂ → ℂ) (ξ : IsPolynomialRingsEqPred490 D.n ℂ) : ℂ := fderiv ℂ φ ξ (V D Z ξ) - k * la D Z ξ * φ ξ
variable (D) in
def polyDef_4 (k : ℕ) (Z : IsPolynomialRingsEqPred490 D.n ℂ) (f : IsMatrixDetPrimeExistsPred2 D) : IsMatrixDetPrimeExistsPred2 D := fun y => derivDef_48 D k (re ∘ Z) f y + I * derivDef_48 D k (im ∘ Z) f y
def CoreArithmeticNs42 (φ : IsPolynomialRingsEqPred490 D.n ℂ → ℂ) (f : IsMatrixDetPrimeExistsPred2 D) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop :=
  AnalyticAt ℂ φ (D.co D.y₀ y) ∧ ∀ᶠ x in 𝓝[D.X] y, f x = φ (D.co D.y₀ x)
theorem core_arithmetic_eq_lem_21656 (w : List (IsPolynomialRingsEqPred490 D.n ℂ)) : mvpoly_poly_ideal_eq_zero_lem_10 D k (Z :: w) f = polyDef_4 D k Z (mvpoly_poly_ideal_eq_zero_lem_10 D k w f) := rfl
theorem core_arithmetic_eq_lem_1298 (w : List (IsPolynomialRingsEqPred490 D.n ℂ)) : mvpoly_poly_ideal_eq_zero_lem_10 D k (w ++ [Z]) f = mvpoly_poly_ideal_eq_zero_lem_10 D k w (polyDef_4 D k Z f) := List.foldr_append
theorem convex_measure_le_lem_2968 (a : ℂ) : T D k (a • Z + Z') φ ξ = a * T D k Z φ ξ + T D k Z' φ ξ := by
  simp only [T, V, la, mulVec_add, mulVec_smul, L.matrix_linear_eq_lem_7480, L.matrix_linear_eq_zero_lem_1314, mul_add, add_mul, map_add, map_smul, trace_add,
    mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul]
  ring
theorem deriv_eq_lem_68 (h : D.pm D.y₀ *ᵥ ξ = ξ) (e : D.pm D.y₀ *ᵥ η = η) : T D k η φ ξ = fderiv ℂ φ ξ η := by
  rw [T, V, la, core_arithmetic_eq_zero_lem_122 e, core_arithmetic_eq_zero_lem_14 (by rw [mulVec_neg, h]) e, e, zero_mul, trace_zero, mul_zero, zero_mul, sub_zero]
theorem deriv_eq_lem_738 {v : IsPolynomialRingsEqPred490 D.n ℂ → IsPolynomialRingsEqPred490 D.n ℂ} (h : AnalyticAt ℂ φ ξ) (a : AnalyticAt ℂ v ξ) :
    AnalyticAt ℂ (fun ξ => fderiv ℂ φ ξ (v ξ)) ξ :=
  ((ContinuousLinearMap.id ℂ (IsPolynomialRingsEqPred490 D.n ℂ →L[ℂ] ℂ)).analyticAt_bilinear _).comp₂ h.fderiv a
theorem core_arithmetic_eq_lem_17662 (h : AnalyticAt ℂ φ ξ) : AnalyticAt ℂ (T D k Z φ) ξ :=
  have i : MatrixLinearNs2564 (coreArithmeticDef_1116 ξ) fun v : IsPolynomialRingsEqPred490 D.n ℂ => v := core_arithmetic_iff_lem_476.2 analyticAt_id
  (deriv_eq_lem_738 h (core_arithmetic_iff_lem_476.1 ((PolynomialRingsRingNs.const _).matrix_linear_eq_lem_120 ((MatrixLinearNs2564.e2 i.mvpoly_poly_eq_lem_14).matrix_linear_eq_lem_120 (MatrixLinearNs2564.const Z))))).sub ((analyticAt_const.mul
    (Finset.analyticAt_fun_sum _ fun j _ => ((PolynomialRingsRingNs.const _).mul ((MatrixLinearNs2564.e2 i).mul (PolynomialRingsRingNs.const _))) j j)).mul h)
theorem CoreArithmeticNs42.self (h : CoreArithmeticNs42 φ f y) (hy : y ∈ D.X) : f y = φ (D.co D.y₀ y) := h.2.self_of_nhdsWithin hy
theorem CoreArithmeticNs42.congr (h : CoreArithmeticNs42 φ f y) (e : f =ᶠ[𝓝[D.X] y] g) : CoreArithmeticNs42 φ g y :=
  ⟨h.1, (h.2.and e).mono fun _ a => a.2.symm.trans a.1⟩

variable (ch : PolynomialRingsMapsNs)
include ch
theorem core_arithmetic_eq_of_prime_lem_4 (hx : x ∈ D.X) : D.pm D.y₀ *ᵥ D.co D.y₀ x = D.co D.y₀ x := (((ch D).1 _ mvpoly_poly_coeff_le_lem_62).2 x hx).1
theorem core_arithmetic_eq_lem_2910 {G : CoreArithmeticNs1920 D.n ℂ} (t : IsTensorLiouvilleMemPred2 D G D.y₀ y) (e : G *ᵥ mvpoly_poly_eq_lem_10 D.y₀ = mvpoly_poly_eq_lem_10 D.y₀ + I • η) (k : D.pm D.y₀ *ᵥ η = η) :
    D.co D.y₀ y = η := by
  have d := (((ch D).1 _ mvpoly_poly_coeff_le_lem_62).2 y t.1).2.2.1
  have z : D.pm y * D.mvpoly_poly_coeff_ne_zero_lem y = 0 := (N.CoreArithmeticNs322.core_arithmetic_eq_zero_lem_236 (N.CoreArithmeticNs322.matrix_linear_eq_of_matrix_lem_1010 (N.CoreArithmeticNs322.convexMeasureDef_696 t.1))).2
  have h : D.pm y *ᵥ D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ _ = D.pm y *ᵥ _ := congrArg (D.pm y *ᵥ ·) t.2
  rw [mulVec_mulVec, z, zero_mulVec, e, mulVec_sub, show D.pm y *ᵥ mvpoly_poly_eq_lem_10 y = 0 from N.CoreArithmeticNs322.core_arithmetic_eq_zero_lem_154 (N.CoreArithmeticNs322.matrix_linear_eq_zero_lem_986 _),
    mulVec_add, mulVec_smul, zero_sub] at h
  have a : (D.pm y * D.pm D.y₀ + (1 - D.pm y) * (1 - D.pm D.y₀)) *ᵥ η = I • D.pm y *ᵥ mvpoly_poly_eq_lem_10 D.y₀ := by
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, k, sub_mulVec 1 (D.pm D.y₀), one_mulVec, k, sub_self, mulVec_zero,
      add_zero, eq_neg_of_add_eq_zero_left (neg_eq_zero.1 h.symm), smul_neg, smul_smul, I_mul_I, neg_smul, neg_neg, one_smul]
  rw [PolynomialRingsNs280.co, ← mulVec_smul, ← a, mulVec_mulVec, nonsing_inv_mul _ d.isUnit, one_mulVec]
theorem tendsto_eventually_lem_40 (hy : y ∈ D.X) : Tendsto (D.co D.y₀) (𝓝[D.X] y) (𝓝 (D.co D.y₀ y)) := ((ch D).1 _ mvpoly_poly_coeff_le_lem_62).1 y hy
theorem CoreArithmeticNs42.sum_ne_zero_of_abs_lem (h : CoreArithmeticNs42 φ f y) (hy : y ∈ D.X) : ∀ᶠ x in 𝓝[D.X] y, x ∈ D.X ∧ CoreArithmeticNs42 φ f x :=
  (eventually_mem_nhdsWithin).and
    (((tendsto_eventually_lem_40 ch hy).eventually h.1.eventually_analyticAt).and (eventually_eventually_nhdsWithin.2 h.2))
theorem artin_galois_iff_lem_460 (hx : x ∈ D.X) : D.e2 (-D.co D.y₀ x) * E D x = 1 :=
  ComplexAnalyticNs6.WittSubspaceNs1056.core_arithmetic_eq_zero_lem_140 D.mem (N.CoreArithmeticNs322.matrix_eq_zero_lem_152 (N.CoreArithmeticNs322.convexMeasureDef_696 mvpoly_poly_coeff_le_lem_62) (core_arithmetic_eq_of_prime_lem_4 ch hx))

variable (artinGaloisDef_260 : IsArtinGaloisExistsPred448)
include artinGaloisDef_260
theorem core_arithmetic_eq_lem_21562 (hx : x ∈ D.X) : D.detDef_26 1 x = 1 := by
  rw [CombinatoricsGraphNs1064.P.det_norm_eq_lem_22, CombinatoricsGraphNs1064.P.core_arithmetic_eq_zero_lem_1030 (by rw [one_mul, (artin_galois_eq_lem_7100 ch artinGaloisDef_260 hx).2.2, CombinatoricsGraphNs1064.P.matrix_linear_eq_lem_7698 mvpoly_poly_coeff_le_lem_62]), det_one]
theorem has_deriv_ne_zero_lem {G : CoreArithmeticNs1920 D.n ℂ} (hx : x ∈ D.X) (a : MatrixLinearNs34 D G) (t : IsTensorLiouvilleMemPred2 D G x y) : D.detDef_26 G x ≠ 0 :=
  right_ne_zero_of_mul_eq_one ((core_arithmetic_eq_lem_25450 ch artinGaloisDef_260 hx a t G⁻¹).symm.trans (by rw [nonsing_inv_mul _ a.1, core_arithmetic_eq_lem_21562 ch artinGaloisDef_260 hx]))
theorem has_deriv_eq_lem_72 (v : IsPolynomialRingsEqPred490 D.n ℝ) (hx : x ∈ D.X) :
    HasDerivAt (fun t => D.detDef_26 ((IsMatrixLinearLePred D v t).map ofReal) x) (la D (mvpoly_poly_eq_lem_10 v) (D.co D.y₀ x)) 0 := by
  obtain ⟨A, a, b⟩ := det_has_deriv_eq_lem (n := D.n)
  have := (a.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 (combinatorics_graph_prop_of_mvpoly_poly_lem_126 (D.mvpoly_poly_coeff_ne_zero_lem D.y₀) (E D x * D.mvpoly_poly_coeff_ne_zero_lem D.y₀) (has_deriv_eq_lem_64 v) (1 - D.mvpoly_poly_coeff_ne_zero_lem D.y₀)) (by
    rw [has_deriv_eq_lem_92, Matrix.map_one _ ofReal_zero ofReal_one, mul_one, ← mul_assoc, (artin_galois_eq_lem_7100 ch artinGaloisDef_260 hx).2.2, CombinatoricsGraphNs1064.P.matrix_linear_eq_lem_7698 mvpoly_poly_coeff_le_lem_62,
      add_sub_cancel])
  simp only [PolynomialRingsNs280.detDef_26, mul_assoc _ (D.e2 _)]
  exact this.congr_deriv (b _)

variable (IsNormAbsLtPred : N.IsAbsExistsPred366)
include IsNormAbsLtPred
theorem has_deriv_eq_lem_102 (v : IsPolynomialRingsEqPred490 D.n ℝ) (hx : x ∈ D.X) :
    HasDerivAt (fun t => D.co D.y₀ (IsMatrixLinearLePred D v t *ᵥ x)) (V D (mvpoly_poly_eq_lem_10 v) (D.co D.y₀ x)) 0 := by
  obtain ⟨Φ, a, b, h⟩ := IsNormAbsLtPred D _ mvpoly_poly_coeff_le_lem_62 _ mvpoly_poly_coeff_le_lem_62
  have i := artin_galois_iff_lem_460 ch hx
  have i' := mul_eq_one_comm.1 i
  obtain ⟨c1, c2, -⟩ := artin_galois_eq_lem_7100 ch artinGaloisDef_260 hx
  have matrix_linear_eq_lem_12938 := matrix_linear_eq_lem_110 c1 i'
  have d := combinatorics_graph_prop_of_mvpoly_poly_lem_126 (D.e2 (-D.co D.y₀ x)) (E D x) (has_deriv_eq_lem_64 v) 0
  have e : (1 : CoreArithmeticNs1920 D.n ℂ) = D.e2 (-D.co D.y₀ x) * (IsMatrixLinearLePred D v 0).map ofReal * E D x + 0 := by
    rw [has_deriv_eq_lem_92, Matrix.map_one _ ofReal_zero ofReal_one, mul_one, i, add_zero]
  have t : Tendsto (fun t => D.e2 (-D.co D.y₀ x) * (IsMatrixLinearLePred D v t).map ofReal * E D x + 0) (𝓝 0) (𝓝 (1 : CoreArithmeticNs1920 D.n ℂ)) :=
    e ▸ d.continuousAt.tendsto
  have m := fun x hx G y a t => (((artinGaloisDef_260 D).2.2 x hx).2.2.2 G y a t).2.1
  refine ((((a.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 d e).const_add
    (D.co D.y₀ x)).congr_deriv ?_).congr_of_eventuallyEq ((t.eventually (h _ univ_mem)).mono fun s hs => ?_)
  · rw [matrix_linear_eq_lem_12938.2, mul_assoc, i, mul_one]
    exact b _ rfl
  · have r := tendsto_mem_lem_12 v s
    have a1 : MatrixLinearNs34 D (D.e2 (-D.co D.y₀ x) * (IsMatrixLinearLePred D v s).map ofReal * E D x + 0) := by
      rw [add_zero]; exact matrix_linear_eq_lem_2506 (matrix_linear_eq_lem_2506 matrix_linear_eq_lem_12938 (core_arithmetic_mem_lem_1164 r.1)) c1
    obtain ⟨y, -, core_arithmetic_le_lem_1694, y2⟩ := hs a1
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := artin_galois_eq_lem_7100 ch artinGaloisDef_260 core_arithmetic_le_lem_1694.1
    refine (core_arithmetic_eq_lem_2910 ch ((m _ mvpoly_poly_coeff_le_lem_62 _ _ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 _ _ c1).1 ((m _ mvpoly_poly_coeff_le_lem_62 _ _ a1 core_arithmetic_le_lem_1694 _ _ c1).2 ?_)) ?_ ?_).trans (congrArg (_ + ·) y2)
    · rw [add_zero, ← mul_assoc, ← mul_assoc, i', one_mul]
      exact (m _ mvpoly_poly_coeff_le_lem_62 _ _ c1 c2 _ _ (core_arithmetic_mem_lem_1164 r.1)).1 (core_arithmetic_eq_lem_1526 (r.2 x hx))
    · rw [← mulVec_mulVec, core_arithmetic_eq_lem_22708 (core_arithmetic_eq_of_prime_lem_4 ch core_arithmetic_le_lem_1694.1), mulVec_add, mulVec_smul, core_arithmetic_eq_lem_22708 (core_arithmetic_eq_of_prime_lem_4 ch hx), core_arithmetic_eq_zero_lem_14 (core_arithmetic_eq_of_prime_lem_4 ch hx) (core_arithmetic_eq_of_prime_lem_4 ch core_arithmetic_le_lem_1694.1),
        smul_add, add_assoc]
    · rw [mulVec_add, core_arithmetic_eq_of_prime_lem_4 ch hx, core_arithmetic_eq_of_prime_lem_4 ch core_arithmetic_le_lem_1694.1]
theorem core_arithmetic_eq_lem_3508 (v : IsPolynomialRingsEqPred490 D.n ℝ) (hx : x ∈ D.X) (h : CoreArithmeticNs42 φ f x) : derivDef_48 D k v f x = T D k (mvpoly_poly_eq_lem_10 v) φ (D.co D.y₀ x) := by
  have e : D.co D.y₀ x = D.co D.y₀ (IsMatrixLinearLePred D v 0 *ᵥ x) := by rw [has_deriv_eq_lem_92, one_mulVec]
  have j : D.detDef_26 ((IsMatrixLinearLePred D v 0).map ofReal) x = 1 := by rw [has_deriv_eq_lem_92, Matrix.map_one _ ofReal_zero ofReal_one, core_arithmetic_eq_lem_21562 ch artinGaloisDef_260 hx]
  refine (((((h.1.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 (has_deriv_eq_lem_102 ch artinGaloisDef_260 IsNormAbsLtPred v hx) e).fun_div
    ((has_deriv_eq_lem_72 ch artinGaloisDef_260 v hx).fun_pow k) (by rw [j, one_pow]; exact one_ne_zero)).congr_deriv ?_).congr_of_eventuallyEq
      (((cont_det_tendsto_exists_lem v hx).eventually h.2).mono fun t ht => congrArg (· / _) ht)).deriv
  simp only [j, one_pow, Function.comp, ← e, T, div_one, mul_one, ContinuousLinearMap.coe_restrictScalars']
  ring
theorem core_arithmetic_mem_lem_382 (hx : x ∈ D.X) (h : CoreArithmeticNs42 φ f x) : polyDef_4 D k Z f x = T D k Z φ (D.co D.y₀ x) := by
  rw [polyDef_4, core_arithmetic_eq_lem_3508 ch artinGaloisDef_260 IsNormAbsLtPred _ hx h, core_arithmetic_eq_lem_3508 ch artinGaloisDef_260 IsNormAbsLtPred _ hx h, add_comm, ← convex_measure_le_lem_2968]
  exact congrArg (T D k · φ _) ((add_comm _ _).trans (ComplexAnalyticNs6.WittSubspaceNs1056.matrix_linear_iff_lem_1276 Z).symm)
theorem CoreArithmeticNs42.mvpoly_poly_det_exists_lem_2 (h : CoreArithmeticNs42 φ f y) (hy : y ∈ D.X) : CoreArithmeticNs42 (T D k Z φ) (polyDef_4 D k Z f) y :=
  ⟨core_arithmetic_eq_lem_17662 h.1, (h.sum_ne_zero_of_abs_lem ch hy).mono fun _ a => core_arithmetic_mem_lem_382 ch artinGaloisDef_260 IsNormAbsLtPred a.1 a.2⟩
theorem combinatorics_graph_eq_lem_5066 {G : CoreArithmeticNs1920 D.n ℝ} (r : CombinatoricsGraphNs1064.CoreArithmeticNs1730 D G) (hy : y ∈ D.X) : ∃ Ψ : IsPolynomialRingsEqPred490 D.n ℂ → IsPolynomialRingsEqPred490 D.n ℂ, AnalyticAt ℂ Ψ (D.co D.y₀ y) ∧
    ∀ᶠ x in 𝓝[D.X] y, D.co D.y₀ (G *ᵥ x) = Ψ (D.co D.y₀ x) := by
  obtain ⟨Φ, a, -, h⟩ := IsNormAbsLtPred D _ mvpoly_poly_coeff_le_lem_62 _ (r.2 y hy)
  have m := fun G y a t => ((artinGaloisDef_260 D).2.2 _ mvpoly_poly_coeff_le_lem_62).2.2.2 G y a t
  have c := fun x (hx : x ∈ D.X) => matrix_linear_eq_lem_2506 (core_arithmetic_mem_lem_1164 r.1) (artin_galois_eq_lem_7100 ch artinGaloisDef_260 hx).1
  have t := fun x (hx : x ∈ D.X) =>
    ((m _ _ (artin_galois_eq_lem_7100 ch artinGaloisDef_260 hx).1 (artin_galois_eq_lem_7100 ch artinGaloisDef_260 hx).2.1).2.1 _ _ (core_arithmetic_mem_lem_1164 r.1)).1 (core_arithmetic_eq_lem_1526 (r.2 x hx))
  have u := mul_nonsing_inv _ (c y hy).1
  have a1 : AnalyticAt ℂ (F := N.CoreArithmeticNs2252 D.n) (fun q => (G.map ofReal * D.e2 q * (G.map ofReal * E D y)⁻¹ : CoreArithmeticNs1920 D.n ℂ))
    (D.co D.y₀ y) := (((PolynomialRingsRingNs.const _).mul (MatrixLinearNs2564.e2 (core_arithmetic_iff_lem_476.2 analyticAt_id))).mul (PolynomialRingsRingNs.const _)).matrix_linear_eq_lem_6810
  have t1 : Tendsto (fun q => G.map ofReal * D.e2 q * (G.map ofReal * E D y)⁻¹) (𝓝 (D.co D.y₀ y)) (𝓝 1) :=
    u ▸ a1.continuousAt.tendsto
  refine ⟨_, a.comp_of_eq a1 u, ?_⟩
  filter_upwards [(t1.comp (tendsto_eventually_lem_40 ch hy)).eventually (h _ univ_mem), self_mem_nhdsWithin] with x q hx
  have a2 := matrix_linear_eq_lem_2506 (c x hx) (matrix_linear_eq_lem_110 (c y hy) u)
  obtain ⟨y', -, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := q a2
  have polynomial_rings_exists_lem_690 := ((m _ _ (c y hy) (t y hy)).2.1 _ _ a2).1 polynomial_rings_eq_lem_4406
  rw [nonsing_inv_mul_cancel_right _ _ (c y hy).1] at polynomial_rings_exists_lem_690
  exact (m _ _ (c x hx) (t x hx)).1 _ polynomial_rings_exists_lem_690 ▸ polynomial_rings_eq_lem_3516

end PureShimura.MatrixLinearNs826.CoreArithmeticNs1408
