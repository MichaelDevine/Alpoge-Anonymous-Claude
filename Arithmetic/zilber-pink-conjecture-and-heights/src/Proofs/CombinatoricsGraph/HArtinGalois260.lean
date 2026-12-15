import Proofs.MatrixLinear.UMatrixLinearEqPart3
import Proofs.CoreArithmetic.YCoreArithmetic1672
import Proofs.CoreArithmetic.PMatrixLinearLe
import Proofs.MatrixLinear.PContEq186
import Proofs.CoreArithmetic.CoreArithmeticNs2508CoreArithmeticEq
import Proofs.CoreArithmetic.LCoreArithmeticEqPart4
import Proofs.MatrixLinear.LMatrixLinearEqPart2
import Proofs.CoreArithmetic.LCoreArithmeticEqPart2
import Proofs.CoreArithmetic.LCoreArithmeticIffPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.H
open Matrix Complex Filter Topology
open W (norm_integral_eq_of_measurable_lem artin_galois_iff_lem_86 coreArithmeticDef_224 IsMatrixMatrixExistsPred24 MatrixLinearReductionNs SchemesCurvesNs450)
open CombinatoricsGraphNs1064 (matrixMatrixDef_4 tensorKronecker IsAbsPropPred2 IsDiffAbsExistsPred CoreArithmeticNs1730 AbelianHeightsNs314 MatrixLinearNs2538)
open N (MatrixLinearNs34 IsTensorLiouvilleMemPred2)
open N.CoreArithmeticNs322 (PolynomialRingsRingNs MatrixLinearNs2564 coreArithmeticDef_1116 core_arithmetic_iff_lem_476)
open CombinatoricsGraphNs1064.Y (IsCombinatoricsGraphExistsPred combinatorics_graph_eq_lem_30 polynomial_rings_eq_lem_5700 card_exists_lem_116 core_arithmetic_eq_lem_9512 combinatorics_graph_eq_zero_lem_30 norm_eq_lem_106 core_arithmetic_eq_lem_1408 combinatorics_graph_mem_lem_288 combinatorics_graph_eq_lem_2154 combinatorics_graph_eq_lem_4870 artinGaloisDef_1432)
open CombinatoricsGraphNs1064.P (schemesCurvesDef_654 core_arithmetic_mem_lem_812 mvpoly_poly_coeff_le_lem_62)
open U
open scoped N.CoreArithmeticNs3758

theorem artinGaloisDef_260 : N.IsArtinGaloisExistsPred448 := L.core_arithmetic_mem_lem_478
theorem complex_analytic_eq_lem_4 : N.PolynomialRingsMapsNs := L.core_arithmetic_eq_lem_4782
theorem IsNormAbsLtPred : N.IsAbsExistsPred366 := PureShimura.N.CoreArithmeticNs2508.abelian_heights_le_lem_94 complex_analytic_eq_lem_4 artinGaloisDef_260
theorem combinatoricsGraphDef_36 : IsDiffAbsExistsPred := CombinatoricsGraphNs1064.P.convex_measure_eq_zero_lem_482 complex_analytic_eq_lem_4 artinGaloisDef_260 L.matrix_linear_eq_lem_10916 L.submodule_eq_lem_448 L.core_arithmetic_eq_lem_10876 L.core_arithmetic_eq_lem_22986

theorem norm_le_of_poly_nat_deg_lem (p : Polynomial ℂ) {a b : ℂ} {t : ℝ} {m : ℕ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (d : p.natDegree ≤ m)
    (h : ∀ r, p.eval r = 0 → t * ‖a - r‖ ≤ ‖b - r‖) : t ^ m * ‖p.eval a‖ ≤ ‖p.eval b‖ := by
  have k : ∀ s : Multiset ℂ, (∀ r ∈ s, t * ‖a - r‖ ≤ ‖b - r‖) →
      t ^ s.card * ‖(s.map (a - ·)).prod‖ ≤ ‖(s.map (b - ·)).prod‖ := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      intro h
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, norm_mul, norm_mul, Multiset.card_cons,
        pow_succ', mul_mul_mul_comm]
      exact mul_le_mul (h r (Multiset.mem_cons_self _ _)) (ih fun a m => h a (Multiset.mem_cons_of_mem m)) (by positivity)
        (norm_nonneg _)
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots, (IsAlgClosed.splits p).eval_eq_prod_roots, norm_mul, norm_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one t0 t1 (p.card_roots'.trans d))
    (norm_nonneg _)).trans (k _ fun r m => h r (Polynomial.isRoot_of_mem_roots m))) (norm_nonneg _)
open Polynomial in
theorem wittSubspaceDef_946 {n : ℕ} (A B E : CoreArithmeticNs1920 n ℂ) : ∃ p : ℂ[X], p.natDegree ≤ n * 2 ∧ ∀ ζ, p.eval ζ = (A + ζ • B + ζ ^ 2 • E).det := by
  refine ⟨(of fun i j => C (E i j) * X ^ 2 + C (B i j) * X + C (A i j)).det, ?_, fun ζ => ?_⟩
  · rw [det_apply']
    refine natDegree_sum_le_of_forall_le _ _ fun σ _ => natDegree_mul_le.trans ?_
    rw [natDegree_intCast, zero_add]
    exact (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 2 fun i _ => natDegree_quadratic_le).trans (by simp))
  · refine (RingHom.map_det (evalRingHom ζ) _).trans (congrArg det (Matrix.ext fun i j => ?_))
    simp
    ring

variable {D : PolynomialRingsNs280} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {k : ℕ} {ζ : ℂ} {γ : matrixLinearDef_768 D.n}
theorem combinatorics_graph_le_lem_2564 (h : x ∈ D.X) : 0 < matrixMatrixDef_4 D x := CombinatoricsGraphNs1064.P.norm_lt_lem_84 complex_analytic_eq_lem_4 artinGaloisDef_260 h
theorem combinatorics_graph_ne_zero_lem_238 (h : x ∈ D.X) : matrixMatrixDef_4 D x ≤ 1 := let ⟨_, _, c, _⟩ := (combinatoricsGraphDef_36 D).2.2.2.2; (c x h).2.1
theorem core_arithmetic_ne_zero_lem_320 (hx : x ∈ D.X) (hy : y ∈ D.X) : D.detDef_26 (tensorKronecker D x) y ≠ 0 := fun c => (mul_pos (combinatorics_graph_le_lem_2564 hx) (combinatorics_graph_le_lem_2564 hy)).ne' (by
  rw [← CombinatoricsGraphNs1064.P.card_eq_lem_12 complex_analytic_eq_lem_4 artinGaloisDef_260 hx hy, c, norm_zero, zero_pow two_ne_zero, mul_zero])
theorem combinatorics_graph_le_lem_676 {M : ℕ} (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : IsMatrixLinearEqPred634 D.L D.y₀ γ := (((L.card_abs_eq_lem_4 D M).1 γ).1 h).1
theorem sqrt_norm_le_lem_8 : 0 ≤ norm_integral_eq_of_measurable_lem D k f y := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
theorem finrank_abs_zmod_eq_lem : norm_integral_eq_of_measurable_lem D k f y ^ 2 = ‖f y‖ ^ 2 * matrixMatrixDef_4 D y ^ k := by
  rw [norm_integral_eq_of_measurable_lem, mul_pow, Real.sq_sqrt (x := matrixMatrixDef_4 D y ^ k) (pow_nonneg (norm_nonneg _) _)]
theorem abs_le_lem_2132 (h : y ∈ D.X) : norm_integral_eq_of_measurable_lem D k f y ≤ ‖f y‖ :=
  mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.2 (pow_le_one₀ (combinatorics_graph_le_lem_2564 h).le (combinatorics_graph_ne_zero_lem_238 h)))
theorem core_arithmetic_eq_lem_5260 (h : IsMatrixLinearEqPred634 D.L D.y₀ γ) (hy : y ∈ D.X) (e : ‖f (arithmeticAction γ y)‖ = ‖D.detDef_26 (IsAbsPropPred2 D γ) y‖ ^ k * ‖f y‖) :
    norm_integral_eq_of_measurable_lem D k f (arithmeticAction γ y) = norm_integral_eq_of_measurable_lem D k f y := (sq_eq_sq₀ sqrt_norm_le_lem_8 sqrt_norm_le_lem_8).1 (by
  rw [finrank_abs_zmod_eq_lem, finrank_abs_zmod_eq_lem, e, ← (schemesCurvesDef_654 combinatoricsGraphDef_36 h hy).2.2]; ring)
theorem complexAnalyticDef_6 {n : ℕ} (A B : CoreArithmeticNs1920 n ℝ) : (A * B).map ofReal = A.map ofReal * B.map ofReal := Matrix.map_mul (f := ofRealHom)
theorem det_eq_lem_268 {g : CoreArithmeticNs1920 D.n ℝ} (h : MatrixLinearNs34 D g) : MatrixLinearNs34 D (g.map ofReal) := ⟨(ofRealHom.map_det g).subst (h.1.map ofRealHom), fun x => by
  obtain ⟨u, v, rfl⟩ : ∃ u v, x = mvpoly_poly_eq_lem_10 u + I • mvpoly_poly_eq_lem_10 v := ⟨re ∘ x, im ∘ x, funext fun i => by simp [mvpoly_poly_eq_lem_10, mul_comm I]⟩
  simp only [L.matrix_linear_eq_lem_7480, L.matrix_linear_eq_zero_lem_1314, mulVec_add, mulVec_smul, ← L.matrix_linear_eq_of_matrix_lem_1158, L.matrix_eq_lem_400, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    ← complexAnalyticDef_6, h.2]⟩
theorem core_arithmetic_eq_lem_3774 {n : ℕ} (v : IsPolynomialRingsEqPred490 n ℤ) : card_iff_lem_18 v = fun i => (v i : ℝ) := funext fun _ => Rat.cast_intCast _
def prod_eq_lem_152 (Z : IsPolynomialRingsEqPred490 D.n ℝ) : CoreArithmeticNs1920 D.n ℝ := 1 + ad D.L ℝ Z + (2⁻¹ : ℝ) • ad D.L ℝ Z ^ 2
theorem matrix_eq_lem_2636 (Z : IsPolynomialRingsEqPred490 D.n ℝ) : D.e2 (mvpoly_poly_eq_lem_10 Z) = (prod_eq_lem_152 Z).map ofReal := by
  change _ = ofRealHom.mapMatrix _
  rw [prod_eq_lem_152, map_add, map_add, map_one, PolynomialRingsNs280.e2, show ad D.L ℂ (mvpoly_poly_eq_lem_10 Z) = ofRealHom.mapMatrix (ad D.L ℝ Z) from L.matrix_eq_lem_400 Z, ← map_pow]
  congr 1
  ext
  simp
theorem combinatorics_graph_eq_lem_1368 (Z v : IsPolynomialRingsEqPred490 D.n ℝ) : prod_eq_lem_152 Z *ᵥ v = v + ⁅Z, v⁆ + (2⁻¹ : ℝ) • ⁅Z, ⁅Z, v⁆⁆ := by
  rw [prod_eq_lem_152, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]; rfl

variable (a : D.MatrixLinearNs1498) (c : IsPolynomialRingsEqPred490 a.m ℝ)
def IsArtinGaloisLtPred22 : IsPolynomialRingsEqPred490 D.n ℝ := ∑ j, c j • card_iff_lem_18 (a.N j)
def G (ζ : ℂ) : CoreArithmeticNs1920 D.n ℂ := D.e2 (a.sumDef_266 (ζ • mvpoly_poly_eq_lem_10 c))
def CoreArithmeticNs2170 (x : IsPolynomialRingsEqPred490 D.n ℝ) (ζ : ℂ) : ℂ := D.detDef_26 (tensorKronecker D x * G a c ζ) x
def IsCoreArithmeticExistsPred90 (k : ℕ) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (x : IsPolynomialRingsEqPred490 D.n ℝ) (ζ : ℂ) : ℂ := f (IsCombinatoricsGraphExistsPred x (G a c ζ)) / D.detDef_26 (G a c ζ) x ^ k
theorem matrix_linear_eq_zero_lem_604 (ζ : ℂ) : a.sumDef_266 (ζ • mvpoly_poly_eq_lem_10 c) = ζ • mvpoly_poly_eq_lem_10 (IsArtinGaloisLtPred22 a c) := by
  ext i; simp [PolynomialRingsNs280.MatrixLinearNs1498.sumDef_266, IsArtinGaloisLtPred22, mvpoly_poly_eq_lem_10, core_arithmetic_eq_lem_3774, Finset.mul_sum, mul_assoc]
theorem combinatorics_graph_eq_lem_728 (j : Fin a.m) : IsArtinGaloisLtPred22 a (Pi.single j 1) = card_iff_lem_18 (a.N j) := by simp [IsArtinGaloisLtPred22, Pi.single_apply]
theorem matrix_linear_mem_lem_1858 (j : Fin a.m) (ζ : ℂ) : G a (Pi.single j 1) ζ = D.e2 (a.sumDef_266 (Pi.single j ζ)) :=
  congrArg (fun z => D.e2 (a.sumDef_266 z)) (funext fun i => by by_cases e : i = j <;> simp [mvpoly_poly_eq_lem_10, e])
theorem matrix_linear_prop_lem_1686 (ζ : ℂ) : MatrixLinearNs34 D (G a c ζ) := combinatorics_graph_eq_zero_lem_30 artinGaloisDef_260 a _
theorem convex_measure_eq_lem_5582 (ζ ζ' : ℂ) : G a c (ζ + ζ') = G a c ζ * G a c ζ' := by rw [G, add_smul, (artinGaloisDef_260 D).2.1]; rfl
theorem combinatorics_graph_eq_lem_5910 : G a c 0 = 1 := by rw [G, matrix_linear_eq_zero_lem_604, zero_smul, core_arithmetic_eq_lem_1408]
theorem sum_eq_lem_1440 (ζ : ℂ) : G a c ζ = 1 + ζ • D.artinGaloisDef_152 (IsArtinGaloisLtPred22 a c) + ζ ^ 2 • (2 : ℂ)⁻¹ • D.artinGaloisDef_152 (IsArtinGaloisLtPred22 a c) ^ 2 := by
  rw [G, matrix_linear_eq_zero_lem_604, PolynomialRingsNs280.e2, L.matrix_linear_eq_zero_lem_1314, smul_pow, smul_comm]; rfl
theorem discr_eq_zero_lem (p : ℂ) : PolynomialRingsRingNs (coreArithmeticDef_1116 p) (G a c) :=
  MatrixLinearNs2564.e2 (D := D) (MatrixLinearNs2564.artin_galois_eq_lem_88 (c := fun ζ : ℂ => ζ • mvpoly_poly_eq_lem_10 c) (core_arithmetic_iff_lem_476.2 (analyticAt_id.smul analyticAt_const)) _)
theorem artin_galois_eq_lem_8258 (s : ℝ) : G a c s = (prod_eq_lem_152 (s • IsArtinGaloisLtPred22 a c)).map ofReal := by
  rw [G, matrix_linear_eq_zero_lem_604, ← matrix_eq_lem_2636]; congr 1; ext; simp [mvpoly_poly_eq_lem_10]
theorem core_arithmetic_le_lem_2790 (j : Fin a.m) : ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ i : ℕ, IsAbsPropPred2 D (γ ^ i) = G a (Pi.single j 1) ((6 * i : ℝ) : ℂ) := by
  obtain ⟨γ, g1, -, coreArithmeticDef_2204⟩ := artinGaloisDef_1432 artinGaloisDef_260 a 3 (Pi.single j 1)
  refine ⟨γ, g1, fun i => ?_⟩
  induction i with
  | zero => rw [pow_zero, Nat.cast_zero, mul_zero, ofReal_zero, combinatorics_graph_eq_lem_5910]; exact L.matrix_eq_lem_1670
  | succ i ih =>
    rw [pow_succ, CombinatoricsGraphNs1064.P.matrix_eq_lem_372, ih, Nat.cast_succ, mul_add, ofReal_add, convex_measure_eq_lem_5582, matrix_linear_mem_lem_1858 a j (6 * 1 : ℝ), coreArithmeticDef_2204]
    refine congrArg (fun z => _ * D.e2 (a.sumDef_266 z)) (funext fun i => ?_)
    by_cases e : i = j
    · simp [e]; norm_num
    · simp [e]
theorem poly_nat_deg_exists_lem_2 (g : CoreArithmeticNs1920 D.n ℂ) (x : IsPolynomialRingsEqPred490 D.n ℝ) (p : ℂ) : AnalyticAt ℂ (fun q => D.detDef_26 (g * G a c q) x) p :=
  combinatorics_graph_mem_lem_288 ((PolynomialRingsRingNs.const g).mul (discr_eq_zero_lem a c p)) x
theorem poly_nat_deg_le_lem_8 (x : IsPolynomialRingsEqPred490 D.n ℝ) : ∃ p : Polynomial ℂ, p.natDegree ≤ D.n * 2 ∧ ∀ ζ, p.eval ζ = CoreArithmeticNs2170 a c x ζ := by
  refine (wittSubspaceDef_946 (D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * tensorKronecker D x * D.e2 (D.co D.y₀ x) * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ + (1 - D.mvpoly_poly_coeff_ne_zero_lem D.y₀))
    (D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * tensorKronecker D x * D.artinGaloisDef_152 (IsArtinGaloisLtPred22 a c) * D.e2 (D.co D.y₀ x) * D.mvpoly_poly_coeff_ne_zero_lem D.y₀)
    (D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * tensorKronecker D x * ((2 : ℂ)⁻¹ • D.artinGaloisDef_152 (IsArtinGaloisLtPred22 a c) ^ 2) * D.e2 (D.co D.y₀ x) * D.mvpoly_poly_coeff_ne_zero_lem D.y₀)).imp fun p h => ⟨h.1, fun ζ => ?_⟩
  rw [h.2, CoreArithmeticNs2170, PolynomialRingsNs280.detDef_26, sum_eq_lem_1440]
  simp only [mul_add, add_mul, mul_one, mul_smul_comm, smul_mul_assoc, mul_assoc]
  congr 1
  abel
theorem norm_mem_lem_24 : ‖CoreArithmeticNs2170 a c x 0‖ = matrixMatrixDef_4 D x := by rw [CoreArithmeticNs2170, combinatorics_graph_eq_lem_5910, mul_one, CombinatoricsGraphNs1064.matrixMatrixDef_4]
variable (hx : x ∈ D.X)
include hx
theorem combinatorics_graph_eq_lem_168 (s : ℝ) : IsTensorLiouvilleMemPred2 D (G a c s) x (prod_eq_lem_152 (s • IsArtinGaloisLtPred22 a c) *ᵥ x) := by
  obtain ⟨y, t⟩ := a.pos ((s : ℂ) • mvpoly_poly_eq_lem_10 c) (fun j => by simp [mvpoly_poly_eq_lem_10]) x hx
  have t' : IsTensorLiouvilleMemPred2 D (G a c s) x y := t
  have e := combinatorics_graph_eq_lem_2154 (artin_galois_eq_lem_8258 a c s ▸ t')
  rwa [← e]
theorem combinatorics_graph_ne_zero_lem_276 (j : Fin a.m) : ⁅card_iff_lem_18 (a.N j), x⁆ ≠ 0 := fun h => by
  have h3 : ad D.L ℝ x *ᵥ card_iff_lem_18 (a.N j) = 0 := by rw [L.matrix_eq_lem_1910, neg_eq_zero]; exact h
  have h4 := (CombinatoricsGraphNs1064.P.IsConvexMeasureExistsPred2 hx).2.dotProduct_mulVec_pos (x := card_iff_lem_18 (a.N j)) fun e => a.ind.ne_zero j (funext fun i =>
    Int.cast_eq_zero.1 (congrFun ((core_arithmetic_eq_lem_3774 _).symm.trans e) i))
  rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h3,
    mulVec_zero, smul_zero, add_zero, dotProduct_neg, L.matrix_linear_eq_lem_12614, (isNilpotent_trace_of_isNilpotent ⟨2, by
      rw [sq, ← mul_assoc, core_arithmetic_eq_lem_3774, CombinatoricsGraphNs1064.Y.matrix_eq_lem_2770, ← map_mul, ← map_mul, (a.polynomialRingsDef_124 j j j).2, map_zero, zero_mul]⟩).eq_zero,
    neg_zero] at h4
  exact lt_irrefl _ h4
theorem combinatorics_graph_exists_lem_458 : IsCoreArithmeticExistsPred90 a c k f x 0 = f x := by
  rw [IsCoreArithmeticExistsPred90, combinatorics_graph_eq_lem_5910, card_exists_lem_116 artinGaloisDef_260 hx N.CoreArithmeticNs322.matrix_linear_eq_zero_lem_90 (N.CoreArithmeticNs322.det_ne_zero_lem_2 hx), CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_21562 combinatoricsGraphDef_36 hx, one_pow, div_one]
variable {a c}
theorem combinatorics_graph_exists_lem_10 (h : ∃ y, IsTensorLiouvilleMemPred2 D (G a c (I * ζ.im)) x y) : ∃ y, IsTensorLiouvilleMemPred2 D (G a c ζ) x y := h.elim fun y t => ⟨_, by
  have := (core_arithmetic_eq_lem_9512 artinGaloisDef_260 hx (matrix_linear_prop_lem_1686 a c _) t (matrix_linear_prop_lem_1686 a c ζ.re)).1 (combinatorics_graph_eq_lem_168 a c t.1 _)
  rwa [← convex_measure_eq_lem_5582, mul_comm I, re_add_im] at this⟩
section
variable (t : IsTensorLiouvilleMemPred2 D (G a c ζ) x y)
include t
theorem matrix_linear_eq_lem_12938 : matrixMatrixDef_4 D y * ‖D.detDef_26 (G a c ζ) x‖ ^ 2 = ‖CoreArithmeticNs2170 a c x (I * (2 * ζ.im : ℝ))‖ := (norm_eq_lem_106 artinGaloisDef_260 a combinatoricsGraphDef_36 (z := ζ • mvpoly_poly_eq_lem_10 c) hx t).trans (by
  rw [CoreArithmeticNs2170, G, show -star (ζ • mvpoly_poly_eq_lem_10 c) + ζ • mvpoly_poly_eq_lem_10 c = (I * (2 * ζ.im : ℝ)) • mvpoly_poly_eq_lem_10 c by
    ext j; apply Complex.ext <;> simp [mvpoly_poly_eq_lem_10, two_mul, add_mul]])
theorem artin_galois_ne_zero_lem_398 : D.detDef_26 (G a c ζ) x ≠ 0 := ((combinatoricsGraphDef_36 D).1 _ (matrix_linear_prop_lem_1686 a c ζ) x hx y t).1
theorem card_prod_mem_lem_62 (g : CoreArithmeticNs1920 D.n ℂ) : D.detDef_26 (g * G a c ζ) x = D.detDef_26 g y * D.detDef_26 (G a c ζ) x := ((combinatoricsGraphDef_36 D).1 _ (matrix_linear_prop_lem_1686 a c ζ) x hx y t).2.1 g
theorem combinatorics_graph_ne_zero_lem_42 : CoreArithmeticNs2170 a c x ζ ≠ 0 := (card_prod_mem_lem_62 hx t _).trans_ne (mul_ne_zero (core_arithmetic_ne_zero_lem_320 hx t.1) (artin_galois_ne_zero_lem_398 hx t))
theorem combinatorics_graph_eq_lem_1546 (h : D.ComplexAnalyticNs154 f) : AnalyticAt ℂ (fun q => f (IsCombinatoricsGraphExistsPred x (G a c q))) ζ :=
  let ⟨e, _, b⟩ := polynomial_rings_eq_lem_5700 artinGaloisDef_260 IsNormAbsLtPred hx (discr_eq_zero_lem a c ζ) (matrix_linear_prop_lem_1686 a c) t; combinatorics_graph_eq_lem_4870 h (e.mono fun _ h => h.1) b
theorem combinatorics_graph_eq_lem_5738 (h : D.ComplexAnalyticNs154 f) : AnalyticAt ℂ (IsCoreArithmeticExistsPred90 a c k f x) ζ := (combinatorics_graph_eq_lem_1546 hx t h).div
  (AnalyticAt.pow (f := fun q => D.detDef_26 (G a c q) x) (combinatorics_graph_mem_lem_288 (discr_eq_zero_lem a c ζ) x) k) (pow_ne_zero _ (artin_galois_ne_zero_lem_398 hx t))
theorem norm_eq_lem_280 : ‖IsCoreArithmeticExistsPred90 a c k f x ζ‖ ^ 2 * ‖CoreArithmeticNs2170 a c x (I * (2 * ζ.im : ℝ))‖ ^ k = norm_integral_eq_of_measurable_lem D k f y ^ 2 := by
  have := norm_ne_zero_iff.2 (artin_galois_ne_zero_lem_398 hx t)
  rw [← matrix_linear_eq_lem_12938 hx t, IsCoreArithmeticExistsPred90, card_exists_lem_116 artinGaloisDef_260 hx (matrix_linear_prop_lem_1686 a c ζ) t, finrank_abs_zmod_eq_lem, norm_div, norm_pow, mul_pow, div_pow, pow_right_comm _ 2 k]
  field_simp
theorem combinatorics_graph_eq_lem_424 (h : IsMatrixLinearEqPred634 D.L D.y₀ γ) {p : ℂ} (e : IsAbsPropPred2 D γ = G a c p) (l : f (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ k * f y) :
    IsCoreArithmeticExistsPred90 a c k f x (ζ + p) = IsCoreArithmeticExistsPred90 a c k f x ζ := by
  have := (core_arithmetic_eq_lem_9512 artinGaloisDef_260 hx (matrix_linear_prop_lem_1686 a c ζ) t (core_arithmetic_mem_lem_812 h).1).1 ((core_arithmetic_mem_lem_812 h).2.2 y t.1)
  rw [IsCoreArithmeticExistsPred90, IsCoreArithmeticExistsPred90, add_comm, convex_measure_eq_lem_5582, ← e, card_exists_lem_116 artinGaloisDef_260 hx (N.CoreArithmeticNs322.matrix_linear_eq_lem_2506 (core_arithmetic_mem_lem_812 h).1 (matrix_linear_prop_lem_1686 a c ζ)) this, card_exists_lem_116 artinGaloisDef_260 hx (matrix_linear_prop_lem_1686 a c ζ) t,
    card_prod_mem_lem_62 hx t, l, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ (schemesCurvesDef_654 combinatoricsGraphDef_36 h t.1).1)]
theorem artin_galois_eq_lem_2758 : rho D y x * ‖CoreArithmeticNs2170 a c x ζ‖ ^ 2 = matrixMatrixDef_4 D x * ‖CoreArithmeticNs2170 a c x (I * (2 * ζ.im : ℝ))‖ := by
  have := norm_ne_zero_iff.2 (core_arithmetic_ne_zero_lem_320 hx t.1)
  rw [← matrix_linear_eq_lem_12938 hx t, CoreArithmeticNs2170, card_prod_mem_lem_62 hx t, rho, norm_mul]
  field_simp
end
theorem norm_le_lem_1012 {S : Set ℂ} (T : ∀ ζ ∈ S, ∃ y, IsTensorLiouvilleMemPred2 D (G a c ζ) x y) {u v : ℂ} {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (h : ∀ r ∉ S, t * ‖u - r‖ ≤ ‖v - r‖) : t ^ (D.n * 2) * ‖CoreArithmeticNs2170 a c x u‖ ≤ ‖CoreArithmeticNs2170 a c x v‖ := by
  obtain ⟨p, d, e⟩ := poly_nat_deg_le_lem_8 a c x
  rw [← e, ← e]
  exact norm_le_of_poly_nat_deg_lem p t0 t1 d fun r z => h r fun m => (T r m).elim fun _ t => combinatorics_graph_ne_zero_lem_42 hx t ((e r).symm.trans z)
theorem mvpoly_poly_tot_deg_exists_lem_12 (T : ∀ ζ : ℂ, 0 ≤ ζ.im → ∃ y, IsTensorLiouvilleMemPred2 D (G a c ζ) x y) {s t : ℝ} (s0 : 0 ≤ s) (l : s ≤ t) :
    ‖CoreArithmeticNs2170 a c x (I * s)‖ ≤ ‖CoreArithmeticNs2170 a c x (I * t)‖ := by
  have := norm_le_lem_1012 hx (S := {ζ | 0 ≤ ζ.im}) T (u := I * s) (v := I * t) zero_le_one le_rfl fun r m => by
    have m : r.im < 0 := not_le.1 m
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, I_mul_re, I_mul_im, ofReal_re, ofReal_im]
    nlinarith
  rwa [one_pow, one_mul] at this
theorem convex_measure_eq_lem_1766 (j : Fin a.m) : Tendsto (fun t : ℝ => ‖CoreArithmeticNs2170 a (Pi.single j 1) x (I * (2 * t : ℝ))‖) atTop atTop := by
  obtain ⟨p, -, hp⟩ := poly_nat_deg_le_lem_8 a (Pi.single j 1) x
  have d : 0 < p.degree := not_le.1 fun h => combinatorics_graph_ne_zero_lem_276 a hx j (by
    have fix : ∀ s : ℝ, x = prod_eq_lem_152 (s • card_iff_lem_18 (a.N j)) *ᵥ x := fun s => by_contra fun c => by
      have t := combinatorics_graph_eq_lem_168 a (Pi.single j 1) hx s
      have e := artin_galois_eq_lem_2758 hx t
      have e2 : ∀ ζ, ‖CoreArithmeticNs2170 a (Pi.single j 1) x ζ‖ = matrixMatrixDef_4 D x := fun ζ => by
        rw [← norm_mem_lem_24 a (Pi.single j 1), ← hp, ← hp, Polynomial.eq_C_of_degree_le_zero h]; simp
      rw [combinatorics_graph_eq_lem_728] at t e
      rw [e2, e2, ← sq, mul_eq_right₀ (pow_pos (combinatorics_graph_le_lem_2564 hx) 2).ne', rho, div_eq_one_iff_eq
        (pow_ne_zero _ (norm_ne_zero_iff.2 (core_arithmetic_ne_zero_lem_320 hx t.1))), mul_comm] at e
      exact ((combinatoricsGraphDef_36 D).2.2.2.1 x hx _ t.1 c).ne e
    have h1 := fix 1
    have h2 := fix (-1)
    simp only [combinatorics_graph_eq_lem_1368, smul_lie, lie_smul] at h1 h2
    linear_combination (norm := module) (2⁻¹ : ℝ) • h2 - (2⁻¹ : ℝ) • h1)
  simp only [← hp]
  exact p.tendsto_norm_atTop d (by
    simp only [norm_mul, norm_I, norm_real, one_mul]
    exact tendsto_norm_atTop_atTop.const_mul_atTop (by simp))

end PureShimura.CoreArithmeticNs3740.H
