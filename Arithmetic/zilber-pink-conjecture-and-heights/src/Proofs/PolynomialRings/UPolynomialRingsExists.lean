import Proofs.CoreArithmetic.UCoreArithmeticMem
import Proofs.MatrixLinear.USubmoduleIff72
import Proofs.MatrixLinear.HMatrixEq1370
import Proofs.CoreArithmetic.YCoreArithmeticEqPart6

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.U
open Matrix Complex
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 artinGaloisDef_1040 absDef_314 artinGaloisDef_132 matrixDef_792 toR PolynomialRingsNs660 matrix_linear_eq_lem_7998 abelian_heights_eq_lem_1568 matrixMatrixDef_250 matrix_linear_eq_zero_of_mvpoly_poly_lem_124)
open W (artin_galois_iff_lem_86 coreArithmeticDef_224 SchemesCurvesNs450 norm_integral_eq_of_measurable_lem IsPolynomialRingsNeZeroPred)
open CombinatoricsGraphNs1064 (matrixMatrixDef_4 IsAbsPropPred2)
open CombinatoricsGraphNs1064.Y (grw coreArithmeticDef_292 card_exists_lem_116 core_arithmetic_eq_lem_9512 artinGaloisDef_1432)
open CombinatoricsGraphNs1064.P (core_arithmetic_mem_lem_812)
open R (contDef_18 complex_analytic_eq_lem_734)
open H (artinGaloisDef_260 IsArtinGaloisLtPred22 G IsCoreArithmeticExistsPred90 prod_eq_lem_152 combinatorics_graph_le_lem_2564 combinatorics_graph_ne_zero_lem_238)
open N (IsTensorLiouvilleMemPred2)
open MatrixLinearNs1676.MatrixLinearNs2118 (core_arithmetic_iff_lem_556 polynomial_rings_eq_lem_90)
open scoped N.CoreArithmeticNs3758
variable {D : PolynomialRingsNs280} {g B M p b k Y : ℕ} {q : ℚ} {r : Fin D.n → AbelianHeightsNs14 g ℚ} {τ : IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {𝒥 f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ}
  {Γ : Subgroup (matrixLinearDef_768 D.n)} {S : Matrix (artinGaloisDef_1040 g) (Fin g) ℝ}

abbrev IsPolynomialRingsExistsPred296 (D : PolynomialRingsNs280) := grw (fun y : D.X => 1 + ‖y.1‖) fun y => CombinatoricsGraphNs1064.P.matrix_linear_le_lem_14 y.1
theorem norm_abs_iff_lem : f ∈ D.IsNormAbsExistsPred8 ↔ D.ComplexAnalyticNs154 f ∧ (fun y : D.X => f y) ∈ IsPolynomialRingsExistsPred296 D := and_congr_right' ⟨fun ⟨C, e, h⟩ => ⟨|C|, e, abs_nonneg C,
  fun y => (h y y.2).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))⟩, fun ⟨C, e, _, h⟩ => ⟨C, e, fun y m => h ⟨y, m⟩⟩⟩
theorem polynomial_rings_mem_of_norm_lem_2 {φ : D.X → ℂ} {ψ : D.X → ℝ} (a : (fun y => (ψ y : ℂ)) ∈ IsPolynomialRingsExistsPred296 D) (h : ∀ y, ‖φ y‖ ^ 2 ≤ ψ y) : φ ∈ IsPolynomialRingsExistsPred296 D :=
  let ⟨C, e, c, k⟩ := add_mem (one_mem (IsPolynomialRingsExistsPred296 D)) a
  ⟨C, e, c, fun y => le_trans (by
    refine le_trans ?_ (re_le_norm _)
    simp only [Pi.add_apply, Pi.one_apply, add_re, one_re, ofReal_re]
    nlinarith [h y]) (k y)⟩
theorem norm_abs_exists_lem_22 {ι κ : Type} [Fintype ι] [Fintype κ] (F : IsPolynomialRingsEqPred490 D.n ℝ →ₗ[ℝ] ι → κ → ℝ) (c : ι → κ → ℝ) :
    ∃ C > 0, ∀ y i j, |(F y + c) i j| ≤ C * (1 + ‖y‖) := ⟨‖LinearMap.toContinuousLinearMap F‖ + ‖c‖ + 1, by positivity, fun y i j =>
  ((norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans (norm_add_le_of_le ((LinearMap.toContinuousLinearMap F).le_opNorm y) le_rfl))).trans
    (by nlinarith [norm_nonneg (LinearMap.toContinuousLinearMap F), norm_nonneg y, mul_nonneg (norm_nonneg c) (norm_nonneg y)])⟩
theorem polynomial_rings_eq_of_mvpoly_poly_lem_130 {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} (h : P.IsHomogeneous k) : ∃ C, ∀ v, ‖MvPolynomial.eval v P‖ ≤ C * ‖v‖ ^ k :=
  ⟨∑ μ ∈ P.support, ‖P.coeff μ‖, fun v => by
    rw [MvPolynomial.eval_eq', Finset.sum_mul]
    refine norm_sum_le_of_le _ fun μ m => ?_
    rw [norm_mul, norm_prod, ← h (MvPolynomial.mem_support_iff.1 m), Finsupp.weight_eq_sum, ← Finset.prod_pow_eq_pow_sum]
    simp only [norm_pow, Pi.one_apply, smul_eq_mul, mul_one]
    gcongr
    exact norm_le_pi_norm v _⟩

theorem cont_norm_exists_lem_6 (a : D.MatrixLinearNs1498) (R : Finset (matrixLinearDef_768 D.n)) : ∃ ρ, ∀ δ ∈ R, ∀ c, ‖c‖ ≤ 6 → ∀ x ∈ a.K, ‖arithmeticAction δ (prod_eq_lem_152 ((1 : ℝ) • IsArtinGaloisLtPred22 a c) *ᵥ x)‖ ≤ ρ := by
  have abelianHeightsDef_244 : Continuous (IsArtinGaloisLtPred22 a) := continuous_finset_sum _ fun j _ => (continuous_apply j).smul continuous_const
  have coreArithmeticDef_2748 : Continuous (ad D.L ℝ) := (PureShimura.L.matrixDef_478 D.L ℝ).continuous_of_finiteDimensional
  have IsSumEqPred54 : Continuous (prod_eq_lem_152 (D := D)) := (continuous_const.add coreArithmeticDef_2748).add ((coreArithmeticDef_2748.pow 2).const_smul (2⁻¹ : ℝ))
  obtain ⟨ρ, h⟩ := ((isCompact_closedBall (0 : IsPolynomialRingsEqPred490 a.m ℝ) 6).prod a.matrix_linear_exists_lem_198.1).exists_bound_of_continuousOn
    (f := fun u (δ : R) => arithmeticAction δ.1 (prod_eq_lem_152 ((1 : ℝ) • IsArtinGaloisLtPred22 a u.1) *ᵥ u.2)) (continuous_pi fun δ => continuous_const.matrix_mulVec
      ((IsSumEqPred54.comp ((abelianHeightsDef_244.comp continuous_fst).const_smul (1 : ℝ))).matrix_mulVec continuous_snd)).continuousOn
  exact ⟨ρ, fun δ d c l x m => (norm_le_pi_norm (fun δ : R => arithmeticAction δ.1 (prod_eq_lem_152 ((1 : ℝ) • IsArtinGaloisLtPred22 a c) *ᵥ x)) ⟨δ, d⟩).trans
    (h (c, x) ⟨mem_closedBall_zero_iff.2 l, m⟩)⟩
theorem polynomial_rings_exists_lem_558 (L : ConvexMeasureCellNs8 D Γ Y) (hf : CoreArithmeticStepNs2 D Γ 1 k f) (a : D.MatrixLinearNs1498) : ∃ C, ∀ x ∈ a.K, ∀ c (s : ℝ) y, IsTensorLiouvilleMemPred2 D (G a c s) x y → norm_integral_eq_of_measurable_lem D k f y ≤ C := by
  obtain ⟨R, -, hR⟩ := card_exists_lem L
  obtain ⟨ρ, hρ⟩ := cont_norm_exists_lem_6 a R
  obtain ⟨A, e, a0, hA⟩ := (norm_abs_iff_lem.1 (core_arithmetic_iff_lem_556.1 hf).1).2
  refine ⟨A * (1 + ρ) ^ e, fun x m c s y t₀ => ?_⟩
  have hx := a.matrix_linear_exists_lem_198.2 m
  obtain ⟨γ, g1, g2, coreArithmeticDef_2204⟩ := artinGaloisDef_1432 artinGaloisDef_260 a 3 fun j => ⌊s * c j / 6⌋
  have t := H.combinatorics_graph_eq_lem_168 a (fun j => s * c j - ⌊s * c j / 6⌋ * 6) hx 1
  have t' := (core_arithmetic_eq_lem_9512 artinGaloisDef_260 hx (H.matrix_linear_prop_lem_1686 _ _ _) t (core_arithmetic_mem_lem_812 g2).1).1 ((core_arithmetic_mem_lem_812 g2).2.2 _ t.1)
  rw [show IsAbsPropPred2 D γ * G a _ _ = G a c s by
    rw [coreArithmeticDef_2204, G, G, ← (artinGaloisDef_260 D).2.1]
    exact congrArg (fun z => D.e2 (a.sumDef_266 z)) (funext fun j => by
      simp only [mvpoly_poly_eq_lem_10, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring)] at t'
  obtain ⟨δ, d1, d2, d3⟩ := hR _ (inv_mem g1)
  have m' := CombinatoricsGraphNs1064.P.polynomial_rings_mem_lem_578 (polynomial_rings_eq_lem_90 d2) t.1
  rw [← MatrixLinearNs1676.MatrixLinearNs2118.core_arithmetic_eq_lem_5260 H.combinatoricsGraphDef_36 (L.1 d3) t₀.1 ((core_arithmetic_iff_lem_556.1 hf).2 _ d3 _ t₀.1), ← card_exists_lem_116 artinGaloisDef_260 hx (H.matrix_linear_prop_lem_1686 _ _ _) t₀,
    card_exists_lem_116 artinGaloisDef_260 hx (H.matrix_linear_prop_lem_1686 _ _ _) t', ← CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950, inv_mul_cancel_right]
  refine (H.abs_le_lem_2132 m').trans ((hA ⟨_, m'⟩).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl
    (hρ δ d1 _ ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => ?_) x m)) e) a0))
  exact (abs_of_nonneg (Int.sub_floor_div_mul_nonneg _ (by norm_num))).trans_le (Int.sub_floor_div_mul_lt _ (by norm_num)).le

variable (h : ConvexMeasureNs1758 D 1 r τ B q)
include h
theorem matrix_norm_abs_exists_lem_2 (u v : IsPolynomialRingsEqPred490 D.n ℝ) : PolynomialRingsNs660 (contDef_18 r u) ∧ contDef_18 r u * contDef_18 r v - contDef_18 r v * contDef_18 r u = contDef_18 r ⁅u, v⁆ := h.lie u v (core_arithmetic_mem_lem_652 u) (core_arithmetic_mem_lem_652 v)
theorem core_arithmetic_eq_lem_17688 {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι (artinGaloisDef_1040 g) ℝ) (E : Matrix (artinGaloisDef_1040 g) κ ℝ) :
    ∃ C > 0, ∀ y ∈ D.X, ∀ i j, |(A * artinGaloisDef_132 (τ y) * E) i j| ≤ C * (1 + ‖y‖) := by
  obtain ⟨ζ, -, -, -, e⟩ := h.cen
  refine (norm_abs_exists_lem_22 ⟨⟨fun y => A * (2 : ℝ) • contDef_18 r y * E, fun u v => by rw [map_add, smul_add, Matrix.mul_add, Matrix.add_mul]; rfl⟩,
    fun c u => show A * (2 : ℝ) • contDef_18 r (c • u) * E = c • (A * (2 : ℝ) • contDef_18 r u * E) by
      rw [map_smul, smul_comm, Matrix.mul_smul, Matrix.smul_mul]⟩ (A * ζ * E)).imp fun C => And.imp_right fun k y m i j => ?_
  rw [(e y (val_lt_lem_18 m)).2, Matrix.mul_add, Matrix.add_mul]
  exact k y i j
theorem polynomial_rings_mem_of_matrix_lem_2 (S : Matrix (artinGaloisDef_1040 g) (Fin g) ℝ) : (fun y : D.X => (SchemesCurvesNs400 (τ y) S : ℂ)) ∈ IsPolynomialRingsExistsPred296 D := by
  obtain ⟨C, c0, k⟩ := core_arithmetic_eq_lem_17688 h (-(Sᵀ * J (Fin g) ℝ)) S
  refine ⟨g.factorial * C ^ g, g, by positivity, fun y => ?_⟩
  have := det_le (abv := AbsoluteValue.abs) (k y y.2)
  rwa [Fintype.card_fin, nsmul_eq_mul, mul_pow, ← mul_assoc, Matrix.neg_mul, Matrix.mul_assoc Sᵀ, ← Matrix.mul_neg, AbsoluteValue.abs_apply,
    ← Real.norm_eq_abs, ← norm_real] at this

theorem matrix_linear_eq_zero_lem_350 (a : D.MatrixLinearNs1498) (m : x ∈ a.K) (i j : Fin a.m) : contDef_18 r (card_iff_lem_18 (a.N i)) * contDef_18 r (card_iff_lem_18 (a.N j)) = 0 := by
  obtain ⟨ζ, -, -, -, e⟩ := h.cen
  obtain ⟨R, hR⟩ := a.IsMvpolyPolyCardExistsPred10
  have k : ∀ c : IsPolynomialRingsEqPred490 a.m ℝ, (∀ j, 0 ≤ c j) → contDef_18 r (IsArtinGaloisLtPred22 a c) * contDef_18 r (IsArtinGaloisLtPred22 a c) = 0 := fun c c0 => Matrix.ext fun u v => by
    have matrix_linear_le_lem_368 := (contDef_18 r).continuous_of_finiteDimensional
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : IsPolynomialRingsEqPred490 D.n ℝ) R).exists_bound_of_continuousOn (f := fun w =>
      ((((2 : ℝ) • contDef_18 r w + ζ) * contDef_18 r (IsArtinGaloisLtPred22 a c) + contDef_18 r (IsArtinGaloisLtPred22 a c) * ((2 : ℝ) • contDef_18 r w + ζ)) u v,
        (((2 : ℝ) • contDef_18 r w + ζ) * ((2 : ℝ) • contDef_18 r w + ζ) + 1) u v)) (Continuous.continuousOn (by fun_prop))
    by_contra z
    have z0 := abs_pos.2 z
    obtain ⟨t, t1, t2⟩ : ∃ t : ℝ, 1 ≤ t ∧ 2 * |C| < t * |(contDef_18 r (IsArtinGaloisLtPred22 a c) * contDef_18 r (IsArtinGaloisLtPred22 a c)) u v| :=
      ⟨2 * |C| / _ + 1, le_add_of_nonneg_left (by positivity), by rw [add_mul, div_mul_cancel₀ _ z0.ne']; linarith⟩
    have p : ∀ j, 0 ≤ t * c j := fun j => mul_nonneg (by linarith) (c0 j)
    obtain ⟨y, hy⟩ := a.pos (fun j => I * (t * c j : ℝ)) (fun j => by simpa using p j) x (a.matrix_linear_exists_lem_198.2 m)
    have linear_recurrence_eq_lem_486 := norm_prod_le_iff.1 ((hC _ (mem_closedBall_zero_iff.2 (hR _ p x m y hy))).trans (le_abs_self C))
    have linear_recurrence_eq_lem_500 := ((matrix_linear_eq_lem_7998 g).1 _ (core_arithmetic_eq_lem_3370 h hy.1)).1
    rw [show (∑ j, (t * c j / 2) • fun i => (a.N j i : ℝ)) = (t / 2) • IsArtinGaloisLtPred22 a c by
      simp only [IsArtinGaloisLtPred22, Finset.smul_sum, smul_smul, H.core_arithmetic_eq_lem_3774, div_mul_eq_mul_div], show (2 : ℝ) • contDef_18 r (y + (t / 2) • IsArtinGaloisLtPred22 a c) + ζ =
        artinGaloisDef_132 (τ y) + t • contDef_18 r (IsArtinGaloisLtPred22 a c) by rw [(e y (val_lt_lem_18 hy.1)).2, map_add, map_smul, complex_analytic_eq_lem_734]; module] at linear_recurrence_eq_lem_486
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, linear_recurrence_eq_lem_500, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_le] at linear_recurrence_eq_lem_486
    rcases abs_cases ((contDef_18 r (IsArtinGaloisLtPred22 a c) * contDef_18 r (IsArtinGaloisLtPred22 a c)) u v) with ⟨w, -⟩ | ⟨w, -⟩ <;> rw [w] at t2 <;>
      nlinarith [linear_recurrence_eq_lem_486.1.1, linear_recurrence_eq_lem_486.1.2, linear_recurrence_eq_lem_486.2.1, linear_recurrence_eq_lem_486.2.2, abs_nonneg C]
  have s : ∀ i j : Fin a.m, (0 : ℝ) ≤ (Pi.single i 1 : IsPolynomialRingsEqPred490 a.m ℝ) j := fun i j => by by_cases e : j = i <;> simp [e]
  have linear_recurrence_eq_lem_486 := fun i => k _ (s i)
  have linear_recurrence_eq_lem_500 := k (Pi.single i 1 + Pi.single j 1) fun l => add_nonneg (s i l) (s j l)
  have linear_recurrence_eq_lem_320 := (matrix_norm_abs_exists_lem_2 h (card_iff_lem_18 (a.N i)) (card_iff_lem_18 (a.N j))).2
  rw [show IsArtinGaloisLtPred22 a _ = IsArtinGaloisLtPred22 a (Pi.single i 1) + IsArtinGaloisLtPred22 a (Pi.single j 1) by simp only [IsArtinGaloisLtPred22, Pi.add_apply, add_smul, Finset.sum_add_distrib],
    map_add, add_mul, mul_add, mul_add, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_486, H.combinatorics_graph_eq_lem_728, H.combinatorics_graph_eq_lem_728] at linear_recurrence_eq_lem_500
  rw [matrix_linear_eq_lem_1802, (a.polynomialRingsDef_124 i j i).1, show card_iff_lem_18 0 = 0 from map_zero (matrixLinearDef_154 _), map_zero] at linear_recurrence_eq_lem_320
  linear_combination (norm := module) (2 : ℝ)⁻¹ • linear_recurrence_eq_lem_500 + (2 : ℝ)⁻¹ • linear_recurrence_eq_lem_320

theorem sum_exists_lem_260 (a : D.MatrixLinearNs1498) : ∃ S, MatrixLinearNs1324 S ∧ ∀ x ∈ a.K, ∀ c (s : ℝ) y, IsTensorLiouvilleMemPred2 D (G a c s) x y → SchemesCurvesNs400 (τ y) S = SchemesCurvesNs400 (τ x) S := by
  have e : ∀ j, toR (∑ k, (a.N j k : ℚ) • r k) = contDef_18 r (card_iff_lem_18 (a.N j)) := fun j => Matrix.ext fun u v => by
    simp [toR, contDef_18, Fintype.linearCombination_apply, Matrix.sum_apply]
  let ι : AbelianHeightsNs14 g ℚ →+* AbelianHeightsNs14 g ℝ := (Rat.castHom ℝ).mapMatrix
  have inj : Function.Injective ι := Matrix.map_injective Rat.cast_injective
  obtain ⟨S, s1, s2⟩ := norm_le_lem_1096 (n := fun j : a.K × Fin a.m => ∑ k, (a.N j.2 k : ℚ) • r k) (fun j => inj (by
    rw [map_add, map_mul, map_mul, map_zero, show ι (J (Fin g) ℚ) = J (Fin g) ℝ by ext (i | i) (j | j) <;> simp [ι, J, one_apply, apply_ite]]
    exact (e j.2 ▸ (matrix_norm_abs_exists_lem_2 h _ 0).1 : PolynomialRingsNs660 (toR _)))) fun i j => inj ((map_mul ι _ _).trans
      ((congrArg₂ _ (e _) (e _)).trans ((matrix_linear_eq_zero_lem_350 h a i.1.2 _ _).trans (map_zero ι).symm)))
  refine ⟨S, s1, fun x m c s y t => congrArg det (sub_eq_zero.1 ?_)⟩
  have z : contDef_18 r (s • IsArtinGaloisLtPred22 a c) * S = 0 := by
    simp only [IsArtinGaloisLtPred22, map_smul, map_sum, Matrix.smul_mul, Matrix.sum_mul, ← e, fun j => s2 (⟨x, m⟩, j), smul_zero, Finset.sum_const_zero]
  have k : ∀ v : IsPolynomialRingsEqPred490 D.n ℝ, Sᵀ * (J (Fin g) ℝ * contDef_18 r ⁅s • IsArtinGaloisLtPred22 a c, v⁆) * S = 0 := fun v => by
    rw [← (matrix_norm_abs_exists_lem_2 h _ v).2, mul_sub, ← mul_assoc, eq_neg_of_add_eq_zero_right (matrix_norm_abs_exists_lem_2 h _ v).1]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, z, Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg]
    rw [← Matrix.mul_assoc, ← transpose_mul, z, transpose_zero, Matrix.zero_mul, neg_zero, sub_zero]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, matrixMatrixDef_250, matrixMatrixDef_250, neg_sub_neg, ← neg_sub, ← mul_sub, R.abelian_heights_lt_lem_46 h (val_lt_lem_18 t.1) (val_lt_lem_18 (a.matrix_linear_exists_lem_198.2 m)),
    CombinatoricsGraphNs1064.Y.combinatorics_graph_eq_lem_2154 (H.artin_galois_eq_lem_8258 a c s ▸ t :), H.combinatorics_graph_eq_lem_1368, add_assoc, add_sub_cancel_left]
  simp only [map_add, map_smul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, k,
    smul_zero, add_zero, neg_zero]

variable (mvpolyPolyDef_720 : CoreArithmeticNs1748 D 1 τ p b 𝒥)
include mvpolyPolyDef_720
theorem log_exists_lem_10 {𝒯 : _} (L : MatrixLinearNs2372.ConvexMeasureCellNs8 g M 𝒯) {P : MvPolynomial _ ℂ} (a : P.IsHomogeneous (2 * b)) :
    (fun y => 𝒥 y * MvPolynomial.eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ y)) P) ∈ D.IsNormAbsExistsPred8 := by
  obtain ⟨C₀, c0, e⟩ := mvpolyPolyDef_720.norm_integral_eq_of_measurable_lem
  obtain ⟨_, -, C, c1, k⟩ := derivDef_82 L
  obtain ⟨C₁, c2, linear_recurrence_eq_lem_486⟩ := core_arithmetic_eq_lem_17688 h (1 : AbelianHeightsNs14 g ℝ) (J (Fin g) ℝ)
  obtain ⟨C₂, linear_recurrence_eq_lem_500⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_130 a
  obtain ⟨C₃, c, linear_recurrence_eq_lem_320, -⟩ := (H.combinatoricsGraphDef_36 D).2.2.2.2
  simp only [Matrix.one_mul] at linear_recurrence_eq_lem_486
  refine norm_abs_iff_lem.2 ⟨(AbelianHeightsNs16.artin_galois_prop_lem_1672 D).mul_mem mvpolyPolyDef_720.artin_galois_prop_lem_1672.1 (core_arithmetic_mem_lem_718 h mvpolyPolyDef_720 ((MatrixLinearNs2372.core_arithmetic_le_lem_1154 g M 𝒯 L).2.2.2.2.2.2.2 _ P a).artin_galois_prop_lem_1672),
    polynomial_rings_mem_of_norm_lem_2 (ψ := fun y => C₀ * C₂ ^ 2 * (C * C₁ ^ g) ^ b * |C₃| ^ p * (1 + ‖y.1‖) ^ (g * b + c * p))
      ⟨_, _, by positivity, fun y => ((norm_real _).trans (abs_of_nonneg (by positivity))).le⟩ fun y => ?_⟩
  have n0 := (core_arithmetic_eq_lem_3370 h y.2).2.det_pos
  have matrixLinearDef_936 := combinatorics_graph_le_lem_2564 y.2
  have n1 : 0 ≤ nu_2 M (τ y) := by rw [nu_2]; positivity
  calc _ = ‖𝒥 y‖ ^ 2 * ‖MvPolynomial.eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ y)) P‖ ^ 2 * 1 ^ p := by rw [one_pow, mul_one, ← mul_pow, ← norm_mul]
    _ ≤ ‖𝒥 y‖ ^ 2 * (C₂ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ y)‖ ^ (2 * b)) ^ 2 * (|C₃| * (1 + ‖y.1‖) ^ c * matrixMatrixDef_4 D y) ^ p := by
      gcongr
      exacts [linear_recurrence_eq_lem_500 _, (linear_recurrence_eq_lem_320 y y.2).2.2.2.1.trans (by gcongr; exact le_abs_self _)]
    _ = C₀ * C₂ ^ 2 * nu_2 M (τ y) ^ b * (|C₃| * (1 + ‖y.1‖) ^ c) ^ p := by
      rw [mul_pow _ (matrixMatrixDef_4 D y), mul_comm _ (matrixMatrixDef_4 D y ^ p), mul_mul_mul_comm, e y (val_lt_lem_18 y.2), nu_2]
      ring
    _ ≤ C₀ * C₂ ^ 2 * (C * (C₁ * (1 + ‖y.1‖)) ^ g) ^ b * (|C₃| * (1 + ‖y.1‖) ^    c) ^ p := by
      gcongr
      exact (k _ (core_arithmetic_eq_lem_3370 h y.2)).2 _ (by positivity) (linear_recurrence_eq_lem_486 y y.2)
    _ = _ := by
      beta_reduce
      generalize 1 + ‖y.1‖ = t
      ring

theorem artin_galois_eq_lem_7100 (L : ConvexMeasureCellNs8 D Γ Y) (hf : CoreArithmeticStepNs2 D Γ 1 (p * k) f) (a : D.MatrixLinearNs1498) : ∃ S C, MatrixLinearNs1324 S ∧ ∀ y ∈ a.set,
    norm_integral_eq_of_measurable_lem D (p * k) f y ^ 2 * SchemesCurvesNs400 (τ y) S ^ (b * k) ≤ C := by
  obtain ⟨C₀, c0, e⟩ := mvpolyPolyDef_720.norm_integral_eq_of_measurable_lem
  obtain ⟨S, s1, s2⟩ := sum_exists_lem_260 h a
  obtain ⟨C, linear_recurrence_eq_lem_486⟩ := polynomial_rings_exists_lem_558 L hf a
  obtain ⟨A, c, a0, linear_recurrence_eq_lem_500⟩ := polynomial_rings_mem_of_matrix_lem_2 h S
  obtain ⟨ρ, linear_recurrence_eq_lem_320⟩ := a.matrix_linear_exists_lem_198.1.isBounded.exists_norm_le
  have n := fun y m => R.mvpoly_poly_matrix_exists_lem_12 h c0 e (val_lt_lem_18 (y := y) m)
  have e1 : ∀ y ∈ D.X, ‖core_arithmetic_eq_zero_lem_70 (τ y) S ^ b / 𝒥 y ^ 1‖ ^ 2 = C₀⁻¹ * SchemesCurvesNs400 (τ y) S ^ b * matrixMatrixDef_4 D y ^ p := fun y m => by
    rw [norm_div, div_pow, pow_one, div_eq_iff (pow_ne_zero _ (norm_ne_zero_iff.2 (n y m))), mul_assoc, mul_comm (matrixMatrixDef_4 D y ^ p), e y (val_lt_lem_18 m),
      norm_pow, pow_right_comm, ← subsetLogPrice (core_arithmetic_eq_lem_3370 h m) s1.1, mul_mul_mul_comm, inv_mul_cancel₀ c0.ne', one_mul, mul_pow]
  have m1 : (fun y => core_arithmetic_eq_zero_lem_70 (τ y) S ^ b / 𝒥 y ^ 1) ∈ D.IsNormAbsExistsPred8 := norm_abs_iff_lem.2 ⟨CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_2016 ((AbelianHeightsNs16.artin_galois_prop_lem_1672 D).pow_mem (core_arithmetic_mem_lem_718 h mvpolyPolyDef_720 (u := (core_arithmetic_eq_zero_lem_70 · S))
    (R.diff_det_eq_of_matrix_lem_12 fun i j => by
      simp only [mul_apply, matrixDef_792, Fintype.sum_sum_type, fromCols_apply_inl, fromCols_apply_inr, Matrix.neg_apply, of_apply]
      fun_prop).differentiableOn) b) mvpolyPolyDef_720.artin_galois_prop_lem_1672.1 n 1, polynomial_rings_mem_of_norm_lem_2 (ψ := fun y => C₀⁻¹ * SchemesCurvesNs400 (τ y) S ^ b) (by
        simp only [ofReal_mul, ofReal_pow]
        exact (IsPolynomialRingsExistsPred296 D).smul_mem ((IsPolynomialRingsExistsPred296 D).pow_mem (polynomial_rings_mem_of_matrix_lem_2 h S) b) (C₀⁻¹ : ℝ)) fun y => (e1 y y.2).trans_le
          (mul_le_of_le_one_right (mul_nonneg (inv_pos.2 c0).le (pow_pos (det_card_abs_le_lem (core_arithmetic_eq_lem_3370 h y.2) s1) b).le)
            (pow_le_one₀ (combinatorics_graph_le_lem_2564 y.2).le (combinatorics_graph_ne_zero_lem_238 y.2)))⟩
  have log_sum_prod_exists_lem : f * (fun y => core_arithmetic_eq_zero_lem_70 (τ y) S ^ b / 𝒥 y ^ 1) ^ k ∈ D.IsNormAbsExistsPred8 := (CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 D).mul_mem (core_arithmetic_iff_lem_556.1 hf).1 ((CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 D).pow_mem m1 k)
  refine ⟨S, C ^ 2 * (A * (1 + ρ) ^ c) ^ (b * k), s1, fun y ⟨t, t0, x, m, tr⟩ => ?_⟩
  have hx := a.matrix_linear_exists_lem_198.2 m
  have u : ∀ ζ : ℂ, 0 ≤ ζ.im → ∃ y, IsTensorLiouvilleMemPred2 D (G a t ζ) x y := fun ζ z =>
    a.pos (ζ • mvpoly_poly_eq_lem_10 t) (fun j => by simpa [mvpoly_poly_eq_lem_10] using mul_nonneg z (t0 j)) x hx
  have e2 : ∀ ζ y, IsTensorLiouvilleMemPred2 D (G a t ζ) x y → ‖IsCoreArithmeticExistsPred90 a t 0 (f * (fun y => core_arithmetic_eq_zero_lem_70 (τ y) S ^ b / 𝒥 y ^ 1) ^ k) x ζ‖ ^ 2 =
      C₀⁻¹ ^ k * (norm_integral_eq_of_measurable_lem D (p * k) f y ^ 2 * SchemesCurvesNs400 (τ y) S ^ (b * k)) := fun ζ y v => by
    rw [IsCoreArithmeticExistsPred90, pow_zero, div_one, card_exists_lem_116 artinGaloisDef_260 hx (H.matrix_linear_prop_lem_1686 _ _ _) v, Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow, mul_pow, pow_right_comm,
      e1 y v.1, H.finrank_abs_zmod_eq_lem]
    ring
  obtain ⟨A', e', matrixLinearDef_1292⟩ := H.norm_le_lem_244 (k := 0) hx u log_sum_prod_exists_lem
  have MatrixLinearNs1918 := (norm_nonneg _).trans (linear_recurrence_eq_lem_320 x m)
  have := pow_le_pow_left₀ (norm_nonneg _) (H.matrix_eq_lem_1370 (M := √(C₀⁻¹ ^ k * (C ^ 2 * (A * (1 + ρ) ^ c) ^ (b * k))))
    (fun ζ z => (u ζ z).elim fun _ v => (H.combinatorics_graph_eq_lem_5738 hx v log_sum_prod_exists_lem.1).differentiableAt) matrixLinearDef_1292 fun s => Real.le_sqrt_of_sq_le (by
      have v := H.combinatorics_graph_eq_lem_168 a t hx s
      have := (det_card_abs_le_lem (core_arithmetic_eq_lem_3370 h hx) s1).le
      rw [e2 _ _ v, s2 x m _ _ _ v]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ H.sqrt_norm_le_lem_8 (linear_recurrence_eq_lem_486 x m _ _ _ v) 2) (pow_le_pow_left₀ this
        ((re_le_norm (SchemesCurvesNs400 (τ x) S : ℝ)).trans ((linear_recurrence_eq_lem_500 ⟨x, hx⟩).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (add_le_add le_rfl (linear_recurrence_eq_lem_320 x m)) c) a0))) _) (by positivity) (sq_nonneg C)) (by positivity))) 2
  rw [Real.sq_sqrt (by positivity), e2 I y tr] at this
  exact le_of_mul_le_mul_left this (by positivity)

omit h mvpolyPolyDef_720
theorem core_arithmetic_lt_lem_330 (poly_prop_of_coeff_lem_4 : MatrixLinearNs2372.IsConvexMeasureEqPred2) (matrix_linear_exists_lem_470 : MatrixLinearNs2372.IsArtinGaloisExistsPred504) (red : IsArtinGaloisExistsPred504) (sg : IsMvpolyPolyDerivExistsPred10) (up : IsMatrixLinearExistsPred414) : MvpolyPolyTotDegStruct32 := fun g => (polynomial_rings_prop_lem_952 poly_prop_of_coeff_lem_4 matrix_linear_exists_lem_470 g).imp fun M₀ =>
    And.imp_right fun lv M M0 d D r τ B q p b 𝒥 s h mvpolyPolyDef_720 => ⟨fun N n P => (lv _ (Nat.mul_pos M0 n) (d.mul_right N)).elim fun _ L =>
      log_exists_lem_10 h mvpolyPolyDef_720 L, fun Γ Y k f L hf => by
  obtain ⟨𝒯, L₀⟩ := lv M M0 d
  obtain ⟨Γ₁, Y₁, L₁, u⟩ := core_arithmetic_mem_lem_1116 up s h one_pos
  obtain ⟨R, -, hR⟩ := card_exists_lem (core_arithmetic_eq_lem_19992 L L₁)
  obtain ⟨c, PP, c0, r1⟩ := red D
  choose 𝒞 f1 f2 using fun P => sg D P c c0
  choose S C s1 s2 using artin_galois_eq_lem_7100 h mvpolyPolyDef_720 L hf
  obtain ⟨C', hC⟩ := (((R.finite_toSet.preimage (f := ((↑) : D.core_arithmetic_eq_of_matrix_lem_476 3 → _)) Subtype.val_injective.injOn).prod
    (PP.finite_toSet.biUnion fun P _ => f1 P)).image fun z => C (coreArithmeticDef_292 artinGaloisDef_260 (polynomial_rings_eq_lem_90 z.1.2) z.2)).bddAbove
  obtain ⟨ε, e0, _, -, linear_recurrence_eq_lem_476⟩ := derivDef_82 L₀
  obtain ⟨C₀, c1, e⟩ := mvpolyPolyDef_720.norm_integral_eq_of_measurable_lem
  refine ⟨√(|C'| / (ε ^ (b * k) * C₀ ^ k)), fun y m => ?_⟩
  obtain ⟨γ, g1, P, g2, coreArithmeticDef_2204⟩ := r1 y m
  obtain ⟨a, a1, t, t0, x, a2, a3⟩ := f2 P _ coreArithmeticDef_2204
  obtain ⟨δ, d1, d2, d3⟩ := hR γ g1
  obtain ⟨ε', -, core_arithmetic_le_lem_3474⟩ := u _ d3.2
  have linear_recurrence_eq_lem_486 := (s2 (coreArithmeticDef_292 artinGaloisDef_260 (polynomial_rings_eq_lem_90 d2) a) (arithmeticAction δ (arithmeticAction γ y)) ⟨t, t0, arithmeticAction δ x, Set.mem_image_of_mem _ a2, (CombinatoricsGraphNs1064.Y.core_arithmetic_eq_lem_2210 artinGaloisDef_260 (polynomial_rings_eq_lem_90 d2) a _).symm.subst
    (motive := fun Z => D.SchemesCurvesNs116 Z _ _) (CombinatoricsGraphNs1064.Y.core_arithmetic_prop_lem_3974 artinGaloisDef_260 (polynomial_rings_eq_lem_90 d2) a _ (a.matrix_linear_exists_lem_198.2 a2) a3).2⟩).trans
    ((hC ⟨(⟨δ, d2⟩, a), ⟨d1, Set.mem_biUnion g2 a1⟩, rfl⟩).trans (le_abs_self _))
  have linear_recurrence_eq_lem_500 := (linear_recurrence_eq_lem_476 _ (matrix_linear_mem_lem_2426 ε' (core_arithmetic_eq_lem_3370 h m))).1 _ (s1 (coreArithmeticDef_292 artinGaloisDef_260 (polynomial_rings_eq_lem_90 d2) a))
  rw [← CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950, MatrixLinearNs1676.MatrixLinearNs2118.core_arithmetic_eq_lem_5260 H.combinatoricsGraphDef_36 (L.1 d3.1) m ((core_arithmetic_iff_lem_556.1 hf).2 _ d3.1 _ m), core_arithmetic_le_lem_3474 y m, H.finrank_abs_zmod_eq_lem] at linear_recurrence_eq_lem_486
  rw [norm_eq_lem_282 L₀ _ (core_arithmetic_eq_lem_3370 h m)] at linear_recurrence_eq_lem_500
  generalize SchemesCurvesNs400 (MatrixLinearNs2372.arithmeticAction ε'.1 (τ y)) (S (coreArithmeticDef_292 artinGaloisDef_260 (polynomial_rings_eq_lem_90 d2) a)) = w at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  haveI : Nonempty (MatrixLinearNs2372.MatrixLinearNs1568 g M) := ⟨fun _ => ⟨0, M0⟩⟩
  have matrixLinearDef_936 := combinatorics_graph_le_lem_2564 m
  have n0 := (core_arithmetic_eq_lem_3370 h m).2.det_pos
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (core_arithmetic_eq_lem_310 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ y)) (𝒥 y) (2 * b)) k) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (pow_pos matrixLinearDef_936 (p * k))
  calc _ = ‖f y‖ ^ 2 * matrixMatrixDef_4 D y ^ (p * k) * ε ^ (b * k) * C₀ ^ k := by ring
    _ ≤ ‖f y‖ ^ 2 * matrixMatrixDef_4 D y ^ (p * k) * (nu_2 M (τ y) * w) ^ (b * k) * C₀ ^ k := by gcongr
    _ = ‖f y‖ ^ 2 * matrixMatrixDef_4 D y ^ (p * k) * w ^ (b * k) * (nu_2 M (τ y) ^ (b * k) * C₀ ^ k) := by ring
    _ ≤ |C'| * (nu_2 M (τ y) ^ (b * k) * C₀ ^ k) := mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_486 (by rw [nu_2]; positivity)
    _ = |C'| * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ y)‖ ^ (4 * b * k) * (C₀ * ((τ y).map im).det ^ b) ^ k := by rw [nu_2]; ring
    _ = _ := by rw [← e y (val_lt_lem_18 m)]; ring⟩

end PureShimura.CoreArithmeticNs3740.U
