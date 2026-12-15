import Proofs.MatrixLinear.MatrixLinearNs2072MatrixLinearIff
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixIff70
import Proofs.MatrixLinear.CoreArithmeticNs3740DiffSumMem
import Proofs.CoreArithmetic.LArtinGalois720
import Proofs.MatrixLinear.CurveReductionPolynomialRingsNs1260
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.V
open Matrix PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CombinatoricsGraphNs1064.P PureShimura.MatrixLinearNs1676.MatrixLinearNs2072 MatrixLinearNs2372.CurveReduction
open W (artin_galois_iff_lem_86 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMatrixMatrixExistsPred24 MatrixLinearReductionNs IsMultiplicativeSpectrumPoint SchemesCurvesNs450 norm_integral_eq_of_measurable_lem CoreArithmeticNs4008 ConvexMeasureGenNs IsAnalyticNormLePred)
open CombinatoricsGraphNs1064 (IsAbsPropPred2 matrixMatrixDef_4 IsDiffAbsExistsPred CoreArithmeticNs1730)
variable {D : PolynomialRingsNs280} {Γ : Subgroup (matrixLinearDef_768 D.n)} {γ : matrixLinearDef_768 D.n} {l : CoreArithmeticNs1920 D.n ℚ} {x y z : IsPolynomialRingsEqPred490 D.n ℝ} {B T k k₀ Y : ℕ} {f g u : IsPolynomialRingsEqPred490 D.n ℝ → ℂ}

theorem core_arithmetic_iff_lem_556 : CoreArithmeticStepNs2 D Γ 1 k f ↔ f ∈ D.IsNormAbsExistsPred8 ∧ ∀ γ ∈ Γ, ∀ y ∈ D.X, f (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ k * f y := by
  simp only [CoreArithmeticStepNs2, CoreArithmeticNs3740.TensorLiouvilleNs16, matrix_linear_iff_lem_488, mul_one, one_mul, forall_const]; rfl
theorem polynomial_rings_eq_lem_90 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : IsMatrixLinearEqPred634 D.L D.y₀ γ := (((card_abs_eq_lem_4 D 3).1 γ).1 h).1
theorem core_arithmetic_eq_of_matrix_lem_184 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : D.MatrixLinearNs62 D (matrixMatrixDef_106 γ) := (card_abs_eq_lem_4 D 3).2 γ (polynomial_rings_eq_lem_90 h)
theorem matrix_eq_lem_1854 (γ : matrixLinearDef_768 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) : coreArithmeticDef_224 (matrixMatrixDef_106 γ) y = arithmeticAction γ y := congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem matrix_eq_lem_1324 (γ δ : matrixLinearDef_768 D.n) : matrixMatrixDef_106 (γ * δ) = matrixMatrixDef_106 γ * matrixMatrixDef_106 δ := matrix_eq_lem_940 γ δ
theorem matrix_linear_mem_lem_2120 (γ : matrixLinearDef_768 D.n) : matrixMatrixDef_106 γ * matrixMatrixDef_106 γ⁻¹ = 1 ∧ matrixMatrixDef_106 γ⁻¹ * matrixMatrixDef_106 γ = 1 := matrix_linear_eq_lem_8980 γ
theorem matrix_linear_eq_of_matrix_lem_776 {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (y : IsPolynomialRingsEqPred490 c ℝ) : coreArithmeticDef_224 (α * β) y = coreArithmeticDef_224 α (coreArithmeticDef_224 β y) :=
  (congrArg (· *ᵥ y) (matrix_eq_lem_2850 α β)).trans (mulVec_mulVec y _ _).symm
theorem core_arithmetic_eq_lem_5260 (cn : IsDiffAbsExistsPred) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (m : y ∈ D.X) (e : g (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ k * f y) :
    norm_integral_eq_of_measurable_lem D k g (arithmeticAction γ y) = norm_integral_eq_of_measurable_lem D k f y := by
  rw [norm_integral_eq_of_measurable_lem, norm_integral_eq_of_measurable_lem, e, ← (schemesCurvesDef_654 cn (polynomial_rings_eq_lem_90 h) m).2.2, mul_pow, pow_right_comm, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity),
    norm_mul, norm_pow]
  ring
theorem complex_analytic_eq_zero_of_mvpoly_poly_lem_12 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (D : PolynomialRingsNs280) : D.IsMvpolyPolyEqZeroPred22 D.X := (Set.sep_eq_self_iff_mem_true.2 fun _ _ => matrix_linear_mem_lem_2534 : D.submoduleAbsDef ⊤ D.y₀ = D.X) ▸
  (core_arithmetic_le_lem_6338 D ⊤ _ ⟨mvpoly_poly_coeff_le_lem_62, fun _ _ _ _ => trivial, fun _ _ => matrix_linear_mem_lem_2534⟩).2.2.2.2.2.2.2.1
theorem mvpoly_poly_tot_deg_exists_lem_18 (a : D.MatrixLinearNs62 D l) : CoreArithmeticNs1730 D (artin_galois_iff_lem_86 l) :=
  ⟨⟨(isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ (prod_exists_lem a).e), (prod_exists_lem a).h⟩, a.2.2.2⟩
theorem core_arithmetic_mem_lem_906 (e : l * l = 1) : artin_galois_iff_lem_86 l * artin_galois_iff_lem_86 l = 1 := (matrix_eq_lem_2850 l l).symm.trans ((congrArg artin_galois_iff_lem_86 e).trans matrix_iff_lem_70)
theorem core_arithmetic_eq_lem_16088 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (y v : IsPolynomialRingsEqPred490 D.n ℝ) : euclid_norm_eq_lem_8 D (arithmeticAction γ y) (arithmeticAction γ v) = euclid_norm_eq_lem_8 D y v := by
  rw [← matrix_eq_lem_1854, ← matrix_eq_lem_1854]; exact (prod_exists_lem (core_arithmetic_eq_of_matrix_lem_184 h)).euclid_norm_eq_lem_8 (m := D.mem) (m' := D.mem) y v
theorem core_arithmetic_mem_lem_396 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (y x : IsPolynomialRingsEqPred490 D.n ℝ) : derivDef_10 D (arithmeticAction γ y) (arithmeticAction γ x) = derivDef_10 D y x := by
  rw [derivDef_10, derivDef_10, ← core_arithmetic_eq_lem_16088 h y]; exact congrArg _ (mulVec_sub _ _ _).symm
theorem core_arithmetic_ne_zero_lem_298 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (m : MatrixLinearReductionNs D B y) : MatrixLinearReductionNs D B (arithmeticAction γ y) := by
  simpa only [one_pow, mul_one, matrix_eq_lem_1854] using
    matrix_linear_prop_lem_1406 (core_arithmetic_eq_of_matrix_lem_184 h) ((congrArg (IsMatrixMatrixExistsPred24 1) (inv_eq_right_inv (matrix_linear_mem_lem_2120 γ).1)).mpr (mvpoly_poly_mem_lem_126 γ⁻¹.1)) m
theorem core_arithmetic_eq_lem_17742 {l' : CoreArithmeticNs1920 D.n ℚ} (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (e : matrixMatrixDef_106 γ * l = l' * matrixMatrixDef_106 γ) (m : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) : arithmeticAction γ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l') :=
  ⟨polynomial_rings_mem_lem_578 (polynomial_rings_eq_lem_90 h) m.1, by
    change coreArithmeticDef_224 _ _ = _
    rw [← matrix_eq_lem_1854, ← matrix_linear_eq_of_matrix_lem_776, ← e, matrix_linear_eq_of_matrix_lem_776, show coreArithmeticDef_224 l y = y from m.2]⟩
theorem core_arithmetic_eq_lem_25562 {l' : CoreArithmeticNs1920 D.n ℚ} (e : l' * matrixMatrixDef_106 γ = matrixMatrixDef_106 γ * l) : matrixMatrixDef_106 γ⁻¹ * l' = l * matrixMatrixDef_106 γ⁻¹ := by
  rw [← mul_one l', ← (matrix_linear_mem_lem_2120 γ).1, ← mul_assoc l', e, ← mul_assoc, ← mul_assoc, (matrix_linear_mem_lem_2120 γ).2, one_mul]
theorem polynomial_rings_prop_lem_952 (D : PolynomialRingsNs280) : ConvexMeasureCellNs8 D (D.core_arithmetic_eq_of_matrix_lem_476 3) 1 := ⟨le_rfl, by simp, by simp⟩
theorem core_arithmetic_le_lem_4568 {r : ℝ} (m : y ∈ D.X) : ConvexMeasureGenNs D r y y := ⟨m, by simpa using sq_nonneg r⟩
theorem matrix_linear_subset_lem_88 (h : ConvexMeasureGenNs D (1 / B) x y) (MatrixLinearNs2180 : 0 < T) (le : T ≤ B) : ConvexMeasureGenNs D (1 / T) x y := ⟨h.1, h.2.trans (by gcongr)⟩
theorem matrix_linear_exists_lem_464 (h : ConvexMeasureGenNs D (1 / B) x y) : 1 + √(derivDef_10 D y x) ≤ 2 := by
  have : √(derivDef_10 D y x) ≤ 1 := Real.sqrt_le_one.2 (h.2.trans (pow_le_one₀ (by positivity) (by simpa using Nat.cast_inv_le_one B)))
  linarith
theorem core_arithmetic_le_lem_1442 (h : CoreArithmeticStepNs2 D Γ l k f) (c : ℂ) : CoreArithmeticStepNs2 D Γ l k (c • f) := ⟨matrix_linear_prop_lem_1760 h.1 c, fun γ m e y p => by
  rw [Pi.smul_apply, Pi.smul_apply, h.2 γ m e y p, smul_eq_mul, smul_eq_mul, mul_left_comm]⟩
theorem artin_galois_mem_lem_518 (L : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 3) (hu : CoreArithmeticStepNs2 D (D.core_arithmetic_eq_of_matrix_lem_476 3) 1 k₀ u) (h : CoreArithmeticStepNs2 D Γ l k f) : CoreArithmeticStepNs2 D Γ l (k₀ + k) (u * f) :=
  ⟨matrix_linear_prop_lem_1702 (matrix_linear_eq_lem_9966 hu.1 l) h.1, fun γ m e y p => by
    rw [Pi.mul_apply, Pi.mul_apply, h.2 γ m e y p, matrix_linear_eq_lem_7204 hu (L m) p.1]; ring⟩
theorem exp_le_lem_404 {C : ℝ} (C0 : 0 < C) (y : IsPolynomialRingsEqPred490 D.n ℝ) : norm_integral_eq_of_measurable_lem D k (((C⁻¹ : ℝ) : ℂ) • f) y = norm_integral_eq_of_measurable_lem D k f y / C := by
  rw [norm_eq_lem_242, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
theorem det_eq_lem_278 : Real.exp (-((1 : ℕ) : ℝ)) ≤ 1 / 2 := (exp_le_lem_252 1).trans (by norm_num)
theorem core_arithmetic_exists_lem_14 {C : ℝ} {S : Set (IsPolynomialRingsEqPred490 D.n ℝ)} (h : IsLUB (norm_integral_eq_of_measurable_lem D k f '' S) C) (C0 : 0 < C) :
    (∀ y ∈ S, norm_integral_eq_of_measurable_lem D k (((C⁻¹ : ℝ) : ℂ) • f) y ≤ 1) ∧ ∃ y ∈ S, 1 / 2 < norm_integral_eq_of_measurable_lem D k (((C⁻¹ : ℝ) : ℂ) • f) y := by
  obtain ⟨_, ⟨y, m, rfl⟩, p⟩ := (lt_isLUB_iff h).1 (half_lt_self C0)
  simp only [exp_le_lem_404 C0]
  exact ⟨fun y m => (div_le_one C0).2 (h.1 ⟨y, m, rfl⟩), y, m, (lt_div_iff₀ C0).2 (by linarith)⟩

theorem coe (nm : CoreArithmeticNs938) (m : z ∈ D.X) (M : CoreArithmeticNs1920 D.n ℝ) : ∃ A : ℕ, ∀ w, ‖M *ᵥ w‖ ≤ A + euclid_norm_eq_lem_8 D z w := by
  obtain ⟨c, -, h⟩ := nm D.n
  obtain ⟨A, hA⟩ := exists_nat_ge (∑ i, euclid_norm_eq_lem_8 D z ((M * (matrix_linear_mem_lem_2370 D.L ℝ)⁻¹) i))
  refine ⟨A, fun w => (pi_norm_le_iff_of_nonneg (add_nonneg A.cast_nonneg (matrix_linear_le_lem_2120 m w))).2 fun i => ?_⟩
  have p := ((h D le_rfl z m z m).2.2.2.2.2.2.2 ((M * (matrix_linear_mem_lem_2370 D.L ℝ)⁻¹) i) w).2
  have e : (M * (matrix_linear_mem_lem_2370 D.L ℝ)⁻¹) i ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ w = (M *ᵥ w) i := by
    change ((M * (matrix_linear_mem_lem_2370 D.L ℝ)⁻¹) *ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ w) i = _
    rw [mulVec_mulVec, mul_assoc, nonsing_inv_mul _ (det_ne_zero_lem_14 (R := ℝ) D.mem).isUnit, mul_one]
  have q := (Finset.single_le_sum (f := fun i => euclid_norm_eq_lem_8 D z ((M * (matrix_linear_mem_lem_2370 D.L ℝ)⁻¹) i)) (fun i _ => matrix_linear_le_lem_2120 m _) (Finset.mem_univ i)).trans hA
  have a := matrix_linear_le_lem_2120 m ((M * (matrix_linear_mem_lem_2370 D.L ℝ)⁻¹) i)
  have b := matrix_linear_le_lem_2120 m w
  rw [e] at p
  refine abs_le_of_sq_le_sq (p.trans ?_) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right q b, sq_nonneg (A : ℝ), sq_nonneg (euclid_norm_eq_lem_8 D z w), mul_nonneg (a.trans q) b]
theorem core_arithmetic_eq_lem_25148 (cn : IsDiffAbsExistsPred) (tensorKronecker : ArtinGaloisStruct496) (nm : CoreArithmeticNs938) (core_arithmetic_eq_lem_10090 : IsMatrixLinearExistsPred208) (card_le_of_mvpoly_poly_lem_20 : TensorLiouvilleNs22) (s : IsPolynomialRingsNeZeroPred D) (L : ConvexMeasureCellNs8 D Γ Y) (i : D.MatrixLinearNs62 D l) (d : IsMatrixMatrixExistsPred24 B l)
    (h : CoreArithmeticStepNs2 D Γ l k f) : ∃ j : ℕ, ∀ Z : ℕ, ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), MatrixLinearReductionNs D Z y → norm_integral_eq_of_measurable_lem D k f y ≤ ((Z + 2) ^ j : ℕ) := by
  obtain ⟨⟨c₁, h1⟩, ⟨c₂, h2⟩, c, -, h3⟩ := core_arithmetic_eq_lem_10090 D.n, card_le_of_mvpoly_poly_lem_20 D.n, nm D.n
  obtain ⟨X, hX⟩ : ∃ X : ℕ, |(matrix_linear_mem_lem_2370 D.L ℤ).det| ≤ X := ⟨_, (Int.natCast_natAbs _).ge⟩
  obtain ⟨S, -, hS⟩ := h2 D X le_rfl s hX Γ Y (B + (X + B + 2) ^ c₁) L
  have : ∀ p : CoreArithmeticNs1920 D.n ℚ × IsPolynomialRingsEqPred490 D.n ℝ, ∃ A : ℕ, p.2 ∈ D.X → ∀ γ ∈ Γ, p.1 * matrixMatrixDef_106 γ = matrixMatrixDef_106 γ * l → ∃ δ ∈ Γ, matrixMatrixDef_106 δ * l = l * matrixMatrixDef_106 δ ∧
      ∀ y, ‖arithmeticAction δ y‖ ≤ A + euclid_norm_eq_lem_8 D p.2 (arithmeticAction γ y) := fun p => by
    by_cases e : p.2 ∈ D.X ∧ ∃ γ ∈ Γ, p.1 * matrixMatrixDef_106 γ = matrixMatrixDef_106 γ * l
    · obtain ⟨m, γ₀, matrixLinearDef_936, e0⟩ := e
      obtain ⟨A, hA⟩ := coe nm m (γ₀⁻¹.1.map (Int.cast : ℤ → ℝ))
      exact ⟨A, fun _ γ g e => ⟨γ₀⁻¹ * γ, Γ.mul_mem (Γ.inv_mem matrixLinearDef_936) g, by
        rw [matrix_eq_lem_1324, mul_assoc, ← e, ← mul_assoc, core_arithmetic_eq_lem_25562 e0, mul_assoc], fun y => by rw [CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950]; exact hA _⟩⟩
    · exact ⟨0, fun m γ g e' => (e ⟨m, γ, g, e'⟩).elim⟩
  choose A hA using this
  obtain ⟨-, C, j, hC⟩ := h.1
  obtain ⟨C', hC'⟩ := exists_nat_ge C
  obtain ⟨a, ha⟩ : PolynomialRingsNs1260 fun W => C' * (1 + (S.sum A + 2 ^ c * ((1 + (X + B + W) ^ c₁) ^ c * c))) ^ j := by
    repeat first | exact PolynomialRingsNs1260.const _ | exact PolynomialRingsNs1260.polynomial_rings_eq_lem_6 | apply PolynomialRingsNs1260.add | apply PolynomialRingsNs1260.mul | apply PolynomialRingsNs1260.pow
  refine ⟨a, fun Z y m t => le_trans ?_ (Nat.cast_le.2 (ha (Z + 2) (by omega)))⟩
  obtain ⟨y₁, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := h1 D X le_rfl s hX B l y i d m
  obtain ⟨γ, g, p, p1, p2, -, core_arithmetic_ne_zero_lem_70⟩ := hS l y₁ i (matrix_linear_eq_lem_4126 d (by omega)) core_arithmetic_le_lem_1694.2 (matrix_linear_le_lem_1340 y2 (by omega))
  obtain ⟨δ, g', e, b⟩ := hA p core_arithmetic_ne_zero_lem_70.1 γ g p2
  obtain ⟨-, -, -, -, _, _, G, -⟩ := cn D
  have m' := core_arithmetic_eq_lem_17742 (L.1 g') e m
  have n1 := (h3 D le_rfl _ core_arithmetic_ne_zero_lem_70.1 _ (polynomial_rings_mem_lem_578 (polynomial_rings_eq_lem_90 (L.1 g)) core_arithmetic_le_lem_1694.1)).2.2.2.1 (arithmeticAction γ y)
  obtain ⟨-, -, -, polynomial_rings_not_lem_24, -, -, convexMeasureDef_106, -⟩ := h3 D le_rfl _ core_arithmetic_le_lem_1694.1 _ m.1
  have polynomial_rings_le_lem_1608 : √(derivDef_10 D y y₁) ≤ (X + B + (Z + 2) : ℝ) ^ c₁ := by
    rw [((tensorKronecker D y m.1).2.2.1 y₁ core_arithmetic_le_lem_1694.1).2.2.1, ← add_assoc]
    have : (1 : ℝ) ≤ (X + B + Z + 2) ^ c₁ := one_le_pow₀ (by norm_cast; omega)
    exact Real.sqrt_le_iff.2 ⟨by positivity, (h_val_hyp_172 Z t).trans (by nlinarith)⟩
  have polynomial_rings_le_lem_1756 : (A p : ℝ) ≤ ∑ q ∈ S, (A q : ℝ) := Finset.single_le_sum (f := fun q => (A q : ℝ)) (fun _ _ => Nat.cast_nonneg _) p1
  rw [core_arithmetic_eq_lem_16088 (L.1 g)] at n1
  rw [← core_arithmetic_eq_lem_5260 cn (L.1 g') m.1 (h.2 δ g' e y m)]
  refine (mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.2 (pow_le_one₀ (G _ m'.1).1.le (G _ m'.1).2.1))).trans
    ((hC _ m').trans ?_)
  push_cast
  exact mul_le_mul hC' (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ((b y).trans (add_le_add polynomial_rings_le_lem_1756 (n1.trans (mul_le_mul
    (pow_le_pow_left₀ (by positivity) (matrix_linear_exists_lem_464 core_arithmetic_ne_zero_lem_70) _) ((polynomial_rings_not_lem_24 y).trans (mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl polynomial_rings_le_lem_1608) _)
      convexMeasureDef_106 (matrix_linear_le_lem_2120 m.1 y) (by positivity))) (matrix_linear_le_lem_2120 core_arithmetic_le_lem_1694.1 y) (by positivity)))))) _) (by positivity) C'.cast_nonneg
theorem IsMvpolyPolyCardExistsPred10 (cn : IsDiffAbsExistsPred) (tensorKronecker : ArtinGaloisStruct496) (nm : CoreArithmeticNs938) (core_arithmetic_eq_lem_10090 : IsMatrixLinearExistsPred208) (card_le_of_mvpoly_poly_lem_20 : TensorLiouvilleNs22) (dec : IsMatrixExistsPred16) (s : IsPolynomialRingsNeZeroPred D) (L : ConvexMeasureCellNs8 D Γ Y) (i : D.MatrixLinearNs62 D l)
    (d : IsMatrixMatrixExistsPred24 B l) (h : CoreArithmeticStepNs2 D Γ l k f) (linear_recurrence_eq_lem_476 : 0 < k₀) (hu : CoreArithmeticStepNs2 D (D.core_arithmetic_eq_of_matrix_lem_476 3) 1 k₀ u) (b : ∀ y ∈ D.X, norm_integral_eq_of_measurable_lem D k₀ u y ≤ 1) :
    ∃ C, ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), norm_integral_eq_of_measurable_lem D (k₀ + k) (u * f) y ≤ C := by
  obtain ⟨⟨j, hj⟩, c, hc⟩ := core_arithmetic_eq_lem_25148 cn tensorKronecker nm core_arithmetic_eq_lem_10090 card_le_of_mvpoly_poly_lem_20 s L i d h, dec D.n
  obtain ⟨X, hX⟩ : ∃ X : ℕ, |(matrix_linear_mem_lem_2370 D.L ℤ).det| ≤ X := ⟨_, (Int.natCast_natAbs _).ge⟩
  obtain ⟨a, ha⟩ : PolynomialRingsNs1260 fun W => ((X + 1 + 1 + k₀ + W) ^ c + 2) ^ j := by
    repeat first | exact PolynomialRingsNs1260.const _ | exact PolynomialRingsNs1260.polynomial_rings_eq_lem_6 | apply PolynomialRingsNs1260.add | apply PolynomialRingsNs1260.mul | apply PolynomialRingsNs1260.pow
  refine ⟨a.factorial * Real.exp 3, fun y m => ?_⟩
  have p := fun κ => hc D X le_rfl s hX _ 1 1 1 k₀ κ u (polynomial_rings_prop_lem_952 D) (matrix_eq_lem_1518 D) (mul_one 1) matrix_exp_le_lem linear_recurrence_eq_lem_476 hu (fun y m => b y m.1) y
    (matrix_linear_iff_lem_488.2 m.1)
  have q : ∀ κ : ℕ, MatrixLinearReductionNs D ((X + 1 + 1 + k₀ + κ + 2) ^ c) y → norm_integral_eq_of_measurable_lem D k₀ u y ≤ Real.exp (1 - κ) →
      norm_integral_eq_of_measurable_lem D k₀ u y * norm_integral_eq_of_measurable_lem D k f y ≤ a.factorial * Real.exp 3 := fun κ t e => by
    have r := (hj _ y m t).trans (Nat.cast_le.2 (ha (κ + 2) (by omega)))
    have r' := (div_le_iff₀' (by positivity)).1 (Real.pow_div_factorial_le_exp (κ + 2 : ℝ) (by positivity) a)
    push_cast at r
    refine (mul_le_mul e (r.trans r') (matrix_linear_eq_zero_lem_1386 _ _ _ _) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  rw [matrix_linear_eq_lem_5634]
  by_cases e : ∃ κ : ℕ, MatrixLinearReductionNs D ((X + 1 + 1 + k₀ + κ + 2) ^ c) y
  · obtain ⟨κ, t⟩ := e
    induction κ with
    | zero => exact q 0 t ((b y m.1).trans (Real.one_le_exp (by simp)))
    | succ κ ih => exact (em _).elim ih fun n => q _ t ((p κ n).trans_eq (by congr 1; push_cast; ring))
  · have : norm_integral_eq_of_measurable_lem D k₀ u y ≤ 0 := ge_of_tendsto' (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
      fun κ => p κ fun t => e ⟨κ, t⟩
    exact (mul_nonpos_of_nonpos_of_nonneg this (matrix_linear_eq_zero_lem_1386 _ _ _ _)).trans (by positivity)

theorem IsCoreArithmeticExistsPred22 {ι : Type} [Fintype ι] (A : ι → ι → ℂ) {δ : ℝ} (h : ∀ p, 2 * δ ≤ ‖A p p‖) :
    ∃ a : ι → Fin (Fintype.card ι + 1), ∀ p, δ ≤ ‖∑ q, ((a q : ℕ) : ℂ) * A q p‖ := by
  classical
  by_contra! H
  choose p hp using H
  have := Fintype.card_le_of_injective (fun x : (ι → Fin (Fintype.card ι + 1)) × Fin (Fintype.card ι + 1) =>
      (Function.update x.1 (p x.1) x.2, p x.1)) (by
    rintro ⟨a, m⟩ ⟨a', m'⟩ e
    obtain ⟨e2, e1⟩ := Prod.ext_iff.1 e
    dsimp only at e1 e2
    have h1 := hp a
    have h2 := hp a'
    rw [e1] at e2 h1
    generalize p a' = q at *
    have o : ∀ r, r ≠ q → a r = a' r := fun r n => by simpa [Function.update_of_ne n] using congrFun e2 r
    refine Prod.ext (funext fun r => (em (r = q)).elim (fun e => e ▸ ?_) (o r)) (by simpa using congrFun e2 q)
    by_contra n
    have d : ∑ r, ((a r : ℕ) : ℂ) * A r q - ∑ r, ((a' r : ℕ) : ℂ) * A r q = (((a q : ℕ) - (a' q : ℕ) : ℤ) : ℂ) * A q q := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single q (fun r _ n => by rw [o r n, sub_self]) (by simp)]
      push_cast; ring
    have g := norm_sub_le (∑ r, ((a r : ℕ) : ℂ) * A r q) (∑ r, ((a' r : ℕ) : ℂ) * A r q)
    have w : (1 : ℝ) ≤ |(((a q : ℕ) - (a' q : ℕ) : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (show ((a q : ℕ) - (a' q : ℕ) : ℤ) ≠ 0 from fun z => n (Fin.ext (by dsimp only; omega)))
    rw [d, norm_mul, Complex.norm_intCast] at g
    nlinarith [h q, norm_nonneg (A q q)])
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin] at this
  have := Nat.le_of_mul_le_mul_left this Fintype.card_pos
  omega
theorem witt_subspace_eq_of_matrix_zmod_lem (y : IsPolynomialRingsEqPred490 D.n ℝ) : ‖f y * (√(matrixMatrixDef_4 D y ^ k) : ℝ)‖ = norm_integral_eq_of_measurable_lem D k f y := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_integral_eq_of_measurable_lem]
def IsCompactNcardNormExistsPred : Prop := ComplexAnalyticNs36 fun c D X => ∀ (Z k : ℕ) (s : Finset (IsPolynomialRingsEqPred490 D.n ℝ)), (∀ y ∈ s, MatrixLinearReductionNs D Z y) → (X + Z + 2) ^ c ≤ k → ∃ u,
  CoreArithmeticStepNs2 D (D.core_arithmetic_eq_of_matrix_lem_476 3) 1 k u ∧ (∀ x ∈ D.X, norm_integral_eq_of_measurable_lem D k u x ≤ 1) ∧ ∀ y ∈ s, 1 ≤ ((s.card + 2) ^ c : ℕ) * norm_integral_eq_of_measurable_lem D k u y
theorem core_arithmetic_eq_lem_23790 (core_arithmetic_ne_zero_lem_632 : MatrixLinearSpanNs2) : IsCompactNcardNormExistsPred := fun n => by
  obtain ⟨c, hc⟩ := core_arithmetic_ne_zero_lem_632 n
  obtain ⟨a, ha⟩ : PolynomialRingsNs1260 fun W => 4 * (W * (W * c) + 1) := by
    repeat first | exact PolynomialRingsNs1260.const _ | exact PolynomialRingsNs1260.polynomial_rings_eq_lem_6 | apply PolynomialRingsNs1260.add | apply PolynomialRingsNs1260.mul | apply PolynomialRingsNs1260.pow
  refine ⟨c + a + 1, fun D X hn s hX Z k S hS hk => ?_⟩
  have linear_recurrence_eq_lem_500 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ X + Z + 2 by omega).trans ((Nat.le_self_pow (by omega) _).trans hk)
  have : ∀ y : S, ∃ u, CoreArithmeticStepNs2 D (D.core_arithmetic_eq_of_matrix_lem_476 3) 1 k u ∧ (∀ x ∈ D.X, norm_integral_eq_of_measurable_lem D k u x ≤ c) ∧ 2 * (1 / 4) ≤ norm_integral_eq_of_measurable_lem D k u y := fun y => by
    obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := hc D X hn s hX Z k y 1 0 (hS _ y.2) ((Nat.pow_le_pow_right (by omega) (by omega)).trans hk)
      norm_one.le fun v => by simp
    refine ⟨u, core_arithmetic_iff_lem_556.2 u1, core_arithmetic_eq_lem_20322, ?_⟩
    have p := wittMvpolyPolyDef_84 y (core_arithmetic_le_lem_4568 (hS _ y.2).1)
    have q := norm_sub_norm_le 1 (u y * D.detDef_26 (CombinatoricsGraphNs1064.tensorKronecker D y) y ^ k / (√(matrixMatrixDef_4 D y ^ k) : ℝ))
    have r : (1 : ℝ) / k ^ 3 ≤ 1 / 2 ^ 3 := by gcongr
    rw [_root_.zero_apply, sub_zero, norm_sub_rev] at p
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_div_assoc, norm_one,
      show ‖D.detDef_26 (CombinatoricsGraphNs1064.tensorKronecker D y) y‖ = matrixMatrixDef_4 D y from rfl, Real.div_sqrt] at q
    unfold norm_integral_eq_of_measurable_lem
    linarith
  choose u u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 using this
  obtain ⟨b, hb⟩ := IsCoreArithmeticExistsPred22 (fun q p : S => u q p * (√(matrixMatrixDef_4 D p ^ k) : ℝ)) fun p => (wittMvpolyPolyDef_84 p).trans_eq (witt_subspace_eq_of_matrix_zmod_lem _).symm
  have e : ∀ x, norm_integral_eq_of_measurable_lem D k (∑ q, ((b q : ℕ) : ℂ) • u q) x = ‖∑ q, ((b q : ℕ) : ℂ) * (u q x * (√(matrixMatrixDef_4 D x ^ k) : ℝ))‖ := fun x => by
    rw [← witt_subspace_eq_of_matrix_zmod_lem, Finset.sum_apply, Finset.sum_mul]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  have C0 : (0 : ℝ) < S.card * (S.card * c) + 1 := by positivity
  refine ⟨_, core_arithmetic_le_lem_1442 (Finset.sum_induction (fun q => ((b q : ℕ) : ℂ) • u q) (CoreArithmeticStepNs2 D (D.core_arithmetic_eq_of_matrix_lem_476 3) 1 k) (fun _ _ => matrix_linear_prop_lem_600)
    matrix_linear_le_lem_686 (s := Finset.univ) fun q _ => core_arithmetic_le_lem_1442 (u1 q) _) (((S.card * (S.card * c) + 1 : ℝ)⁻¹ : ℝ) : ℂ),
    fun x m => ?_, fun y m => ?_⟩
  · rw [exp_le_lem_404 C0, div_le_one C0, e]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (S.card * c : ℝ) fun q _ => ?_).trans (by simp))
    rw [norm_mul, witt_subspace_eq_of_matrix_zmod_lem, Complex.norm_natCast]
    exact mul_le_mul (Nat.cast_le.2 (by simpa using (b q).is_le)) (core_arithmetic_eq_lem_20322 q x m) (matrix_linear_eq_zero_lem_1386 _ _ _ _) (Nat.cast_nonneg _)
  · rw [exp_le_lem_404 C0, ← mul_div_assoc, one_le_div C0, e]
    have p : 4 * (S.card * (S.card * c) + 1) ≤ (S.card + 2) ^ (c + a + 1) :=
      le_trans (by dsimp only; gcongr <;> omega) ((ha (S.card + 2) (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    refine le_trans ?_ (mul_le_mul (Nat.cast_le.2 p) (hb ⟨y, m⟩) (by norm_num) (Nat.cast_nonneg _))
    push_cast
    linarith
theorem artin_galois_exists_lem_382 {c : ℝ} (h : 1 ≤ c * norm_integral_eq_of_measurable_lem D k f y) : f y ≠ 0 := fun e => by
  rw [norm_integral_eq_of_measurable_lem, e, norm_zero, zero_mul, mul_zero] at h; linarith
def IsCoreArithmeticExistsPred504 : Prop := ComplexAnalyticNs36 fun c D X => ∀ Γ Y k v, ConvexMeasureCellNs8 D Γ Y → ArtinGaloisMemNs D Γ k v → ∃ y, MatrixLinearReductionNs D ((X + Y + k + 2) ^ c) y ∧ ∀ x x',
  ConvexMeasureGenNs D (1 / ((X + Y + k + 2) ^ c : ℕ)) x y → ConvexMeasureGenNs D (1 / ((X + Y + k + 2) ^ c : ℕ)) x' x → v x' ≠ 0
theorem core_arithmetic_eq_lem_25254 (cn : IsDiffAbsExistsPred) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (tensorKronecker : ArtinGaloisStruct496) (nm : CoreArithmeticNs938) (core_arithmetic_eq_lem_10090 : IsMatrixLinearExistsPred208) (card_le_of_mvpoly_poly_lem_20 : TensorLiouvilleNs22) (dec : IsMatrixExistsPred16) (IsSumZmodLePred8 : IsAnalyticNormLePred) (core_arithmetic_ne_zero_lem_632 : MatrixLinearSpanNs2) : IsCoreArithmeticExistsPred504 := fun n => by
  obtain ⟨⟨c₁, h1⟩, ⟨c₂, h2⟩, ⟨c₃, h3⟩, c₄, h4⟩ := core_arithmetic_eq_lem_10090 n, core_arithmetic_eq_lem_23790 core_arithmetic_ne_zero_lem_632 n, dec n, IsSumZmodLePred8 n
  obtain ⟨c, hc⟩ : PolynomialRingsNs1260 fun W => (W + 2 + (W + (W + 1) ^ c₁) ^ c₂) ^ c₃ + 4 * (c₄ * ((W + (W + 1) ^ c₁) ^ c₂ + W)) := by
    repeat first | exact PolynomialRingsNs1260.const _ | exact PolynomialRingsNs1260.polynomial_rings_eq_lem_6 | apply PolynomialRingsNs1260.add | apply PolynomialRingsNs1260.mul | apply PolynomialRingsNs1260.pow
  refine ⟨c, fun D X hn s hX Γ Y k v L ⟨v1, y, m, v2⟩ => ?_⟩
  obtain ⟨y₁, -, t, -⟩ := h1 D X hn s hX 1 1 _ (matrix_eq_lem_1518 D) matrix_exp_le_lem (matrix_linear_iff_lem_488.2 mvpoly_poly_coeff_le_lem_62)
  have hT := hc (X + Y + k + 2) (by omega)
  obtain ⟨k₀, e⟩ : ∃ k₀, k₀ = (X + Y + k + 2 + (X + Y + k + 2 + 1) ^ c₁) ^ c₂ := ⟨_, rfl⟩
  have p := Nat.pow_le_pow_left (show X + 1 + 2 ≤ X + Y + k + 2 + 1 by omega) c₁
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := h2 D X hn s hX _ k₀ {y₁} (by simpa using t) ((Nat.pow_le_pow_left (by omega) _).trans e.ge)
  have linear_recurrence_eq_lem_476 : 0 < k₀ := by rw [e]; positivity
  have MatrixLinearNs2180 : 0 < (X + Y + k + 2) ^ c := by positivity
  simp only [← e] at hT
  generalize (X + Y + k + 2) ^ c = T at *
  obtain ⟨C, hC⟩ := IsMvpolyPolyCardExistsPred10 cn tensorKronecker nm core_arithmetic_eq_lem_10090 card_le_of_mvpoly_poly_lem_20 dec s L (matrix_eq_lem_1518 D) matrix_exp_le_lem v1 linear_recurrence_eq_lem_476 u1 core_arithmetic_eq_lem_20322
  obtain ⟨C, hC⟩ := Real.exists_isLUB ((Set.nonempty_of_mem (matrix_linear_iff_lem_488.2 m)).image (norm_integral_eq_of_measurable_lem D (k₀ + k) (u * v)))
    ⟨C, Set.forall_mem_image.2 hC⟩
  obtain ⟨-, -, -, -, _, _, G, -⟩ := cn D
  have C0 : 0 < C := lt_of_not_ge fun n => (complex_analytic_eq_zero_of_mvpoly_poly_lem_12 core_arithmetic_le_lem_6338 D u v u1.1.1 v1.1.1 fun x q => norm_le_zero_iff.1 (nonpos_of_mul_nonpos_left
    ((hC.1 ⟨x, matrix_linear_iff_lem_488.2 q, rfl⟩).trans n) (Real.sqrt_pos.2 (pow_pos (G x q).1 _)))).elim
      (fun z => artin_galois_exists_lem_382 (wittMvpolyPolyDef_84 _ (Finset.mem_singleton_self _)) (z _ t.1)) fun z => v2 (z y m)
  obtain ⟨g1, z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := core_arithmetic_exists_lem_14 hC C0
  have g := core_arithmetic_le_lem_1442 (artin_galois_mem_lem_518 L.1 u1 v1) ((C⁻¹ : ℝ) : ℂ)
  have mvpolyPolyDef_720 := of_not_not fun n => ((h3 D X hn s hX Γ Y 1 1 _ 1 _ L (matrix_eq_lem_1518 D) (mul_one 1) matrix_exp_le_lem (by omega) g g1 z matrix_linear_mem_lem_1776
    n).trans det_eq_lem_278).not_gt matrix_linear_ne_zero_lem_38
  refine ⟨z, matrix_linear_le_lem_1340 mvpolyPolyDef_720 ((Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_right _ _).trans hT)), fun x x' a b o => ?_⟩
  have w := fun x y a (b : y ∈ D.X) => abs_le.1 (h4 D hn _ _ _ (1 / T) (mvpoly_poly_tot_deg_exists_lem_18 (matrix_eq_lem_1518 D)) (core_arithmetic_mem_lem_906 (mul_one 1)) g.1.1 (by omega)
    (by positivity) g1 x (matrix_linear_iff_lem_488.2 (And.left a)) y (matrix_linear_iff_lem_488.2 b) a)
  have r : (c₄ : ℝ) * (k₀ + k : ℕ) * (1 / T) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
    exact_mod_cast le_trans (by gcongr; omega) ((Nat.le_add_left _ _).trans hT)
  have o' : norm_integral_eq_of_measurable_lem D (k₀ + k) (((C⁻¹ : ℝ) : ℂ) • (u * v)) x' = 0 := by simp [norm_integral_eq_of_measurable_lem, o]
  linarith [(w x z a matrix_linear_mem_lem_1776.1).1, (w x' x b a.1).1]
theorem core_arithmetic_eq_lem_24946 (submoduleDef_184 : IsCoreArithmeticExistsPred504) (combinatoricsGraphDef_234 : IsMatrixLinearExistsPred504) : IsMatrixLinearEqZeroPred4 := fun n => by
  obtain ⟨⟨c₁, h1⟩, c₂, h2⟩ := submoduleDef_184 n, combinatoricsGraphDef_234 n
  obtain ⟨c, hc⟩ : PolynomialRingsNs1260 fun W => (W + W ^ c₁) ^ c₂ := by
    repeat first | exact PolynomialRingsNs1260.const _ | exact PolynomialRingsNs1260.polynomial_rings_eq_lem_6 | apply PolynomialRingsNs1260.add | apply PolynomialRingsNs1260.mul | apply PolynomialRingsNs1260.pow
  refine ⟨c, fun D X hn s hX Γ Y k f L h z y m => of_not_not fun o => ?_⟩
  obtain ⟨x, t, p⟩ := h1 D X hn s hX Γ Y k f L ⟨h, y, m, o⟩
  obtain ⟨x', witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, -⟩ := h2 D X hn s hX _ (fun _ => 1) x (by positivity) (fun _ => ⟨matrix_eq_lem_1518 D,
    matrix_linear_eq_lem_4126 matrix_exp_le_lem (Nat.one_le_pow _ _ (by omega)), (matrix_linear_iff_lem_488.2 t.1).2⟩) t
  exact p x x' (core_arithmetic_le_lem_4568 t.1) core_arithmetic_exists_lem_182 (z _ (abelian_heights_le_lem_1046 witt_subspace_eq_lem_336 ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))))
def IsMvpolyPolyExistsPred150 : Prop := IsSubmodulePropPred4 fun c D X y₀ _ => ∀ (T : ℕ) y, 0 < T → MatrixLinearReductionNs D T y → ∃ α, MatrixLinearNs974 D ((X + T + 2) ^ c) α ∧ ConvexMeasureGenNs D (1 / T) (coreArithmeticDef_224 α y₀) y
theorem sum_ne_zero_of_abs_lem (gp : IsPolynomialRingsIffPred) (nm : CoreArithmeticNs938) (bij_dvd_lem : IsBijExistsPred2) : IsMvpolyPolyExistsPred150 := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, _, -, h1⟩, c₂, c0, h2⟩ := bij_dvd_lem D₀ y₀ t₀ C n, nm n
  obtain ⟨c, hc⟩ : PolynomialRingsNs1260 fun W => (W + c₂ * W ^ 2) ^ c₁ := by
    repeat first | exact PolynomialRingsNs1260.const _ | exact PolynomialRingsNs1260.polynomial_rings_eq_lem_6 | apply PolynomialRingsNs1260.add | apply PolynomialRingsNs1260.mul | apply PolynomialRingsNs1260.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E T y MatrixLinearNs2180 mvpolyPolyDef_720 => ?_⟩
  have m := b.2.2.2.1 _ C.matrix_linear_eq_lem_14106.2.2.2
  obtain ⟨v, -, e, -⟩ := ((gp D).2.2.2.2 _ m).2.2.1 y mvpolyPolyDef_720.1
  obtain ⟨α, a, p⟩ := h1 D ι X t s hn b E (c₂ * T ^ 2) _ ((gp D).2.1 v) (e ▸ matrix_linear_le_lem_1340 mvpolyPolyDef_720 (by nlinarith))
  have q := (p _).trans (h2 D hn _ m _ m).2.2.2.2.2.2.1
  have r := Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (show T ≤ X + T + 2 by omega) 2)
  rw [sub_mulVec, ← e] at q
  refine ⟨α, ⟨a.1, a.2.1, matrix_linear_eq_lem_4126 a.2.2 ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))⟩, a.1.2.2.2 _ m, ?_⟩
  rw [_root_.one_div_pow, le_div_iff₀' (by positivity)]
  push_cast at q
  exact le_of_mul_le_mul_left (((mul_assoc _ _ _).symm.trans_le q).trans_eq (mul_one _).symm) (Nat.cast_pos.2 c0)
theorem core_arithmetic_eq_lem_9110 (submoduleDef_184 : IsCoreArithmeticExistsPred504) (norm_sum_eq_lem_28 : IsMvpolyPolyExistsPred150) : IdealSubmodulePrimeStruct2 := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, h1⟩, c₂, _, -, h2⟩ := submoduleDef_184 n, norm_sum_eq_lem_28 D₀ y₀ t₀ C n
  obtain ⟨c, hc⟩ : PolynomialRingsNs1260 fun W => (W + W ^ c₁) ^ c₂ := by
    repeat first | exact PolynomialRingsNs1260.const _ | exact PolynomialRingsNs1260.polynomial_rings_eq_lem_6 | apply PolynomialRingsNs1260.add | apply PolynomialRingsNs1260.mul | apply PolynomialRingsNs1260.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y k v L h => ?_⟩
  obtain ⟨x, mvpolyPolyDef_720, p⟩ := h1 D X hn s b.2.2.2.2.1 Γ Y k v L h
  obtain ⟨α, a, q⟩ := h2 D ι X t s hn b E _ x (by positivity) mvpolyPolyDef_720
  exact ⟨α, ⟨a.1, a.2.1, matrix_linear_eq_lem_4126 a.2.2 ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))⟩, p x _ (core_arithmetic_le_lem_4568 mvpolyPolyDef_720.1) q⟩
theorem core_arithmetic_eq_lem_9302 (submoduleDef_184 : IsCoreArithmeticExistsPred504) (norm_sum_eq_lem_28 : IsMvpolyPolyExistsPred150) (combinatoricsGraphDef_234 : IsMatrixLinearExistsPred504) (matrix_linear_eq_lem_3886 : IsSubmoduleExistsPred8) : IsExpNormExistsPred6 := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, h1⟩, ⟨c₂, _, -, h2⟩, ⟨c₃, h3⟩, ⟨c₄, _, -, h4⟩, h_step_hyp_20200, h5⟩ := submoduleDef_184 n, norm_sum_eq_lem_28 D₀ y₀ t₀ C n, combinatoricsGraphDef_234 n, matrix_linear_eq_lem_3886 D₀ y₀ t₀ C n, matrix_linear_exists_of_surj_lem n
  obtain ⟨c, hc⟩ : PolynomialRingsNs1260 fun W => (W + W ^ c₁) ^ c₂ +
    (W + (W ^ c₁ + (W + (W + W ^ c₁) ^ c₂) ^ c₄ + (W + (W + W ^ c₁) ^ c₂ + W ^ c₄) ^ h_step_hyp_20200)) ^ c₃ := by
    repeat first | exact PolynomialRingsNs1260.const _ | exact PolynomialRingsNs1260.polynomial_rings_eq_lem_6 | apply PolynomialRingsNs1260.add | apply PolynomialRingsNs1260.mul | apply PolynomialRingsNs1260.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y k B f L hB h z y m => of_not_not fun o => ?_⟩
  obtain ⟨x, mvpolyPolyDef_720, p⟩ := h1 D X hn s b.2.2.2.2.1 Γ Y k f L ⟨h, y, m, o⟩
  obtain ⟨α, a, q⟩ := h2 D ι X t s hn b E _ x (by positivity) mvpolyPolyDef_720
  obtain ⟨-, linear_recurrence_eq_lem_476, -, linear_recurrence_eq_lem_486⟩ := h4 D ι X t s hn b E
  obtain ⟨-, -, linear_recurrence_eq_lem_486, -, linear_recurrence_eq_lem_500⟩ := linear_recurrence_eq_lem_486 0
  replace hB := (hc _ (by omega)).trans hB
  dsimp only at hB
  have PolynomialRingsNs1210 : X + 2 ≤ X + Y + k + 2 := by omega
  have MatrixLinearNs2180 : 0 < (X + Y + k + 2) ^ c₁ := by positivity
  generalize X + Y + k + 2 = W at *
  generalize W ^ c₁ = T at *
  have a' := matrix_linear_eq_lem_4126 a.2.2 (Nat.pow_le_pow_left (show X + T + 2 ≤ W + T by omega) c₂)
  generalize (W + T) ^ c₂ = B₁ at *
  have e : α * t 0 * α⁻¹ * α = α * t 0 := by rw [mul_assoc, mul_eq_one_comm.1 (artinGaloisDef_752 a.1), mul_one]
  obtain ⟨core_arithmetic_le_lem_4728, -, core_arithmetic_le_lem_2850⟩ := linear_recurrence_eq_lem_500 B₁ _ ⟨α, ⟨a.1, a.2.1, a'⟩, e⟩
  have r1 := Nat.pow_le_pow_left (show X + B₁ + 2 ≤ W + B₁ by omega) c₄
  have r2 := Nat.pow_le_pow_left (show X + B₁ + W ^ c₄ + 2 ≤ W + B₁ + W ^ c₄ by omega) h_step_hyp_20200
  obtain ⟨x', witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := h3 D X hn s b.2.2.2.2.1 (T + (W + B₁) ^ c₄ + (W + B₁ + W ^ c₄) ^ h_step_hyp_20200) (fun _ => α * t 0 * α⁻¹)
    (coreArithmeticDef_224 α (coreArithmeticDef_224 ι y₀)) (by omega) (fun _ => ⟨core_arithmetic_le_lem_4728, matrix_linear_eq_lem_4126 core_arithmetic_le_lem_2850 (by omega), by rw [← matrix_linear_eq_of_matrix_lem_776 _ α, e, matrix_linear_eq_of_matrix_lem_776, linear_recurrence_eq_lem_486]⟩)
    (matrix_linear_le_lem_1340 ((h5 D X hn s b.2.2.2.2.1 B₁ α _ (W ^ c₄) a.1 a').2.2.2.1 (matrix_linear_le_lem_1340 linear_recurrence_eq_lem_476 (Nat.pow_le_pow_left PolynomialRingsNs1210 _))) (by omega))
  exact p _ x' q (matrix_linear_subset_lem_88 core_arithmetic_exists_lem_182 MatrixLinearNs2180 (by omega)) (z _ _ ⟨α, ⟨a.1, a.2.1, matrix_linear_eq_lem_4126 a' (by omega)⟩, e⟩ (matrix_linear_ne_zero_lem_334 0)
    (abelian_heights_le_lem_1046 witt_subspace_eq_lem_336 ((Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_left _ _).trans hB))))

section
variable (cn : IsDiffAbsExistsPred) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (tensorKronecker : ArtinGaloisStruct496) (nm : CoreArithmeticNs938) (core_arithmetic_eq_lem_10090 : IsMatrixLinearExistsPred208) (card_le_of_mvpoly_poly_lem_20 : TensorLiouvilleNs22) (dec : IsMatrixExistsPred16) (IsSumZmodLePred8 : IsAnalyticNormLePred) (core_arithmetic_ne_zero_lem_632 : MatrixLinearSpanNs2)
include cn core_arithmetic_le_lem_6338 tensorKronecker nm core_arithmetic_eq_lem_10090 card_le_of_mvpoly_poly_lem_20 dec IsSumZmodLePred8 core_arithmetic_ne_zero_lem_632
theorem core_arithmetic_eq_lem_702 (combinatoricsGraphDef_234 : IsMatrixLinearExistsPred504) : IsMatrixLinearEqZeroPred4 := core_arithmetic_eq_lem_24946 (core_arithmetic_eq_lem_25254 cn core_arithmetic_le_lem_6338 tensorKronecker nm core_arithmetic_eq_lem_10090 card_le_of_mvpoly_poly_lem_20 dec IsSumZmodLePred8 core_arithmetic_ne_zero_lem_632) combinatoricsGraphDef_234
theorem core_arithmetic_eq_lem_22876 (gp : IsPolynomialRingsIffPred) (bij_dvd_lem : IsBijExistsPred2) : IdealSubmodulePrimeStruct2 := core_arithmetic_eq_lem_9110 (core_arithmetic_eq_lem_25254 cn core_arithmetic_le_lem_6338 tensorKronecker nm core_arithmetic_eq_lem_10090 card_le_of_mvpoly_poly_lem_20 dec IsSumZmodLePred8 core_arithmetic_ne_zero_lem_632) (sum_ne_zero_of_abs_lem gp nm bij_dvd_lem)
theorem core_arithmetic_eq_lem_10460 (gp : IsPolynomialRingsIffPred) (bij_dvd_lem : IsBijExistsPred2) (combinatoricsGraphDef_234 : IsMatrixLinearExistsPred504) (matrix_linear_eq_lem_3886 : IsSubmoduleExistsPred8) : IsExpNormExistsPred6 := core_arithmetic_eq_lem_9302 (core_arithmetic_eq_lem_25254 cn core_arithmetic_le_lem_6338 tensorKronecker nm core_arithmetic_eq_lem_10090 card_le_of_mvpoly_poly_lem_20 dec IsSumZmodLePred8 core_arithmetic_ne_zero_lem_632) (sum_ne_zero_of_abs_lem gp nm bij_dvd_lem) combinatoricsGraphDef_234 matrix_linear_eq_lem_3886
end
end PureShimura.MatrixLinearNs1676.V
