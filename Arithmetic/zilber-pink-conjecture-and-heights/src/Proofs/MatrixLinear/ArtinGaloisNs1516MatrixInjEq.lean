import Proofs.MatrixLinear.ArtinGaloisNs1516MatrixMatrix208

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.ArtinGaloisNs1516
open Matrix PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CoreArithmeticNs3740.A PureShimura.CoreArithmeticNs3740.U PureShimura.MatrixLinearNs1676.MatrixLinearNs2072 Submodule
open MatrixLinearNs826.MatrixLinearNs1796 (LinearRecurrenceNs142 matrix_linear_mem_lem_1022 core_arithmetic_prop_of_tendsto_lem_2 derivDef_58)
open W (IsMvpolyPolyExistsPred54 artin_galois_iff_lem_86 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMatrixMatrixExistsPred24 WittSubspaceNs304 MatrixLinearReductionNs IsMultiplicativeSpectrumPoint SchemesCurvesNs450 CoreArithmeticNs4008 ConvexMeasureGenNs)
open N.A (CoreArithmeticNs2378 SchemesCurvesNs156 matrix_linear_le_lem_2160)
open N.CoreArithmeticNs3758 (abs_ne_zero_lem_140 polynomial_rings_eq_lem_48 ideal_eq_lem_78)
open NormedSpace (exp)
open scoped N.CoreArithmeticNs3758
section
variable {D₀ H₀ D H : PolynomialRingsNs280} {t₀ : CoreArithmeticNs1920 D₀.n ℚ} {φ₀ : Matrix (Fin D₀.n) (Fin H₀.n) ℚ} {h_eq_hyp_6376 : Matrix (Fin H₀.n) (Fin D₀.n) ℚ} {c₀ : IsPolynomialRingsEqPred490 D₀.n ℝ}
  {q : ℚ} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {l π : CoreArithmeticNs1920 D.n ℚ} {N X : ℕ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}
  {ψ : Matrix (Fin H.n) (Fin D.n) ℚ}
theorem matrix_inj_eq_lem_8 {n : ℕ} : Function.Injective (matrix_linear_prop_of_prime_lem_26 (n := n)) := fun _ _ e => funext fun i => Rat.cast_injective (congrFun e i)
theorem prod_exists_lem_4 {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℚ) : ∃ N, IsMatrixMatrixExistsPred24 N A := ⟨_, _, Finset.prod_pos fun p _ => (A p.1 p.2).pos, le_rfl,
  fun i j => Finset.dvd_prod_of_mem (fun p : Fin a × Fin b => (A p.1 p.2).den) (Finset.mem_univ (i, j))⟩
theorem combinatorics_graph_exists_lem_358 {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℚ} {k : ℕ} (p : 0 < k) (l : k ≤ N) (h : ∀ x, ∃ y, submoduleDef_248 y = (k : ℚ) • A *ᵥ submoduleDef_248 x) :
    IsMatrixMatrixExistsPred24 N A := matrix_linear_iff_lem_1012.2 ⟨k, p, l, fun i j => let ⟨y, e⟩ := h (Pi.single j 1)
  Subring.mem_bot.2 ⟨y i, (congrFun e i).trans (by rw [complex_analytic_eq_zero_lem_32]; simp)⟩⟩
theorem polynomialRingsDef_150 (h : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (e : ψ * φ = 1) (q : ℚ) (u v) :
    ((1 - q • (φ * ψ)) * ad D.L ℚ (φ *ᵥ u) * ad D.L ℚ (φ *ᵥ v)).trace = u ⬝ᵥ (φᵀ * matrix_linear_mem_lem_2370 D.L ℚ * φ - q • matrix_linear_mem_lem_2370 H.L ℚ) *ᵥ v := by
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614, sub_mul, sub_mul, trace_sub, one_mul, smul_mul_assoc, smul_mul_assoc, trace_smul, Matrix.mul_assoc φ,
    Matrix.mul_assoc φ, trace_mul_comm φ, Matrix.mul_assoc _ _ φ, ← h, ← Matrix.mul_assoc, Matrix.mul_assoc ψ, ← h, ← Matrix.mul_assoc, e, one_mul]
theorem matrix_exists_lem_38 (A B : CoreArithmeticNs1920 D.n ℚ) (u v) : (1 * ad D.L ℚ (A *ᵥ u) * ad D.L ℚ (B *ᵥ v)).trace = u ⬝ᵥ (Aᵀ * matrix_linear_mem_lem_2370 D.L ℚ * B) *ᵥ v := by
  rw [one_mul, ← matrix_linear_eq_lem_12614, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose]
variable (Y : MatrixLinearNs2718 D₀ H₀ t₀ φ₀ h_eq_hyp_6376 c₀ q)
section
include Y
theorem MatrixLinearNs2718.poly_coeff_mem_of_mvpoly_lem : ∀ ω ∈ IsMvpolyPolyExistsPred54 D₀, ω * (φ₀ * h_eq_hyp_6376) = φ₀ * h_eq_hyp_6376 * ω := fun ω w => by
  obtain ⟨ω', w', e⟩ := Y.S.cen.1 ω w
  rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, Matrix.mul_assoc, matrix_linear_eventually_lem_2 Y.q0.ne' Y.p (MatrixLinearNs2072.combinatoricsGraphDef_12 w).matrix_linear_mem_lem_2370 (MatrixLinearNs2072.combinatoricsGraphDef_12 w').matrix_linear_mem_lem_2370 e]
theorem MatrixLinearNs2718.IsSchemesCurvesNeZeroPred10 : ∃ R : ℕ, c₀ ∈ span ℝ (PolynomialRingsNs988 D₀ t₀ R) := by
  have : c₀ ∈ matrixLinearDef_666 (PureShimura.N.CoreArithmeticNs3758.artin_galois_le_lem_2234 (MatrixLinearNs332 D₀ t₀)) := matrix_linear_iff_lem_1258.2 fun f => ⟨(matrix_eq_lem_1592 _ _).trans (congrArg matrix_linear_prop_of_prime_lem_26 ((matrix_iff_lem_134 f _ _).symm.trans (congrArg _ Y.linear_recurrence_eq_lem_228))),
    fun a e => sum_eq_lem_62 (matrix_linear_mem_of_submodule_lem_232 (W := ⊥) (fun a e => (matrix_linear_eq_lem_6016 _ a).trans ((congrArg matrix_linear_prop_of_prime_lem_26 ((submodule_mem_lem_92 f c₀ a).symm.trans (congrArg _ (Y.linear_recurrence_eq_lem_360
      ((matrix_eq_lem_1592 _ a).trans (congrArg matrix_linear_prop_of_prime_lem_26 e)))))).trans (funext fun i => by simp [matrix_linear_prop_of_prime_lem_26]))) a (linear_recurrence_eq_of_abs_sum_lem e))⟩
  clear Y
  induction this using span_induction with
  | zero => exact ⟨0, zero_mem _⟩
  | smul _ _ _ a => exact a.imp fun _ => smul_mem _ _
  | add _ _ _ _ a b => exact let ⟨i, a⟩ := a; let ⟨j, b⟩ := b; ⟨_, add_mem (matrix_linear_le_lem_1942 (le_max_left i j) a) (matrix_linear_le_lem_1942 (le_max_right i j) b)⟩
  | mem _ a =>
    obtain ⟨z, a, rfl⟩ := a
    obtain ⟨k, linear_recurrence_eq_lem_476, -, e⟩ := matrix_linear_exists_lem_808 (prod_exists_lem_4 (diagonal z)).choose_spec
    exact ⟨_, (smul_mem_iff _ (Nat.cast_ne_zero.2 linear_recurrence_eq_lem_476.ne' : (k : ℝ) ≠ 0)).1 (subset_span ⟨(e 1).imp fun y e => (congrArg matrix_linear_prop_of_prime_lem_26 e).trans
      (funext fun i => by simp [matrix_linear_prop_of_prime_lem_26, submoduleDef_248, mulVec_diagonal]), smul_mem _ _ a, Nat.le_ceil _⟩)⟩
end
variable (tt : t₀ * t₀ = 1) (s₀ : IsPolynomialRingsNeZeroPred D₀) (s : IsPolynomialRingsNeZeroPred D) (b : IsMatrixPrimeNormExistsPred4 D₀ D ι N X) (xl : MatrixLinearNs312 ι l t₀) (tensorLiouvilleDef_130 : MatrixLinearNs312 ι π (φ₀ * h_eq_hyp_6376))
include tt
theorem matrix_linear_eq_lem_5578 (v) : submoduleMatrixMatrixDef_2 t₀ *ᵥ submoduleMatrixMatrixDef_2 (1 + t₀) *ᵥ v = submoduleMatrixMatrixDef_2 (1 + t₀) *ᵥ v := by rw [mulVec_mulVec, ← matrix_eq_lem_2850, mul_add, mul_one, tt, add_comm]
include b xl
theorem matrix_linear_mem_lem_1152 {a} (h : matrix_linear_prop_of_prime_lem_26 a ∈ MatrixLinearNs332 D₀ t₀) : submoduleMatrixMatrixDef_2 ι *ᵥ matrix_linear_prop_of_prime_lem_26 a ∈ MatrixLinearNs332 D l := ⟨(matrix_linear_eq_of_matrix_lem_550 xl.1 _).trans (congrArg _ h.1), fun v e => by
  have := congrArg (submoduleMatrixMatrixDef_2 · *ᵥ v) (MatrixLinearNs312.eq b ((MatrixLinearNs312.ad b a).mul (MatrixLinearNs312.mvpoly_poly_eq_lem.add xl)) (MatrixLinearNs312.mvpoly_poly_eq_lem.smul 0) (matrix_eq_lem_520 (mvpolyPolyMvpolyDef_106 fun u => by
    rw [matrix_eq_lem_2850, ← mulVec_mulVec, ← matrix_eq_lem_2154, polynomial_rings_eq_of_matrix_lem_24, Rat.cast_zero, zero_smul, zero_mulVec]; exact sum_eq_lem_62 (h.2 _ (matrix_linear_eq_lem_5578 tt u)))))
  simp only [matrix_eq_lem_2850, ← mulVec_mulVec, ← matrix_eq_lem_2154, ← matrix_eq_lem_1592, polynomial_rings_eq_of_matrix_lem_24] at this
  rw [matrix_eq_lem_938, add_mulVec, matrix_eq_lem_870, one_mulVec, e, Rat.cast_zero, zero_smul, zero_mulVec, ← two_smul ℝ v, mulVec_smul] at this
  exact sum_eq_lem_62 ((smul_eq_zero_iff_right two_ne_zero).1 this)⟩
include Y
theorem matrix_linear_eq_lem_3180 : l * l = 1 ∧ D.MatrixLinearNs62 D l := by
  have matrix_linear_eq_lem_6526 := MatrixLinearNs312.eq b (xl.mul xl) .mvpoly_poly_eq_lem tt
  have logHeightFinrankDef_2 : MatrixLinearNs2814 D.L l := fun x => by simpa using MatrixLinearNs312.log_norm_eventually_lem_2 b xl .mvpoly_poly_eq_lem .mvpoly_poly_eq_lem .mvpoly_poly_eq_lem xl xl (fun x => by simpa using Y.i.2.2.1 x) x
  have m := b.2.2.2.1 _ (Y.convex_measure_mem_lem_12 matrix_linear_mem_lem_1022).1
  exact ⟨matrix_linear_eq_lem_6526, tensor_liouville_prop_lem_2.2 (.of_mul_eq_one _ matrix_linear_eq_lem_6526), rfl, logHeightFinrankDef_2, fun y => core_arithmetic_prop_of_tendsto_lem_2 (g := submoduleMatrixMatrixDef_2 l) (matrix_linear_eq_lem_12780 logHeightFinrankDef_2) (g' := submoduleMatrixMatrixDef_2 l) (by rw [← matrix_eq_lem_2850, matrix_linear_eq_lem_6526, matrix_eq_lem_870]) m
    (Set.mem_of_eq_of_mem ((matrix_linear_eq_of_matrix_lem_550 xl.1 _).trans (congrArg _ (Y.convex_measure_mem_lem_12 matrix_linear_mem_lem_1022).2)) m)⟩
include tensorLiouvilleDef_130 in
theorem core_arithmetic_exists_lem_28 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (sp : MatrixLinearNs806.IsMvpolyPolyExistsPred266) : ∃ (H : PolynomialRingsNs280) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (ψ : Matrix (Fin H.n) (Fin D.n) ℚ),
    φ * ψ = π ∧ ψ * φ = 1 ∧ IsMatrixMatrixExistsPred24 1 φ ∧ (∀ k N (B : Matrix (Fin H.n) (Fin k) ℚ), IsMatrixMatrixExistsPred24 N (φ * B) → IsMatrixMatrixExistsPred24 N B) ∧
    (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ ∧ ad D.L ℝ (submoduleMatrixMatrixDef_2 ι *ᵥ c₀) *ᵥ matrix_linear_prop_of_prime_lem_26 (φ *ᵥ x) = 0) ∧
    submoduleMatrixMatrixDef_2 φ *ᵥ H.y₀ = submoduleMatrixMatrixDef_2 ι *ᵥ submoduleMatrixMatrixDef_2 φ₀ *ᵥ H₀.y₀ ∧ (fun x => coreArithmeticDef_224 φ x + submoduleMatrixMatrixDef_2 ι *ᵥ c₀) '' H.X = SchemesCurvesNs450 D (artin_galois_iff_lem_86 l) := by
  have pf : φ₀ * h_eq_hyp_6376 * φ₀ = φ₀ := by rw [Matrix.mul_assoc, Y.linear_recurrence_eq_lem_6, Matrix.mul_one]
  have pp := MatrixLinearNs312.eq b (tensorLiouvilleDef_130.mul tensorLiouvilleDef_130) tensorLiouvilleDef_130 (by rw [← Matrix.mul_assoc, pf])
  have lp := MatrixLinearNs312.eq b (xl.mul tensorLiouvilleDef_130) tensorLiouvilleDef_130 (by rw [← Matrix.mul_assoc, Y.linear_recurrence_eq_lem_10])
  have prop_fld_1064 := MatrixLinearNs312.log_norm_eventually_lem_2 b tensorLiouvilleDef_130 tensorLiouvilleDef_130 (MatrixLinearNs312.mvpoly_poly_eq_lem.add xl) .mvpoly_poly_eq_lem tensorLiouvilleDef_130 (MatrixLinearNs312.mvpoly_poly_eq_lem.add xl) fun x => matrix_eq_lem_520 (mvpolyPolyMvpolyDef_106 fun v => by
    simp only [one_mul, matrix_eq_lem_2850, ← mulVec_mulVec, ← matrix_eq_lem_2154, ← matrix_eq_lem_1592]
    rw [matrix_eq_lem_1910, show ad D₀.L ℝ _ *ᵥ _ = _ from Y.linear_recurrence_eq_lem_836 (matrix_linear_eq_lem_5578 tt v) _, ← mulVec_neg, Y.matrixDef_4])
  have matrixLinearDef_888 : ∀ v ∈ LinearMap.range π.mulVecLin, ∀ a, l *ᵥ a = a → ad D.L ℚ v *ᵥ a ∈ LinearMap.range π.mulVecLin := by
    rintro _ ⟨u, rfl⟩ a e
    have := congrArg (· *ᵥ a) (prop_fld_1064 u)
    simp only [← mulVec_mulVec, add_mulVec, one_mulVec, e, ← two_smul ℚ a, mulVec_smul] at this
    exact ⟨_, smul_right_injective _ two_ne_zero this⟩
  have IsCardProdExistsPred12 : ∀ v ∈ matrixLinearDef_666 (LinearMap.range π.mulVecLin), ∀ a, submoduleMatrixMatrixDef_2 l *ᵥ a = a → ⁅a, v⁆ ∈ matrixLinearDef_666 (LinearMap.range π.mulVecLin) := fun v m a e =>
    lie_skew a v ▸ neg_mem (matrix_linear_mem_of_submodule_lem_100 (fun v m a e => submodule_iff_lem_144 (matrixLinearDef_888 v m a e)) v m a (linear_recurrence_eq_of_abs_sum_lem e))
  have fr : ∀ v ∈ matrixLinearDef_666 (LinearMap.range π.mulVecLin), submoduleMatrixMatrixDef_2 l *ᵥ v = v := fun v m => by
    obtain ⟨u, rfl⟩ := matrix_linear_iff_lem_412.1 m
    rw [mulVec_mulVec, ← matrix_eq_lem_2850, lp]
  obtain ⟨x₀, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ : ∃ x ∈ D.X, submoduleMatrixMatrixDef_2 l *ᵥ x = x ∧ x = submoduleMatrixMatrixDef_2 ι *ᵥ submoduleMatrixMatrixDef_2 φ₀ *ᵥ H₀.y₀ + submoduleMatrixMatrixDef_2 ι *ᵥ c₀ :=
    ⟨_, b.2.2.2.1 _ (Y.convex_measure_mem_lem_12 matrix_linear_mem_lem_1022).1, (matrix_linear_eq_of_matrix_lem_550 xl.1 _).trans (congrArg _ (Y.convex_measure_mem_lem_12 matrix_linear_mem_lem_1022).2), mulVec_add _ _ _⟩
  have submoduleDef_248 : submoduleMatrixMatrixDef_2 ι *ᵥ c₀ ∈ MatrixLinearNs332 D l := (span_le (p := (MatrixLinearNs332 D l).comap (submoduleMatrixMatrixDef_2 ι).mulVecLin)).2 (by
    rintro _ ⟨⟨_, rfl⟩, a, -⟩; exact matrix_linear_mem_lem_1152 tt b xl a) Y.IsSchemesCurvesNeZeroPred10.choose_spec
  generalize submoduleMatrixMatrixDef_2 ι *ᵥ c₀ = c at core_arithmetic_le_lem_5916 submoduleDef_248
  have matrix_linear_prop_lem_2132 : D.ArtinGaloisNs1668 (LinearMap.range π.mulVecLin) x₀ := ⟨x1, fun v m a k => matrixLinearDef_888 v m a (matrix_inj_eq_lem_8 ((matrix_eq_lem_1592 _ _).symm.trans (fr _ (submodule_iff_lem_144 k)))),
    fun v m => IsCardProdExistsPred12 _ (submodule_iff_lem_144 m) _ core_arithmetic_le_lem_5742⟩
  have mU : ∀ ω ∈ IsMvpolyPolyExistsPred54 D, ∀ a, ω *ᵥ ι *ᵥ φ₀ *ᵥ a ∈ LinearMap.range π.mulVecLin := fun ω w a =>
    ⟨_, (tensorLiouvilleDef_130.matrix_linear_eq_lem_120 w _).trans (by rw [mulVec_mulVec a, pf])⟩
  have deriv_sum_eq_of_coeff_lem : D.deriv_sum_eq_of_coeff_lem (LinearMap.range π.mulVecLin) = _ := le_antisymm (span_le.2 fun _ ⟨u, p, v, r, e⟩ => e ▸ matrix_linear_prop_lem_2132.2.1 u p v r) (by
    rintro _ ⟨v, rfl⟩
    refine gen b (P := (D.deriv_sum_eq_of_coeff_lem _).comap π.mulVecLin) (fun ω w x => show π *ᵥ _ ∈ D.deriv_sum_eq_of_coeff_lem _ from ?_) v
    rw [tensorLiouvilleDef_130.matrix_linear_eq_lem_120 w, ← mulVec_mulVec]
    refine (span_le (p := (D.deriv_sum_eq_of_coeff_lem _).comap (ω.mulVecLin ∘ₗ ι.mulVecLin ∘ₗ φ₀.mulVecLin))).2 ?_ ((matrix_linear_mem_lem_186 Y.S.hom.1).ge (mem_top (x := h_eq_hyp_6376 *ᵥ x)))
    rintro _ ⟨u, -, v, -, rfl⟩
    refine subset_span ⟨_, mU ω w u, _, mU 1 cone_2 v, show ω *ᵥ ι *ᵥ φ₀ *ᵥ _ = _ from ?_⟩
    rw [mulVec_mulVec v, (Y.S.hom.2.2 u).1, ← mulVec_mulVec, mulVec_mulVec _ ι, b.2.2.1, ← mulVec_mulVec, (MatrixLinearNs2072.combinatoricsGraphDef_12 w).ad, one_mulVec,
      ← mulVec_mulVec])
  obtain ⟨H, Φ, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792⟩ := Top.MatrixLinearNs2288.artin_galois_eq_lem_9060 core_arithmetic_le_lem_6338 sp matrix_linear_prop_lem_2132 deriv_sum_eq_of_coeff_lem
  have combinatoricsGraphDef_120 := (Top.MatrixLinearNs2288.matrix_linear_eq_lem_5110 core_arithmetic_le_lem_3670).trans (LinearMap.range_eq_map _).symm
  have inj : Function.Injective (matrixMatrixDef_208 Φ).mulVec := LinearMap.ker_eq_bot.1 (Top.MatrixLinearNs2288.matrix_linear_eq_zero_of_inj_lem_4 core_arithmetic_le_lem_4728)
  choose f e using fun j => combinatoricsGraphDef_120.le ⟨Pi.single j 1, rfl⟩
  have e1 : matrixMatrixDef_208 Φ * (of f)ᵀ = π := Matrix.ext fun i j => (congrFun (e j) i).trans (by simp)
  have h := Top.MatrixLinearNs2288.matrix_linear_eq_lem_1280 core_arithmetic_le_lem_2850 ℚ
  have m : ∀ u, submoduleMatrixMatrixDef_2 (matrixMatrixDef_208 Φ) *ᵥ u ∈ matrixLinearDef_666 (LinearMap.range π.mulVecLin) := fun u => combinatoricsGraphDef_120 ▸ matrix_linear_iff_lem_412.2 ⟨u, rfl⟩
  have ideal_iff_lem_78 : submoduleMatrixMatrixDef_2 ι *ᵥ submoduleMatrixMatrixDef_2 φ₀ *ᵥ H₀.y₀ ∈ matrixLinearDef_666 (LinearMap.range π.mulVecLin) := matrix_linear_iff_lem_412.2 ⟨_, (matrix_linear_eq_of_matrix_lem_550 tensorLiouvilleDef_130.1 (submoduleMatrixMatrixDef_2 φ₀ *ᵥ H₀.y₀)).trans
    (by rw [mulVec_mulVec H₀.y₀ (submoduleMatrixMatrixDef_2 (φ₀ * h_eq_hyp_6376)), ← matrix_eq_lem_2850, pf])⟩
  have sumDef_200 : submoduleMatrixMatrixDef_2 (matrixMatrixDef_208 Φ) *ᵥ H.y₀ = submoduleMatrixMatrixDef_2 ι *ᵥ submoduleMatrixMatrixDef_2 φ₀ *ᵥ H₀.y₀ := (sub_eq_zero.1 (Top.MatrixLinearNs2288.matrix_linear_eq_zero_lem_512 sp matrix_linear_prop_lem_2132 deriv_sum_eq_of_coeff_lem (sub_mem ideal_iff_lem_78 (m H.y₀))
    (matrix_linear_iff_lem_1038.2 fun v k => by
      obtain ⟨u, rfl⟩ := matrix_linear_iff_lem_412.1 (combinatoricsGraphDef_120 ▸ k :)
      refine (add_zero _).symm.trans ((congrArg _ (submoduleDef_248.2 _ (fr _ k)).symm).trans ((mulVec_add _ _ _).symm.trans
        (sum_eq_lem_62 ((mulVec_mulVec _ _ _).trans ?_))))
      rw [sub_add_eq_add_sub, ← core_arithmetic_le_lem_5916, Top.MatrixLinearNs2288.submodule_matrix_iff_lem_26, core_arithmetic_le_lem_3792, zero_mulVec]))).symm
  have ex : ∀ v, exp (ad D.L ℝ (submoduleMatrixMatrixDef_2 (matrixMatrixDef_208 Φ) *ᵥ v)) *ᵥ x₀ = submoduleMatrixMatrixDef_2 (matrixMatrixDef_208 Φ) *ᵥ exp (ad H.L ℝ v) *ᵥ H.y₀ + c := fun v => by
    rw [core_arithmetic_le_lem_5916, mulVec_add, ← sumDef_200, matrix_linear_eq_of_matrix_lem_78 (matrix_linear_eq_lem_12780 h v), sub_eq_zero.1 (MatrixLinearNs806.MatrixLinearNs2232.polynomial_rings_le_lem_380 (V := ⊥) (fun _ z => by
      rw [(mem_bot ℝ).1 z, mulVec_zero]; rfl) (submoduleDef_248.2 _ (fr _ (m v))))]
  refine ⟨H, matrixMatrixDef_208 Φ, _, e1, matrix_linear_eq_of_ideal_lem inj (mvpolyPolyMvpolyDef_106 fun u => ?_), mvpoly_poly_mem_lem_126 _, fun k N B d => ?_, fun x => ⟨h x, matrix_eq_lem_1592 _ x ▸ sum_eq_lem_62 (submoduleDef_248.2 _ (fr _ (m _)))⟩,
    sumDef_200, Set.Subset.antisymm ?_ fun x a => ?_⟩
  · obtain ⟨w, k⟩ := combinatoricsGraphDef_120.ge ⟨u, rfl⟩
    rw [← Matrix.mul_assoc, e1, Matrix.mul_one, ← mulVec_mulVec, ← show π *ᵥ w = matrixMatrixDef_208 Φ *ᵥ u from k, mulVec_mulVec, pp]
  · obtain ⟨k, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, d⟩ := matrix_linear_exists_lem_808 d
    refine combinatorics_graph_exists_lem_358 linear_recurrence_eq_lem_476 linear_recurrence_eq_lem_486 fun x => ?_
    obtain ⟨y, d⟩ := d x
    rw [← mulVec_mulVec, ← mulVec_smul] at d
    obtain ⟨z, rfl⟩ := (core_arithmetic_le_lem_3670 y).1 (combinatoricsGraphDef_120.ge ⟨_, d.symm⟩)
    exact ⟨z, inj (Eq.trans (funext fun i => by simp [PureShimura.submoduleDef_248, mulVec, dotProduct]) d)⟩
  · rintro _ ⟨y, k, rfl⟩
    obtain ⟨v, -, rfl, -⟩ := combinatorics_graph_exists_lem_98 matrix_linear_mem_lem_1022 k
    exact ⟨(ex v ▸ cont_mem_lem_18 _ x1 :), (mulVec_add _ _ _).trans (congrArg₂ _ (fr _ (m _)) submoduleDef_248.1)⟩
  obtain ⟨v, p, rfl, k⟩ := combinatorics_graph_exists_lem_98 x1 a.1
  have linear_recurrence_eq_lem_486 : ⁅x₀, v⁆ ∈ matrixLinearDef_666 (LinearMap.range π.mulVecLin) := by
    have := k _ (det_mem_lem_34 (matrix_linear_eq_lem_3180 Y tt b xl).2) a.2 core_arithmetic_le_lem_5742
    rw [← lie_skew, core_arithmetic_le_lem_5916, lie_add, submoduleDef_248.2 v this, add_zero, ← sumDef_200]
    exact neg_mem (IsCardProdExistsPred12 _ (m _) _ this)
  obtain ⟨u, rfl⟩ := matrix_linear_iff_lem_412.1 (combinatoricsGraphDef_120 ▸ (show -⁅x₀, ⁅x₀, v⁆⁆ = v by
    linear_combination (norm := module) (-2⁻¹ : ℝ) • ((card_prod_eq_lem_8 D).mvpolyPolyDef_720 x₀ v).symm.trans p) ▸ neg_mem (IsCardProdExistsPred12 _ linear_recurrence_eq_lem_486 _ core_arithmetic_le_lem_5742) :)
  exact ⟨_, cont_mem_lem_18 u matrix_linear_mem_lem_1022, (ex u).symm⟩
end
variable {D₀ H₀ D H : PolynomialRingsNs280} {t₀ : CoreArithmeticNs1920 D₀.n ℚ} {φ₀ : Matrix (Fin D₀.n) (Fin H₀.n) ℚ} {h_eq_hyp_6376 : Matrix (Fin H₀.n) (Fin D₀.n) ℚ} {c₀ : IsPolynomialRingsEqPred490 D₀.n ℝ}
  {q : ℚ} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {l π : CoreArithmeticNs1920 D.n ℚ} {N X : ℕ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}
  {ψ : Matrix (Fin H.n) (Fin D.n) ℚ}
theorem inj_eq_zero_lem_12 {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℚ} (h : A.rank = b) : Function.Injective (submoduleMatrixMatrixDef_2 A).mulVec :=
  Top.MatrixLinearNs2288.inj_eq_zero_lem_12 (LinearMap.ker_eq_bot.2 (artinGaloisDef_56.1 h))
theorem coreArithmeticDef_1202 (Y : MatrixLinearNs2718 D₀ H₀ t₀ φ₀ h_eq_hyp_6376 c₀ q) (tt : t₀ * t₀ = 1) (s₀ : IsPolynomialRingsNeZeroPred D₀) (s : IsPolynomialRingsNeZeroPred D) (b : IsMatrixPrimeNormExistsPred4 D₀ D ι N X) (xl : MatrixLinearNs312 ι l t₀)
    (tensorLiouvilleDef_130 : MatrixLinearNs312 ι (φ * ψ) (φ₀ * h_eq_hyp_6376)) (e2 : ψ * φ = 1)
    (hm : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ ∧ ad D.L ℝ (submoduleMatrixMatrixDef_2 ι *ᵥ c₀) *ᵥ matrix_linear_prop_of_prime_lem_26 (φ *ᵥ x) = 0)
    (sumDef_200 : submoduleMatrixMatrixDef_2 φ *ᵥ H.y₀ = submoduleMatrixMatrixDef_2 ι *ᵥ submoduleMatrixMatrixDef_2 φ₀ *ᵥ H₀.y₀) (IsAbsExistsPred156 : (fun x => coreArithmeticDef_224 φ x + submoduleMatrixMatrixDef_2 ι *ᵥ c₀) '' H.X = SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) :
    MatrixLinearNs2718 D H l φ ψ (submoduleMatrixMatrixDef_2 ι *ᵥ c₀) q ∧ φ * (ψ * ι * φ₀) = ι * φ₀ ∧
      ∀ N' X' : ℕ, IsMatrixMatrixExistsPred24 N' (ψ * ι * φ₀) → |(matrix_linear_mem_lem_2370 H.L ℤ).det| ≤ X' → IsMatrixPrimeNormExistsPred4 H₀ H (ψ * ι * φ₀) N' X' := by
  have f1 : ∀ u, ψ *ᵥ φ *ᵥ u = u := fun u => by rw [mulVec_mulVec, e2, one_mulVec]
  have inj : Function.Injective φ.mulVec := Function.LeftInverse.injective f1
  have pf : φ * ψ * φ = φ := by rw [Matrix.mul_assoc, e2, Matrix.mul_one]
  have matrix_linear_eq_lem_9940 : φ * (ψ * ι * φ₀) = ι * φ₀ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, tensorLiouvilleDef_130.1, Matrix.mul_assoc, Matrix.mul_assoc, Y.linear_recurrence_eq_lem_6, Matrix.mul_one]
  have k : φᵀ * matrix_linear_mem_lem_2370 D.L ℚ * φ = q • matrix_linear_mem_lem_2370 H.L ℚ := sub_eq_zero.1 (mvpoly_poly_coeff_eq_lem_76 fun u v => by
    have := matrix_linear_eq_zero_lem_1318 b s₀ s (MatrixLinearNs312.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 (tensorLiouvilleDef_130.smul q)) tensorLiouvilleDef_130 tensorLiouvilleDef_130 (fun x y => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, polynomialRingsDef_150 (fun x => (Y.S.hom.2.2 x).1) Y.linear_recurrence_eq_lem_6, Y.k]; simp) (φ *ᵥ u) (φ *ᵥ v)
    rw [mulVec_mulVec, mulVec_mulVec, pf, polynomialRingsDef_150 (fun x => (hm x).1) e2] at this
    simpa using this)
  have p : q • matrix_linear_mem_lem_2370 H.L ℚ * ψ = φᵀ * matrix_linear_mem_lem_2370 D.L ℚ := by
    have := congrArg (φᵀ * ·) (mvpoly_poly_coeff_eq_lem_76 (B := 0) fun u v => (matrix_exists_lem_38 _ _ u v).symm.trans ((matrix_linear_eq_zero_lem_1318 b s₀ s .mvpoly_poly_eq_lem tensorLiouvilleDef_130 (MatrixLinearNs312.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 tensorLiouvilleDef_130) (fun x y => by
      rw [matrix_exists_lem_38, transpose_mul, Matrix.mul_assoc h_eq_hyp_6376ᵀ, ← Y.p, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_sub, ← Matrix.mul_assoc h_eq_hyp_6376, Y.linear_recurrence_eq_lem_6]
      simp) u v).trans (by simp)))
    simp only [← Matrix.mul_assoc, ← transpose_mul, pf, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_zero, k] at this
    exact (sub_eq_zero.1 this).symm
  have c1 : ∀ ω ∈ IsMvpolyPolyExistsPred54 D, ω * φ = φ * (ψ * ω * φ) := fun ω w => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← tensorLiouvilleDef_130.2 ω w, Matrix.mul_assoc, pf]
  have c2 : ∀ ω ∈ IsMvpolyPolyExistsPred54 D, ψ * ω * φ ∈ IsMvpolyPolyExistsPred54 H := fun ω w z => matrix_linear_eq_of_ideal_lem inj (by
    rw [← Matrix.mul_assoc, ← c1 ω w, Matrix.mul_assoc, (hm z).1, ← Matrix.mul_assoc, w, ← Matrix.mul_assoc φ, (hm z).1,
      Matrix.mul_assoc _ φ, ← c1 ω w, Matrix.mul_assoc])
  generalize ψ * ι * φ₀ = ι' at matrix_linear_eq_lem_9940
  have matrix_linear_eq_lem_662 : ∀ u, φ *ᵥ ι' *ᵥ u = ι *ᵥ φ₀ *ᵥ u := fun u => by rw [mulVec_mulVec, matrix_linear_eq_lem_9940, mulVec_mulVec]
  have hg : ∀ P : MatrixLinearNs1520 H.n, (∀ ω ∈ IsMvpolyPolyExistsPred54 D, ∀ x, (ψ * ω * φ) *ᵥ ι' *ᵥ x ∈ P) → ∀ v, v ∈ P := fun P h v =>
    f1 v ▸ gen b (P := P.comap ψ.mulVecLin) (fun ω w x => show ψ *ᵥ _ ∈ P by
      rw [← f1 (ψ *ᵥ _), mulVec_mulVec _ φ, tensorLiouvilleDef_130.matrix_linear_eq_lem_120 w, ← mulVec_mulVec, ← matrix_linear_eq_lem_662]
      simpa only [← mulVec_mulVec] using h ω w _) (φ *ᵥ v)
  have complexAnalyticDef_134 : ∀ N' X' : ℕ, IsMatrixMatrixExistsPred24 N' ι' → |(matrix_linear_mem_lem_2370 H.L ℤ).det| ≤ X' → IsMatrixPrimeNormExistsPred4 H₀ H ι' N' X' := fun N' X' d o => ⟨d,
    artinGaloisDef_56.2 fun u v e => artinGaloisDef_56.1 Y.S.hom.2.1 (artinGaloisDef_56.1 b.2.1 (by rw [← matrix_linear_eq_lem_662, ← matrix_linear_eq_lem_662]; exact congrArg _ e)), fun x => matrix_linear_eq_of_ideal_lem inj (by
      rw [← Matrix.mul_assoc, matrix_linear_eq_lem_9940, Matrix.mul_assoc, (Y.S.hom.2.2 x).1, ← Matrix.mul_assoc, b.2.2.1, ← Matrix.mul_assoc φ, (hm _).1,
        Matrix.mul_assoc _ φ, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, Matrix.mul_assoc]), fun y m => by
      obtain ⟨y', m', e⟩ := IsAbsExistsPred156.ge ⟨b.2.2.2.1 _ (Y.convex_measure_mem_lem_12 m).1, (matrix_linear_eq_of_matrix_lem_550 xl.1 _).trans (congrArg _ (Y.convex_measure_mem_lem_12 m).2)⟩
      exact (inj_eq_zero_lem_12 (artinGaloisDef_56.2 inj) ((add_right_cancel (e.trans (mulVec_add _ _ _))).trans (by
        change submoduleMatrixMatrixDef_2 ι *ᵥ _ = submoduleMatrixMatrixDef_2 φ *ᵥ submoduleMatrixMatrixDef_2 ι' *ᵥ y
        rw [mulVec_mulVec, mulVec_mulVec, ← matrix_eq_lem_2850, ← matrix_eq_lem_2850, matrix_linear_eq_lem_9940])) ▸ m' :), o,
    fun v _ => hg _ (fun ω w x => subset_span (by exact ⟨_, x, c2 ω w, rfl⟩)) v⟩
  have matrix_linear_eq_lem_12938 : ∀ ω' ∈ IsMvpolyPolyExistsPred54 H, ∃ ω ∈ IsMvpolyPolyExistsPred54 D, ω * φ = φ * ω' := fun ω' w' => by
    have b' := complexAnalyticDef_134 _ _ (prod_exists_lem_4 ι').choose_spec (Int.natCast_natAbs _).ge
    obtain ⟨x, σ, x0, s1, s2, witt_subspace_eq_lem_2272⟩ := poly_eq_lem_2 Y.S.hom.1
    obtain ⟨t, t1, t2, -⟩ := (MatrixLinearNs2072.ext Y.S.hom.1 s1).choose_spec H ι' _ _ b'
    obtain ⟨ω, w, e⟩ := hg (((IsTendstoNeZeroPred2 D).toSubmodule.map (ψ.mulVecLin ∘ₗ toLin'.toLinearMap.flip (φ *ᵥ ι' *ᵥ x))).comap t.mulVecLin)
      (fun ω w z => by
      obtain ⟨α, a, a1⟩ := witt_subspace_eq_lem_2272 z
      obtain ⟨α', a', a2⟩ := Y.S.cen.2 α a
      obtain ⟨β, a, a3⟩ := matrix_linear_exists_lem_1260 s₀ b a'
      refine ⟨_, core_arithmetic_le_lem.2 (matrix_det_eq_zero_lem_2 w a), show ψ *ᵥ (ω * β) *ᵥ _ = t *ᵥ _ from ?_⟩
      rw [MatrixLinearNs312.matrix_linear_eq_lem_120 ⟨t1, t2⟩ (c2 ω w), ← a1, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, matrix_linear_eq_lem_662, matrix_linear_eq_lem_662, mulVec_mulVec _ β, ← a3,
        mulVec_mulVec x φ₀, ← a2, ← mulVec_mulVec, ← mulVec_mulVec]) (ω' *ᵥ ι' *ᵥ x)
    have k := computable_eq_lem_108 w' (c2 ω (core_arithmetic_le_lem.1 w))
    refine ⟨ω, core_arithmetic_le_lem.1 w, (c1 ω (core_arithmetic_le_lem.1 w)).trans (congrArg _ (sub_eq_zero.1 (matrix_linear_eq_of_mvpoly_poly_lem_8 b' (fun _ u => (MatrixLinearNs2072.combinatoricsGraphDef_12 u).matrix_linear_mem_lem_14 (MatrixLinearNs2072.combinatoricsGraphDef_12 k)) (by simp)
      ((matrix_linear_eq_zero_lem_170 Y.S.hom.1 (fun z => ⟨_, by rw [Matrix.mul_assoc, b'.2.2.1, ← Matrix.mul_assoc, k, Matrix.mul_assoc]⟩) x0 ?_).trans
        (Matrix.zero_mul _).symm))).symm)⟩
    rw [← mulVec_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_eq_zero]
    exact (e.trans ((MatrixLinearNs312.matrix_linear_eq_lem_120 ⟨t1, t2⟩ w' x).trans (by rw [s2]))).symm
  refine ⟨⟨⟨⟨⟨fun e => Y.S.hom.1.1 (inj_eq_zero_lem_12 Y.S.hom.2.1 (inj_eq_zero_lem_12 b.2.1 (by simp only [← sumDef_200, e, mulVec_zero]))), fun U h => ?_⟩, artinGaloisDef_56.2 inj, hm⟩,
    IsAbsExistsPred156, ⟨fun ω w => ⟨_, c2 ω w, c1 ω w⟩, matrix_linear_eq_lem_12938⟩, q, Y.q0, k⟩, (matrix_linear_eq_lem_3180 Y tt b xl).2, Y.q0, k, p⟩, matrix_linear_eq_lem_9940, complexAnalyticDef_134⟩
  obtain ⟨ρ, r1, r2, matrix_linear_le_lem_238⟩ := matrix_linear_iff_of_submodule_lem_24 (V := U) fun w m k => matrix_inj_eq_lem_8 ((complex_analytic_eq_zero_lem_56 ⟨matrix_linear_mem_lem_1022, fun x _ => h x, fun x m => matrix_linear_mem_of_submodule_lem_100 (U := ⊤)
    (fun a _ x m => submodule_iff_lem_144 (h a x m)) _ matrix_linear_mem_lem_2534 _ (submodule_iff_lem_144 m)⟩ _ (submodule_iff_lem_144 m) (complex_analytic_eq_zero_lem_58 k)).trans (funext fun _ => Rat.cast_zero.symm))
  obtain ⟨ω, w, e⟩ := matrix_linear_eq_lem_12938 ρ fun z => (matrix_linear_le_lem_238 _ (-ad H.L ℚ z) (by rw [matrix_linear_eq_lem_290, mul_neg]) fun u m =>
    ⟨h z u m, by rw [neg_mulVec]; exact neg_mem (h z u m)⟩).symm
  replace e : ∀ u, ω *ᵥ φ *ᵥ u = φ *ᵥ ρ *ᵥ u := fun u => by rw [mulVec_mulVec, e, mulVec_mulVec]
  refine (eq_or_ne ω 0).imp (fun z => eq_bot_iff.2 fun u m => inj ?_) fun z => eq_top_iff.2 fun u _ =>
    inj (inj_eq_lem_78 s w z (by rw [e, e, r2 _ (r1 u)]) : φ *ᵥ ρ *ᵥ u = φ *ᵥ u) ▸ r1 u
  rw [← r2 u m, ← e, z, zero_mulVec, mulVec_zero]

end PureShimura.MatrixLinearNs1676.ArtinGaloisNs1516
