import Proofs.MatrixLinear.PolynomialRingsNs58DiffOnDiff

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.PolynomialRingsNs58
open Matrix Complex MatrixLinearNs2372 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M k : ℕ} {μ : MatrixLinearNs1734 r ℚ} {f : ArtinGaloisNs1088 (g + r) → ℂ} {Q : Set (MatrixLinearNs1734 r ℚ)} {c : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))}

def core_arithmetic_le_lem_90 (o : complexAnalyticDef_96 r) : MatrixLinearNs1734 r ℚ := Matrix.of fun i j => suppCoeffDef o i * suppCoeffDef o j / 2
theorem matrix_linear_eq_lem_3278 (o : complexAnalyticDef_96 r) (S : ArtinGaloisNs1088 r) :
    matrix_linear_eventually_lem_106 (core_arithmetic_le_lem_90 o) S = ex ((fun j => (suppCoeffDef o j : ℂ)) ⬝ᵥ S *ᵥ (fun j => (suppCoeffDef o j : ℂ)) / 2) := by
  change ex _ = _
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_div,
    core_arithmetic_le_lem_90, Matrix.map_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by push_cast; ring
def MatrixLinearProductsNs (μ : MatrixLinearNs1734 r ℚ) : Prop := μ.IsSymm ∧ ∀ Y : MatrixLinearNs1734 r ℝ, Y.PosDef → 0 ≤ (submoduleMatrixMatrixDef_2 μ * Y).trace
theorem matrix_eq_lem_2012 (t : ℚ) (o : complexAnalyticDef_96 r) : MatrixLinearProductsNs ((t * t) • core_arithmetic_le_lem_90 o) := by
  refine ⟨Matrix.IsSymm.ext fun i j => by simp [core_arithmetic_le_lem_90, mul_comm], fun Y h => ?_⟩
  have := h.posSemidef.dotProduct_mulVec_nonneg fun j => (t : ℝ) * suppCoeffDef o j
  refine (half_pos one_pos).le |> fun p => (mul_nonneg p this).trans_eq ?_
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, core_arithmetic_le_lem_90, submoduleMatrixMatrixDef_2,
    Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, star_trivial, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by push_cast; ring
theorem matrix_abs_eq_lem_42 : MatrixLinearNs1280 fun _ => {μ : MatrixLinearNs1734 r ℚ | MatrixLinearProductsNs μ} :=
  ⟨⟨isSymm_zero, fun Y _ => by simp [submoduleMatrixMatrixDef_2]⟩, fun _ _ a h b h' => ⟨h.1.add h'.1, fun Y p => by
    rw [submoduleMatrixMatrixDef_2, Matrix.map_add _ Rat.cast_add, Matrix.add_mul, trace_add]; exact add_nonneg (h.2 Y p) (h'.2 Y p)⟩⟩
theorem matrix_linear_mem_lem_1470 : MatrixLinearNs1280 fun _ => (Set.univ : Set (MatrixLinearNs1734 r ℚ)) := ⟨trivial, fun _ _ _ _ _ _ => trivial⟩

theorem complex_analytic_eq_lem_226 (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) {T : ArtinGaloisNs1088 (g + r)} (h : T ∈ absDef_574 g r) (x : tensorLiouvilleDef_74 g r M) :
    co M T x = convex_measure_eq_lem_120 M (tau_2 T) (polynomial_rings_eq_lem_2610 T *ᵥ fun j => suppCoeffDef x.1 j) x.2 * matrix_linear_eventually_lem_106 (core_arithmetic_le_lem_90 x.1) (matrixLinearDef_1370 T) := by
  rw [matrix_linear_eq_lem_3278]; exact (((mvpoly_poly_eq_lem_1986 g r).1 T h).2.2.2 M x).1
theorem matrix_linear_eq_lem_7618 (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) {T : ArtinGaloisNs1088 (g + r)} (h : T ∈ absDef_574 g r) (x : MatrixLinearNs1568 g M) : co M T (none, x) = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T) x :=
  (((mvpoly_poly_eq_lem_1986 g r).1 T h).2.2.2 M (none, x)).2
theorem MatrixLinearNs44.matrix_linear_eq_lem_5584 (H : MatrixLinearNs44) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) {S : ArtinGaloisNs1088 r} (hS : S.IsSymm) :
    polynomial_rings_eq_lem_2610 (T + IsMatrixCoeffMatrixEqZeroPred g S) = polynomial_rings_eq_lem_2610 T := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep hT
  rw [← H.convex_measure_eq_lem_7214 hτ v hs, H.matrix_linear_eq_lem_10856 hτ v hs, H.matrix_linear_eq_lem_10856 hτ v (hs.add hS)]
theorem norm_le_lem_492 (G : CoreArithmeticNs3170 g M c 𝒯) : ∃ δ : ℝ, 0 < δ ∧ ∀ τ : ArtinGaloisNs1088 g, CombinatoricsGraphNs10 c τ → δ ≤ ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ :=
  let ⟨_, δ, p, h⟩ := G.base.decay
  ⟨δ, p, fun τ a => let ⟨i, b⟩ := (h τ a).1; b.trans (norm_le_pi_norm _ i)⟩

theorem matrix_abs_exists_lem_22 (H : MatrixLinearNs44) (G : CoreArithmeticNs3170 g M c 𝒯) {C : ℝ} (p : 0 ≤ C) (h : ∀ γ, MatrixLinearNs1276 γ → ∀ T, IsSubmoduleMatrixAbsLePred c T →
    ‖f (arithmeticAction γ.1 T)‖ ^ 2 ≤ ‖(den γ.1 T).det‖ ^ k * (C * ‖matrix_linear_eventually_lem_106 μ (matrixLinearDef_1370 T)‖) ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ absDef_574 g r, ‖f T‖ ≤ C * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T)‖ ^ k * ‖matrix_linear_eventually_lem_106 μ (matrixLinearDef_1370 T)‖ := by
  obtain ⟨δ, d0, hd⟩ := norm_le_lem_492 G
  refine ⟨C / δ ^ k, by positivity, fun T t => ?_⟩
  obtain ⟨γ, a, b⟩ := (H.abelian_heights_eq_lem_2914 g r).2.2.2.2.2.2 c G.red.2 T t
  have e := H.linear_recurrence_eq_lem_954 a (MatrixLinearNs1276.core_arithmetic_eq_lem_90 a) t
  rw [inv_mul_cancel, PolynomialRingsNs244.core_arithmetic_eq_lem_248 H.sqrtNormIntegralDef] at e
  have h1 := h _ (MatrixLinearNs1276.core_arithmetic_eq_lem_90 a) _ b
  have h2 := H.det_norm_eq_lem_20 G.polynomial_rings_prop_lem_952 (MatrixLinearNs1276.core_arithmetic_eq_lem_90 a) b.1 k
  rw [← e] at h1 h2
  rw [matrix_exp_norm_le_lem, H.matrix_linear_eq_lem_7178 a t, ← matrix_exp_norm_le_lem] at h1
  have h3 : δ ^ (2 * k) ≤ ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 (arithmeticAction γ.1 T))‖ ^ (2 * k) := pow_le_pow_left₀ d0.le (hd _ b.2.1) _
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h1.trans ?_)
  rw [mul_pow, mul_pow, mul_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm k, h2, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm _ (C ^ 2), mul_assoc]
  gcongr

theorem matrix_linear_eq_lem_2390 (H : MatrixLinearNs44) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (G : CoreArithmeticNs3170 g M c 𝒯) (coreArithmeticDef_2492 : DetStruct g r M 𝒯) (x : tensorLiouvilleDef_74 g r M) :
    SchemesCurvesNs410 M 1 (core_arithmetic_le_lem_90 x.1) fun T => co M T x := by
  refine ⟨fun T t => (((mvpoly_poly_eq_lem_1986 g r).1 _ t).2.2.1 _).differentiableAt.differentiableWithinAt, fun T t S s => ?_, ?_⟩
  · obtain ⟨a, b, d, -⟩ := H.artin_galois_exists_lem_268 t s
    rw [complex_analytic_eq_lem_226 mvpoly_poly_eq_lem_1986 a, complex_analytic_eq_lem_226 mvpoly_poly_eq_lem_1986 t, b, d, H.matrix_linear_eq_lem_5584 t s, matrix_eq_lem_1172]; ring
  · obtain ⟨C, c0, hC⟩ := G.low
    obtain ⟨e, e0, mvpolyPolyDef_182⟩ := coreArithmeticDef_2492.mono
    refine matrix_abs_exists_lem_22 H G c0.le fun γ a T t => ?_
    obtain ⟨π, ζ, z, -, h⟩ := mvpolyPolyDef_182 γ a
    obtain ⟨s, s1, s2⟩ := h T t.1
    have := s2 (x.1, (π x.1).symm x.2)
    simp only [Equiv.apply_symm_apply, Prod.mk.eta] at this
    have n1 : ‖ζ (x.1, (π x.1).symm x.2)‖ = 1 := norm_eq_one_of_pow_eq_one (z _) e0.ne'
    have polynomial_rings_not_lem_24 : ‖s‖ ^ 2 = ‖(den γ.1 T).det‖ := (pow_left_inj₀ (by positivity) (norm_nonneg _) e0.ne').1 (by
      rw [← pow_mul, ← norm_pow, s1, norm_pow])
    rw [this, norm_mul, norm_mul, n1, mul_one, mul_pow, polynomial_rings_not_lem_24, pow_one, complex_analytic_eq_lem_226 mvpoly_poly_eq_lem_1986 t.1, norm_mul]
    gcongr
    exact (norm_le_pi_norm _ _).trans (hC _ t.2.1 _).2

theorem SchemesCurvesNs410.sum_eq_lem_32 (H : MatrixLinearNs44) (mvpolyPolyDef_720 : IsMatrixNormExistsPred10) (l : ConvexMeasureCellNs8 g M 𝒯) {Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + r))} (h : SchemesCurvesNs410 M (2 * k) μ f) (p : MatrixLinearProductsNs μ)
    (i : MatrixLinearNs92 Γ k f) : MatrixStruct34 Γ k μ f := by
  refine ⟨h.artin_galois_prop_lem_1672, i, h.idx, fun γ a c c0 => ?_⟩
  obtain ⟨C, C0, b⟩ := h.IsMvpolyPolyCardExistsPred10
  choose D hD using fun x : MatrixLinearNs1568 g M => mvpolyPolyDef_720 g (fun i => ((x i : ℕ) : ℚ) / M) c c0
  refine ⟨C * ‖D‖ ^ (2 * k), fun T t mvpolyPolyIdealDef_138 => (b _ (H.mvpoly_poly_val_exists_lem_10 a t)).trans ?_⟩
  have n1 : ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T)‖ ≤ ‖D‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x =>
    (hD x _ t.2 (by
      convert mvpolyPolyIdealDef_138.submatrix (Fin.castAdd r) using 1
      ext i j; simp [Matrix.one_apply])).trans ((le_abs_self _).trans (norm_le_pi_norm D x))
  have sg : T ∈ absDef_314 (g + r) := ⟨t.1, by simpa using (PosDef.one.smul c0).add_posSemidef mvpolyPolyIdealDef_138⟩
  have polynomial_rings_not_lem_24 : ‖matrix_linear_eventually_lem_106 μ (matrixLinearDef_1370 (arithmeticAction γ.1 T))‖ ≤ 1 := by
    rw [matrix_exp_norm_le_lem, H.matrix_linear_eq_lem_7178 a t, Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (by positivity) (p.2 _ (((H.abelian_heights_eq_lem_2914 g r).1 T t).2.2.1.1 sg))
  rw [H.det_norm_eq_lem_20 l a t, mul_comm (‖_‖ ^ k), ← mul_assoc]
  exact (mul_le_of_le_one_right (by positivity) polynomial_rings_not_lem_24).trans (by gcongr)

theorem convex_measure_le_lem_2714 {l m n : Type} [Fintype m] (A : Matrix l m ℝ) (B : Matrix m n ℂ) : (matrixMatrixDef_14 A * B).map im = A * B.map im := by
  ext i j; simp [matrixMatrixDef_14, Matrix.mul_apply, im_sum]
theorem matrix_linear_prop_of_matrix_lem_100 {P : Matrix (Fin g) (Fin g) ℝ} (h : P.PosSemidef) (a : Matrix (Fin g) (Fin r) ℝ) :
    (fromBlocks P (-(P * a)) (-(aᵀ * P)) (aᵀ * (P * a))).PosSemidef := by
  have := h.conjTranspose_mul_mul_same (fromCols (1 : Matrix (Fin g) (Fin g) ℝ) (-a))
  rw [conjTranspose_eq_transpose_of_trivial, transpose_fromCols, fromRows_mul, fromRows_mul_fromCols] at this
  simpa [Matrix.mul_assoc] using this
theorem matrix_linear_eq_lem_1060 {τ : ArtinGaloisNs1088 g} (c0 : 0 < c) (h : CombinatoricsGraphNs10 c τ) (v : MatrixLinearNs2262 g r ℝ) (s : ArtinGaloisNs1088 r)
    (hs : s.map im = (c ^ 2 / 2) • 1 + c ^ 2 • (v.toRows₂ᵀ * v.toRows₂)) :
    ((IsConvexMeasureExistsPred2 τ v s).map im - (c ^ 2 / 2) • (1 : Matrix (Fin (g + r)) (Fin (g + r)) ℝ)).PosSemidef := by
  have artinGaloisDef_1116 : (τ.map im)ᵀ = τ.map im := h.1.1.map _
  have p1 : (τ.map im - c ^ 2 • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (h.1.2.1.sub (by simp [Matrix.IsHermitian])) fun x => ?_
    rw [Matrix.sub_mulVec, dotProduct_sub, star_trivial, sub_nonneg, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, sq, mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ c0.le) (h.2.2.2.1 x)
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by rw [← sq]; exact mul_le_mul_of_nonneg_right (h.2.1 i) (sq_nonneg _)
  have z : (matrixDef_792 τ * matrixMatrixDef_14 v).map im = -(τ.map im * v.toRows₂) := by
    ext i j
    simp [matrixDef_792, matrixMatrixDef_14, Matrix.mul_apply, im_sum, Fintype.sum_sum_type, Matrix.one_apply, apply_ite im, toRows₂]
  rw [IsConvexMeasureExistsPred2]
  generalize matrixDef_792 τ * matrixMatrixDef_14 v = Z at z ⊢
  generalize v.toRows₂ = a at z hs ⊢
  have w : (s - (2 : ℂ)⁻¹ • ((matrixMatrixDef_14 a)ᵀ * Z + Zᵀ * matrixMatrixDef_14 a)).map im = s.map im + aᵀ * (τ.map im * a) := by
    have x : ((matrixMatrixDef_14 a)ᵀ * Z).map im = -(aᵀ * (τ.map im * a)) := by
      rw [← Matrix.mul_neg, ← z]; exact convex_measure_le_lem_2714 aᵀ _
    have b := congrArg transpose x
    rw [← transpose_map, transpose_mul, transpose_transpose, transpose_neg, transpose_mul, transpose_mul, artinGaloisDef_1116,
      transpose_transpose, Matrix.mul_assoc] at b
    ext i j
    have a' := congrFun (congrFun x i) j
    have b' := congrFun (congrFun b i) j
    simp only [Matrix.map_apply, Matrix.neg_apply] at a' b'
    simp [a', b']; ring
  have p2 := (matrix_linear_prop_of_matrix_lem_100 p1 a).add ((matrix_linear_prop_of_matrix_lem_100 PosSemidef.one ((2 : ℝ) • a)).smul (show (0 : ℝ) ≤ c ^ 2 / 2 by positivity))
  convert p2.submatrix finSumFinEquiv.symm using 1
  rw [reindex_apply, ← submatrix_map, fromBlocks_map, transpose_map, z, w, hs,
    ← submatrix_one_equiv finSumFinEquiv.symm, ← fromBlocks_one]
  refine congrArg (fun A : Matrix (Fin g ⊕ Fin r) (Fin g ⊕ Fin r) ℝ => A.submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
    (a₁ := fromBlocks _ _ _ _ - (c ^ 2 / 2) • fromBlocks 1 0 0 1) ?_
  simp only [fromBlocks_smul, fromBlocks_add, sub_eq_add_neg, fromBlocks_neg, fromBlocks_inj, transpose_neg,
    transpose_smul, transpose_mul, artinGaloisDef_1116, Matrix.one_mul, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> module

def polynomialRingsDef_766 (c : ℝ) (v : MatrixLinearNs2262 g r ℝ) : ArtinGaloisNs1088 r := I • matrixMatrixDef_14 ((c ^ 2 / 2) • 1 + c ^ 2 • (v.toRows₂ᵀ * v.toRows₂))
theorem matrix_linear_eq_lem_9586 (c : ℝ) (v : MatrixLinearNs2262 g r ℝ) : (polynomialRingsDef_766 c v).IsSymm :=
  have : (v.toRows₂ᵀ * v.toRows₂).IsSymm := by rw [Matrix.IsSymm, transpose_mul, transpose_transpose]
  (matrix_eq_zero_lem_192 ((isSymm_one.smul (c ^ 2 / 2)).add (this.smul (c ^ 2)))).smul I
theorem abs_le_lem_354 (c : ℝ) (v : MatrixLinearNs2262 g r ℝ) : (polynomialRingsDef_766 c v).map im = (c ^ 2 / 2) • 1 + c ^ 2 • (v.toRows₂ᵀ * v.toRows₂) := by
  unfold polynomialRingsDef_766
  generalize (c ^ 2 / 2) • (1 : MatrixLinearNs1734 r ℝ) + c ^ 2 • (v.toRows₂ᵀ * v.toRows₂) = Y
  ext i j; simp [matrixMatrixDef_14]
theorem witt_subspace_le_lem_192 (c : ℝ) {v : MatrixLinearNs2262 g r ℝ} (h : ∀ i j, |v i j| ≤ 1) (i j) : |((-polynomialRingsDef_766 c v) i j).im| ≤ c ^ 2 / 2 + c ^ 2 * g := by
  have u : |(v.toRows₂ᵀ * v.toRows₂) i j| ≤ g := by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (1 : ℝ) fun l _ => ?_).trans (by simp))
    rw [abs_mul]; exact mul_le_one₀ (h _ _) (abs_nonneg _) (h _ _)
  have w : |(1 : MatrixLinearNs1734 r ℝ) i j| ≤ 1 := by rw [Matrix.one_apply]; split_ifs <;> simp
  have e : (polynomialRingsDef_766 c v i j).im = _ := congrFun (congrFun (abs_le_lem_354 c v) i) j
  rw [Matrix.neg_apply, neg_im, abs_neg, e, Matrix.add_apply]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;>
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity)]
  exacts [mul_le_of_le_one_right (by positivity) w, mul_le_mul_of_nonneg_left u (by positivity)]

theorem matrix_linear_prop_lem_2574 (H : MatrixLinearNs44) (G : CoreArithmeticNs3170 g M c 𝒯) {Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + r))} (hΓ : IsMatrixLinearExistsPred32 Γ)
    (h : MatrixStruct34 Γ k μ f) : SchemesCurvesNs410 M (2 * k) μ f := by
  obtain ⟨N, MatrixLinearNs996, hN⟩ := hΓ.2
  obtain ⟨G₀, mvpolyPolyAbsDef_50, IsMvpolyPolyCoeffEventuallyPred⟩ := abelian_heights_eq_lem_8 (g := g) (r := r) N MatrixLinearNs996 MatrixLinearNs1276
  have c0 := G.red.1
  have : ∀ γ : IsMultiplicativeSpectrumPoint (g + r), ∃ C : ℝ, MatrixLinearNs1276 γ → ∀ T ∈ absDef_574 g r,
      (T.map im - (c ^ 2 / 2) • (1 : Matrix (Fin (g + r)) (Fin (g + r)) ℝ)).PosSemidef →
        ‖f (arithmeticAction γ.1 T)‖ ≤ C * ‖(den γ.1 T).det‖ ^ k := fun γ => by
    by_cases a : MatrixLinearNs1276 γ
    · exact (h.bdd γ a _ (by positivity)).imp fun _ b _ => b
    · exact ⟨0, fun b => absurd b a⟩
  choose C hC using this
  obtain ⟨B, hB⟩ := (mvpolyPolyAbsDef_50.image C).bddAbove
  obtain ⟨E, PolynomialRingsNs1206, hE⟩ : ∃ E : ℝ, 0 ≤ E ∧ ∀ v : MatrixLinearNs2262 g r ℝ, (∀ i j, |v i j| ≤ 1) → ‖matrix_linear_eventually_lem_106 μ (-polynomialRingsDef_766 c v)‖ ≤ E :=
    ⟨_, (Real.exp_pos _).le, fun v a => exp_norm_abs_le_lem_46 μ _ (witt_subspace_le_lem_192 c a)⟩
  refine ⟨h.holo, h.index, matrix_abs_exists_lem_22 H G (mul_nonneg (abs_nonneg B) PolynomialRingsNs1206) fun γ a T t => ?_⟩
  obtain ⟨γ', x, y, -, z⟩ := IsMvpolyPolyCoeffEventuallyPred γ a
  have ε := MatrixLinearNs1276.mul a (MatrixLinearNs1276.core_arithmetic_eq_lem_90 y)
  obtain ⟨η, rfl⟩ : ∃ η, γ = η * γ' := ⟨_, (inv_mul_cancel_right _ _).symm⟩
  rw [mul_inv_cancel_right] at z ε
  obtain ⟨t, matrix_linear_exists_lem_470, bv, -⟩ := t
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep t
  rw [H.matrix_linear_mem_lem_1160 hτ v hs] at matrix_linear_exists_lem_470
  rw [H.matrix_linear_eq_lem_10856 hτ v hs] at bv
  have coreArithmeticDef_2286 := hs.add (matrix_linear_eq_lem_9586 c v).neg
  have m := H.convex_measure_mem_lem_12 hτ v (matrix_linear_eq_lem_9586 c v)
  have b := (hC γ' y _ m (matrix_linear_eq_lem_1060 c0 matrix_linear_exists_lem_470 _ _ (abs_le_lem_354 c v))).trans (mul_le_mul_of_nonneg_right
    ((hB ⟨γ', x, rfl⟩).trans (le_abs_self B)) (pow_nonneg (norm_nonneg _) k))
  have linear_recurrence_eq_lem_486 := (H.artin_galois_exists_lem_268 m coreArithmeticDef_2286).2.2.2 γ' y
  rw [← H.convex_measure_eq_lem_7214 hτ v (matrix_linear_eq_lem_9586 c v), show polynomialRingsDef_766 c v + (s + -polynomialRingsDef_766 c v) = s by abel] at linear_recurrence_eq_lem_486
  have linear_recurrence_eq_lem_500 : f _ = matrix_linear_eventually_lem_106 μ _ * _ := h.index _ (H.mvpoly_poly_val_exists_lem_10 y m) _ coreArithmeticDef_2286
  rw [← linear_recurrence_eq_lem_486.1, matrix_eq_lem_1172] at linear_recurrence_eq_lem_500
  rw [← linear_recurrence_eq_lem_486.2] at b
  rw [mul_comm 2 k, pow_mul, ← mul_pow, H.matrix_linear_eq_lem_4888 hτ v hs]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [H.linear_recurrence_eq_lem_954 y ε t, H.det_eq_lem_2 y ε t, h.inv _ (hN _ ε z) _ (H.mvpoly_poly_val_exists_lem_10 y t), linear_recurrence_eq_lem_500]
  simp only [norm_mul, norm_pow, mul_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left (hE v bv) (norm_nonneg _)) b (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) PolynomialRingsNs1206)) (pow_nonneg (norm_nonneg _) k)).trans_eq (by ring)

theorem abs_eq_zero_lem_416 (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (matrixDef_896 : IsDiffOnDiffMatrixLePred) (G : CoreArithmeticNs3170 g M c 𝒯) (coreArithmeticDef_2492 : DetStruct g r M 𝒯) (h : f ∈ CoreArithmeticNs3754 g M k Q)
    (hom : ∀ T ∈ absDef_574 g r, ∀ T' ∈ absDef_574 g r, ∀ s : ℂ, co M T' = s • co M T → f T' = s ^ k * f T) :
    F.Closed2 (absDef_574 g r) (F.polynomial_rings_iff_lem_218 (co M)) {T ∈ absDef_574 g r | f T = 0} := by
  obtain ⟨D, matrixLinearDef_1292⟩ := coreArithmeticDef_2492.submodule_mem_lem_284
  obtain ⟨u, w, -, rfl⟩ := supp_sum_mem_lem_4 h
  choose C C0 hC using fun μ => (w μ).IsMvpolyPolyCardExistsPred10
  choose N hN using fun μ : MatrixLinearNs1734 r ℚ => exists_nat_ge (2 * Real.pi * (∑ i, ∑ j, |(μ i j : ℝ)|) * D)
  refine matrixDef_896 g r M c 𝒯 G _ k (∑ μ ∈ u.support, N μ) (∑ μ ∈ u.support, C μ) ?_ hom fun T t U hU X x a b => ?_
  · simp only [Finset.sum_apply]
    exact DifferentiableOn.fun_sum fun μ _ => (w μ).artin_galois_prop_lem_1672
  · rw [Finset.sum_apply, Finset.sum_mul, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun μ hμ => (hC μ T t).trans ?_
    have n1 : ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T)‖ ≤ ‖co M T‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
      matrix_linear_eq_lem_7618 mvpoly_poly_eq_lem_1986 t i ▸ norm_le_pi_norm (co M T) _
    have x1 : 1 ≤ X := one_le_two.trans x
    have polynomial_rings_not_lem_24 : ‖matrix_linear_eventually_lem_106 μ (matrixLinearDef_1370 T)‖ ≤ X ^ ∑ μ ∈ u.support, N μ := by
      refine (exp_norm_abs_le_lem_46 μ _ (matrixLinearDef_1292 T t U hU X x a b)).trans (le_trans ?_
        (pow_le_pow_right₀ x1 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hμ)))
      rw [← Real.exp_log (pow_pos (one_pos.trans_le x1) _), Real.log_pow, ← mul_assoc]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hN μ) (Real.log_nonneg x1))
    have := C0 μ
    rw [mul_right_comm]
    gcongr

theorem wt (H : MatrixLinearNs44) (st : IsMvpolyPolyExistsPred148) (l : ConvexMeasureCellNs8 g M 𝒯) {θ : ArtinGaloisNs1088 (g + r) → tensorLiouvilleDef_74 g r M → ℂ}
    (h0 : ∀ T ∈ absDef_574 g r, ∀ x, θ T (none, x) = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T) x) : ∃ e, 0 < e ∧ ∀ γ, MatrixLinearNs1276 γ →
      (∀ T ∈ absDef_574 g r, ConvexMeasureNs1122 (θ T) (θ (arithmeticAction γ.1 T))) → ∀ T ∈ absDef_574 g r, ∀ s, θ (arithmeticAction γ.1 T) = s • θ T →
        s ^ (2 * e) = (den γ.1 T).det ^ e := by
  obtain ⟨e, e0, -, h⟩ := st g M 𝒯 l
  refine ⟨e, e0, fun γ a p T t s hs => ?_⟩
  obtain ⟨γ₀, b, c, d⟩ := H.matrix_linear_exists_lem_22 a
  have k : ∀ T ∈ absDef_574 g r, ∀ s : ℂ, θ (arithmeticAction γ.1 T) = s • θ T → matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ₀.1 (tau_2 T)) = s • matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T) :=
    fun T t s hs => funext fun x => by rw [← H.matrix_eq_lem_1976 d t, ← h0 _ (H.mvpoly_poly_val_exists_lem_10 a t), hs, Pi.smul_apply, h0 T t]; rfl
  have m : γ₀ ∈ artin_galois_exists_of_submodule_lem g M := ((H.a2 g M 𝒯 l).1 γ₀).2 fun τ hτ => by
    obtain ⟨s, x, y⟩ := p _ (H.convex_measure_mem_lem_12 hτ 0 isSymm_zero)
    have := k _ (H.convex_measure_mem_lem_12 hτ 0 isSymm_zero) s y
    rw [H.matrix_linear_mem_lem_1160 hτ 0 isSymm_zero] at this
    exact ⟨s, x, this⟩
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ((H.a2 g M 𝒯 l).2.2.2.1 (tau_2 T) t.2)
  have := (h 1 (X x) (isHomogeneous_X _ _)).inv γ₀ m (tau_2 T) t.2
  simp only [eval_X, k T t s hs, Pi.smul_apply, smul_eq_mul, mul_pow, mul_one] at this
  rw [H.core_arithmetic_eq_lem_76 d]
  exact mul_right_cancel₀ (pow_ne_zero _ hx) this

end OptimalSubvarieties.PolynomialRingsNs58
