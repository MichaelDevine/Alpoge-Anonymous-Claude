import Proofs.MatrixLinear.PolynomialRingsNs58CoreArithmeticLe

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.PolynomialRingsNs58
open Matrix Complex MatrixLinearNs2372 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M k : ℕ} {μ : MatrixLinearNs1734 r ℚ} {f : ArtinGaloisNs1088 (g + r) → ℂ} {c : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))}

theorem matrix_linear_eq_lem_3008 {κ : Type} {x y : κ → ℂ} (h : ConvexMeasureNs1122 x y) : ConvexMeasureNs1122 y x :=
  let ⟨s, a, b⟩ := h; ⟨s⁻¹, inv_ne_zero a, by rw [b, inv_smul_smul₀ a]⟩
theorem matrix_linear_eq_lem_12252 {κ : Type} {x y z : κ → ℂ} (h : ConvexMeasureNs1122 x y) (h' : ConvexMeasureNs1122 y z) : ConvexMeasureNs1122 x z :=
  let ⟨s, a, b⟩ := h; let ⟨t, c, d⟩ := h'; ⟨t * s, mul_ne_zero c a, by rw [d, b, mul_smul]⟩
theorem MatrixLinearNs44.linear_recurrence_eq_lem_872 (H : MatrixLinearNs44) {γ : IsMultiplicativeSpectrumPoint (g + r)} {T : ArtinGaloisNs1088 (g + r)} (a : MatrixLinearNs1276 γ) (t : T ∈ absDef_574 g r) :
    arithmeticAction γ.1 (arithmeticAction γ⁻¹.1 T) = T ∧ arithmeticAction γ⁻¹.1 (arithmeticAction γ.1 T) = T :=
  ⟨by rw [← H.linear_recurrence_eq_lem_954 (MatrixLinearNs1276.core_arithmetic_eq_lem_90 a) a t, mul_inv_cancel, PolynomialRingsNs244.core_arithmetic_eq_lem_248 H.sqrtNormIntegralDef],
    by rw [← H.linear_recurrence_eq_lem_954 a (MatrixLinearNs1276.core_arithmetic_eq_lem_90 a) t, inv_mul_cancel, PolynomialRingsNs244.core_arithmetic_eq_lem_248 H.sqrtNormIntegralDef]⟩
def polynomial_rings_exists_lem (H : MatrixLinearNs44) {κ : Type} (θ : ArtinGaloisNs1088 (g + r) → κ → ℂ) : Subgroup (IsMultiplicativeSpectrumPoint (g + r)) where
  carrier := {γ | MatrixLinearNs1276 γ ∧ ∀ T ∈ absDef_574 g r, ConvexMeasureNs1122 (θ T) (θ (arithmeticAction γ.1 T))}
  one_mem' := ⟨MatrixLinearNs1276.mvpoly_poly_eq_lem, fun T _ => by rw [PolynomialRingsNs244.core_arithmetic_eq_lem_248 H.sqrtNormIntegralDef]; exact combinatorics_graph_eq_lem_5790 _⟩
  mul_mem' := fun a b => ⟨MatrixLinearNs1276.mul a.1 b.1, fun T t => by
    rw [H.linear_recurrence_eq_lem_954 b.1 a.1 t]; exact matrix_linear_eq_lem_12252 (b.2 T t) (a.2 _ (H.mvpoly_poly_val_exists_lem_10 b.1 t))⟩
  inv_mem' := fun a => ⟨MatrixLinearNs1276.core_arithmetic_eq_lem_90 a.1, fun T t => matrix_linear_eq_lem_3008 (by
    have := a.2 _ (H.mvpoly_poly_val_exists_lem_10 (MatrixLinearNs1276.core_arithmetic_eq_lem_90 a.1) t); rwa [(H.linear_recurrence_eq_lem_872 a.1 t).1] at this)⟩
theorem polynomial_rings_exists_lem_764 {G : Type} [Group G] {Γ Γ₁ : Subgroup G} {S : Set G} (f : S.Finite) (h : ∀ γ ∈ Γ, ∃ δ ∈ S, δ⁻¹ * γ ∈ Γ₁) :
    ∃ S : Set G, S.Finite ∧ ∀ γ ∈ Γ, ∃ γ' ∈ S, γ' ∈ Γ ∧ γ'⁻¹ * γ ∈ Γ₁ := by
  have : ∀ δ : G, ∃ γ' ∈ Γ, ∀ γ ∈ Γ, δ⁻¹ * γ ∈ Γ₁ → δ⁻¹ * γ' ∈ Γ₁ := fun δ => by
    by_cases e : ∃ γ ∈ Γ, δ⁻¹ * γ ∈ Γ₁
    · exact e.imp fun _ a => ⟨a.1, fun _ _ _ => a.2⟩
    · exact ⟨1, Γ.one_mem, fun γ a b => absurd ⟨γ, a, b⟩ e⟩
  choose u a b using this
  refine ⟨_, f.image u, fun γ m => ?_⟩
  obtain ⟨δ, x, y⟩ := h γ m
  exact ⟨_, ⟨δ, x, rfl⟩, a δ, by simpa [mul_assoc] using Γ₁.mul_mem (Γ₁.inv_mem (b δ γ m y)) y⟩

def matrixDef_798 (g : ℕ) (t : ℚ) (i : Fin (g + r)) : ℂ := Sum.elim (fun _ => 1) (fun _ => (t : ℂ)) (finSumFinEquiv.symm i)
def matrix_linear_eq_of_mvpoly_poly_lem_4 (t : ℚ) (T : ArtinGaloisNs1088 (g + r)) : ArtinGaloisNs1088 (g + r) := Matrix.of fun i j => matrixDef_798 g t i * matrixDef_798 g t j * T i j
theorem artin_galois_eq_lem_4952 {m n : Type} (t : ℝ) (A : Matrix m n ℝ) : matrixMatrixDef_14 (t • A) = (t : ℂ) • matrixMatrixDef_14 A := by ext i j; simp [matrixMatrixDef_14]
theorem polynomial_rings_eq_of_matrix_lem_24 {m n : Type} (t : ℚ) (A : Matrix m n ℚ) : submoduleMatrixMatrixDef_2 (t • A) = (t : ℝ) • submoduleMatrixMatrixDef_2 A := by ext i j; simp [submoduleMatrixMatrixDef_2]
theorem polynomial_rings_eq_lem_1258 (t : ℚ) (τ : ArtinGaloisNs1088 g) (v : MatrixLinearNs2262 g r ℝ) (s : ArtinGaloisNs1088 r) :
    matrix_linear_eq_of_mvpoly_poly_lem_4 t (IsConvexMeasureExistsPred2 τ v s) = IsConvexMeasureExistsPred2 τ ((t : ℝ) • v) (((t * t : ℚ) : ℂ) • s) := by
  have e : ((t : ℝ) • v).toRows₂ = (t : ℝ) • v.toRows₂ := rfl
  simp only [IsConvexMeasureExistsPred2, e, artin_galois_eq_lem_4952, Matrix.mul_smul, Matrix.smul_mul, transpose_smul]
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  simp only [matrix_linear_eq_of_mvpoly_poly_lem_4, matrixDef_798, Matrix.of_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j <;> simp
  ring
theorem polynomial_rings_eq_lem_7350 {t u : ℚ} (h : t * u = 1) (T : ArtinGaloisNs1088 (g + r)) : matrix_linear_eq_of_mvpoly_poly_lem_4 t (matrix_linear_eq_of_mvpoly_poly_lem_4 u T) = T := by
  have : ∀ i : Fin (g + r), matrixDef_798 g t i * matrixDef_798 g u i = 1 := fun i => by
    unfold matrixDef_798; rcases finSumFinEquiv.symm i with i | i <;> simp [← Rat.cast_mul, h]
  ext i j
  simp only [matrix_linear_eq_of_mvpoly_poly_lem_4, Matrix.of_apply]
  linear_combination (matrixDef_798 g t j * matrixDef_798 g u j * T i j) * this i + T i j * this j
theorem polynomial_rings_eq_lem_6282 (t : ℚ) (μ : MatrixLinearNs1734 r ℚ) (S : ArtinGaloisNs1088 r) : matrix_linear_eventually_lem_106 μ ((t : ℂ) • S) = matrix_linear_eventually_lem_106 (t • μ) S := by
  have : (t • μ).map (Rat.cast : ℚ → ℂ) = (t : ℂ) • μ.map Rat.cast := by ext i j; simp
  rw [matrix_linear_eventually_lem_106, matrix_linear_eventually_lem_106, this, Matrix.mul_smul, Matrix.smul_mul]
theorem MatrixLinearNs44.polynomial_rings_mem_lem_494 (H : MatrixLinearNs44) (t : ℚ) {T : ArtinGaloisNs1088 (g + r)} (h : T ∈ absDef_574 g r) : matrix_linear_eq_of_mvpoly_poly_lem_4 t T ∈ absDef_574 g r ∧ tau_2 (matrix_linear_eq_of_mvpoly_poly_lem_4 t T) = tau_2 T ∧
    matrixLinearDef_1370 (matrix_linear_eq_of_mvpoly_poly_lem_4 t T) = ((t * t : ℚ) : ℂ) • matrixLinearDef_1370 T ∧ matrix_linear_eq_of_mvpoly_poly_lem_4 t T = pull (t • 1) T ∧
    ∀ S, matrix_linear_eq_of_mvpoly_poly_lem_4 t (T + IsMatrixCoeffMatrixEqZeroPred g S) = matrix_linear_eq_of_mvpoly_poly_lem_4 t T + IsMatrixCoeffMatrixEqZeroPred g (((t * t : ℚ) : ℂ) • S) := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep h
  have witt_subspace_eq_lem_336 : matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 (1 : MatrixLinearNs1734 r ℚ)) = 1 ∧ submoduleMatrixMatrixDef_2 (1 : MatrixLinearNs1734 r ℚ) = 1 := by simp [matrixMatrixDef_14, submoduleMatrixMatrixDef_2]
  rw [pull, polynomial_rings_eq_lem_1258, H.matrix_linear_mem_lem_1160 hτ v hs, H.matrix_linear_eq_lem_10856 hτ v hs, H.matrix_linear_eq_lem_4888 hτ v hs]
  refine ⟨H.convex_measure_mem_lem_12 hτ _ (hs.smul _), H.matrix_linear_mem_lem_1160 hτ _ (hs.smul _), H.matrix_linear_eq_lem_4888 hτ _ (hs.smul _), ?_, fun S => ?_⟩
  · rw [polynomial_rings_eq_of_matrix_lem_24, artin_galois_eq_lem_4952, witt_subspace_eq_lem_336.1, witt_subspace_eq_lem_336.2]; simp [smul_smul]
  · rw [← H.convex_measure_eq_lem_7214 hτ v hs, polynomial_rings_eq_lem_1258, smul_add, H.convex_measure_eq_lem_7214 hτ _ (hs.smul _)]
theorem SchemesCurvesNs410.matrix_linear_eq_of_mvpoly_poly_lem_4 (H : MatrixLinearNs44) (t : ℚ) (h : SchemesCurvesNs410 M k μ f) : SchemesCurvesNs410 M k ((t * t) • μ) fun T => f (matrix_linear_eq_of_mvpoly_poly_lem_4 t T) := by
  obtain ⟨C, p, b⟩ := h.IsMvpolyPolyCardExistsPred10
  refine ⟨h.artin_galois_prop_lem_1672.comp (f := fun (T : Fin (g + r) → Fin (g + r) → ℂ) i j => matrixDef_798 g t i * matrixDef_798 g t j * T i j)
    (by fun_prop) fun T a => (H.polynomial_rings_mem_lem_494 t a).1, fun T a S s => ?_, C, p, fun T a => ?_⟩
  · rw [(H.polynomial_rings_mem_lem_494 t a).2.2.2.2, h.idx _ (H.polynomial_rings_mem_lem_494 t a).1 _ (s.smul _), polynomial_rings_eq_lem_6282]
  · have := b _ (H.polynomial_rings_mem_lem_494 t a).1
    rwa [(H.polynomial_rings_mem_lem_494 t a).2.1, (H.polynomial_rings_mem_lem_494 t a).2.2.1, polynomial_rings_eq_lem_6282] at this
theorem MatrixLinearNs44.polynomial_rings_eq_lem_7184 (H : MatrixLinearNs44) (t : ℚ) {γ : IsMultiplicativeSpectrumPoint (g + r)} {γ₀ b c} (d : CoreArithmeticNs518 γ γ₀ b c) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g)
    (v : MatrixLinearNs2262 g r ℝ) {s : ArtinGaloisNs1088 r} (hs : s.IsSymm) : matrix_linear_eq_of_mvpoly_poly_lem_4 t (arithmeticAction γ.1 (IsConvexMeasureExistsPred2 τ v s)) = IsConvexMeasureExistsPred2 (arithmeticAction γ₀.1 τ)
      (toR (combinatoricsGraphDef_32 γ₀.1) * ((t : ℝ) • v) + submoduleMatrixMatrixDef_2 (t • matrixLinearDef_836 b))
      (((t * t : ℚ) : ℂ) • s + matrixMatrixDef_14 (mvpolyPolyDef_12 (combinatoricsGraphDef_32 γ₀.1) (t • matrixLinearDef_836 b) ((t * t) • c) ((t : ℝ) • v))) := by
  rw [H.polynomial_rings_mem_lem_434 hτ v hs d, polynomial_rings_eq_lem_1258, smul_add, smul_add, polynomial_rings_eq_of_matrix_lem_24, Matrix.mul_smul, ← ofReal_ratCast (t * t), ← artin_galois_eq_lem_4952]
  congr 3
  simp only [mvpolyPolyDef_12, matrixLinearDef_962, polynomial_rings_eq_of_matrix_lem_24, Matrix.mul_smul, Matrix.smul_mul, transpose_smul, Rat.cast_mul]
  module
theorem matrix_lt_lem_56 {m n : Type} (N : ℕ) (b : Matrix m n ℤ) : matrixLinearDef_836 ((N : ℤ) • b) = (N : ℚ) • matrixLinearDef_836 b := by
  ext i j; simp only [matrixLinearDef_836, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
theorem MatrixLinearNs44.core_arithmetic_eq_of_matrix_zmod_lem (H : MatrixLinearNs44) {N : ℕ} (MatrixLinearNs996 : 0 < N) {γ δ : IsMultiplicativeSpectrumPoint (g + r)} {γ₀ b c} (d : CoreArithmeticNs518 δ γ₀ b c)
    (e : CoreArithmeticNs518 γ γ₀ ((N : ℤ) • b) (((N : ℚ) * N) • c)) {T : ArtinGaloisNs1088 (g + r)} (h : T ∈ absDef_574 g r) :
    matrix_linear_eq_of_mvpoly_poly_lem_4 (N : ℚ)⁻¹ (arithmeticAction γ.1 T) = arithmeticAction δ.1 (matrix_linear_eq_of_mvpoly_poly_lem_4 (N : ℚ)⁻¹ T) := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep h
  have n : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 MatrixLinearNs996.ne'
  rw [H.polynomial_rings_eq_lem_7184 _ e hτ v hs, polynomial_rings_eq_lem_1258, H.polynomial_rings_mem_lem_434 hτ _ (hs.smul _) d, matrix_lt_lem_56, inv_smul_smul₀ n, ← mul_inv,
    inv_smul_smul₀ (mul_ne_zero n n)]
theorem matrix_eq_lem_1402 (N : ℕ) (b : MatrixLinearNs2262 g r ℤ) (c : MatrixLinearNs1734 r ℚ) : ((N : ℚ) * N) • c - (2 : ℚ)⁻¹ • ((matrixLinearDef_836 ((N : ℤ) • b))ᵀ * J (Fin g) ℚ *
    matrixLinearDef_836 ((N : ℤ) • b)) = ((N : ℚ) * N) • (c - (2 : ℚ)⁻¹ • ((matrixLinearDef_836 b)ᵀ * J (Fin g) ℚ * matrixLinearDef_836 b)) := by
  simp only [matrix_lt_lem_56, Matrix.mul_smul, Matrix.smul_mul, transpose_smul]; module
theorem MatrixLinearNs44.lift (H : MatrixLinearNs44) (N : ℕ) {δ : IsMultiplicativeSpectrumPoint (g + r)} {γ₀ b c} (d : CoreArithmeticNs518 δ γ₀ b c) :
    ∃ γ, CoreArithmeticNs518 γ γ₀ ((N : ℤ) • b) (((N : ℚ) * N) • c) ∧ (TensorLiouvilleNs68 N γ₀.1 1 → TensorLiouvilleNs68 N γ.1 1) := by
  obtain ⟨γ, e⟩ := H.PolynomialRingsStruct354 γ₀ ((N : ℤ) • b) (d.IsMatrixSumEqPred2.smul ((N : ℚ) * N)) fun i j =>
    ⟨N * N * δ.1 (matrix_linear_eq_lem_9940 g r (.inr (.inl i))) (matrix_linear_eq_lem_9940 g r (.inr (.inr j))), by
      rw [matrix_eq_lem_1402, Matrix.smul_apply, d.IsPolyCoeffNatDegNeZeroPred, smul_eq_mul, Int.cast_mul, Int.cast_mul, Int.cast_natCast]⟩
  refine ⟨γ, e, fun h i j => ?_⟩
  obtain ⟨i, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective i
  obtain ⟨j, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective j
  have a : ((γ.1 (matrix_linear_eq_lem_9940 g r i) (matrix_linear_eq_lem_9940 g r j) : ℤ) : ℚ) = _ := congrFun (congrFun e.eq _) _
  have b' : ((δ.1 (matrix_linear_eq_lem_9940 g r i) (matrix_linear_eq_lem_9940 g r j) : ℤ) : ℚ) = _ := congrFun (congrFun d.eq _) _
  rw [combinatorics_graph_eq_lem_20, matrix_eq_lem_1402, matrix_lt_lem_56, transpose_smul, Matrix.smul_mul, Matrix.smul_mul] at a
  rw [combinatorics_graph_eq_lem_20] at b'
  simp only [core_arithmetic_eq_lem_17920, reindex_apply, submatrix_apply, Equiv.symm_apply_apply] at a b'
  have k : ∀ n : ℤ, ((γ.1 (matrix_linear_eq_lem_9940 g r i) (matrix_linear_eq_lem_9940 g r j) : ℤ) : ℚ) = (if i = j then 1 else 0) + N * n →
      (N : ℤ) ∣ (γ.1 - 1) (matrix_linear_eq_lem_9940 g r i) (matrix_linear_eq_lem_9940 g r j) := fun n hn => ⟨n, Int.cast_injective (α := ℚ) (by
    simp [Matrix.one_apply, hn])⟩
  rcases i with i | i | i <;> rcases j with j | j | j
  · obtain ⟨n, hn⟩ := h i j
    refine k n (a.trans ?_)
    have := congrArg (Int.cast : ℤ → ℚ) hn
    simpa [combinatoricsGraphDef_32, Matrix.one_apply, sub_eq_iff_eq_add'] using this
  · exact k 0 (by simpa using a)
  · exact k (δ.1 (matrix_linear_eq_lem_9940 g r (.inl i)) (matrix_linear_eq_lem_9940 g r (.inr (.inr j)))) (by rw [b']; simpa using a)
  · exact k (δ.1 (matrix_linear_eq_lem_9940 g r (.inr (.inl i))) (matrix_linear_eq_lem_9940 g r (.inl j))) (by rw [b']; simpa using a)
  · exact k 0 (by simpa [Matrix.one_apply] using a)
  · exact k (N * δ.1 (matrix_linear_eq_lem_9940 g r (.inr (.inl i))) (matrix_linear_eq_lem_9940 g r (.inr (.inr j)))) (by rw [Int.cast_mul, b', a]; simp [mul_assoc])
  · exact k 0 (by simpa using a)
  · exact k 0 (by simpa using a)
  · exact k 0 (by simpa [Matrix.one_apply] using a)
theorem MatrixLinearNs44.drop (H : MatrixLinearNs44) {N : ℕ} (MatrixLinearNs996 : 0 < N) {γ : IsMultiplicativeSpectrumPoint (g + r)} (p : MatrixLinearNs1276 γ) (h : TensorLiouvilleNs68 (N * N) γ.1 1) :
    ∃ δ, MatrixLinearNs1276 δ ∧ ∀ T ∈ absDef_574 g r, matrix_linear_eq_of_mvpoly_poly_lem_4 (N : ℚ)⁻¹ (arithmeticAction γ.1 T) = arithmeticAction δ.1 (matrix_linear_eq_of_mvpoly_poly_lem_4 (N : ℚ)⁻¹ T) := by
  obtain ⟨γ₀, b, c, d⟩ := H.matrix_linear_exists_lem_22 p
  have n : (N : ℚ) * N ≠ 0 := by positivity
  have k : ∀ i j, i ≠ j → ((N * N : ℕ) : ℤ) ∣ γ.1 (matrix_linear_eq_lem_9940 g r i) (matrix_linear_eq_lem_9940 g r j) := fun i j e => by
    simpa [Matrix.one_apply, e] using h (matrix_linear_eq_lem_9940 g r i) (matrix_linear_eq_lem_9940 g r j)
  choose b' hb using fun i j => (Int.natCast_dvd_natCast.2 (Dvd.intro N rfl)).trans (k (.inl i) (.inr (.inr j)) (by simp))
  obtain rfl : b = (N : ℤ) • Matrix.of b' := by ext i j; rw [d.hb, hb]; rfl
  obtain ⟨c, rfl⟩ : ∃ c', c = ((N : ℚ) * N) • c' := ⟨_, (smul_inv_smul₀ n c).symm⟩
  obtain ⟨δ, e⟩ := H.PolynomialRingsStruct354 γ₀ (Matrix.of b') (c := c) (inv_smul_smul₀ n c ▸ d.IsMatrixSumEqPred2.smul ((N : ℚ) * N)⁻¹) fun i j => by
    obtain ⟨m, hm⟩ := k (.inr (.inl i)) (.inr (.inr j)) (by simp)
    have := d.IsPolyCoeffNatDegNeZeroPred i j
    rw [matrix_eq_lem_1402, hm, Matrix.smul_apply, smul_eq_mul] at this
    exact ⟨m, mul_left_cancel₀ n (by rw [this]; push_cast; rfl)⟩
  exact ⟨δ, e.prop_fld_1120, fun T t => H.core_arithmetic_eq_of_matrix_zmod_lem MatrixLinearNs996 e d t⟩

def artinGaloisDef_26 (x y : artinGaloisDef_1040 g → ℝ) : ℝ := x ⬝ᵥ J (Fin g) ℝ *ᵥ y
theorem matrix_sum_eq_lem_172 (x y : artinGaloisDef_1040 g → ℝ) : artinGaloisDef_26 x y = ∑ j, (x (.inr j) * y (.inl j) - x (.inl j) * y (.inr j)) := by
  simp [artinGaloisDef_26, J, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, Matrix.neg_mulVec, Finset.sum_sub_distrib]
  ring
theorem sum_eq_lem_88 (x y : artinGaloisDef_1040 g → ℝ) : artinGaloisDef_26 y x = -artinGaloisDef_26 x y := by
  rw [matrix_sum_eq_lem_172, matrix_sum_eq_lem_172, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
theorem sum_eq_lem_626 (τ : ArtinGaloisNs1088 g) (y : artinGaloisDef_1040 g → ℝ) (m : artinGaloisDef_1040 g → ℤ) : IsArtinGaloisLePred46 τ (y + fun i => (m i : ℝ)) =
    ex ((artinGaloisDef_26 (fun i => m i) y + ∑ j, (m (.inl j) : ℂ) * m (.inr j)) / 2) * IsArtinGaloisLePred46 τ y := by
  unfold IsArtinGaloisLePred46
  rw [← tsum_mul_left, ← (Equiv.addRight fun j => m (.inr j)).tsum_eq]
  refine tsum_congr fun n => ?_
  have e : (fun j => ((Equiv.addRight (fun j => m (.inr j)) n j : ℤ) : ℂ) + -((y (.inr j) + m (.inr j) : ℝ) : ℂ)) =
      fun j => (n j : ℂ) + -(y (.inr j) : ℂ) := by
    funext j; simp
  simp only [Pi.add_apply]
  rw [e, ← PolynomialRingsNs244.artin_galois_eq_lem_10166, ← mul_one (ex (_ + (_ - _))), ← PolynomialRingsNs244.artin_galois_ne_zero_lem_124 (∑ j, n j * m (.inl j)), ← PolynomialRingsNs244.artin_galois_eq_lem_10166, matrix_sum_eq_lem_172]
  congr 1
  generalize (fun j => (n j : ℂ) + -(y (.inr j) : ℂ)) ⬝ᵥ τ *ᵥ (fun j => (n j : ℂ) + -(y (.inr j) : ℂ)) = q
  push_cast
  simp only [dotProduct, Finset.sum_div, add_div]
  rw [add_sub_assoc, add_sub_assoc, add_left_comm, add_assoc (q / 2)]
  congr 1
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring
theorem polynomial_rings_exists_lem_264 (hM : 0 < M) (w : artinGaloisDef_1040 g → ℤ) (x : MatrixLinearNs1568 g M) : ∃ (x' : MatrixLinearNs1568 g M) (ζ : ℂ), ∀ (τ : ArtinGaloisNs1088 g) y,
    convex_measure_eq_lem_120 M τ (y + fun i => (w i : ℝ) / M) x * ex (-(artinGaloisDef_26 (fun i => (w i : ℝ) / M) y : ℂ) / 2) = ζ * convex_measure_eq_lem_120 M τ y x' := by
  have a : ∀ i, 0 ≤ ((x i : ℕ) + w i) % M := fun i => Int.emod_nonneg _ (by omega)
  have b : ∀ i, ((x i : ℕ) + w i) % M < M := fun i => Int.emod_lt_of_pos _ (by omega)
  let x' : MatrixLinearNs1568 g M := fun i => ⟨(((x i : ℕ) + w i) % M).toNat, by have := a i; have := b i; omega⟩
  obtain ⟨l, e⟩ : ∃ l : artinGaloisDef_1040 g → ℤ, (fun i => (w i : ℝ) / M) = (fun i => ((x' i : ℕ) : ℝ) / M) +
      (fun i => (l i : ℝ)) - fun i => ((x i : ℕ) : ℝ) / M := by
    refine ⟨fun i => ((x i : ℕ) + w i) / M, funext fun i => ?_⟩
    have m0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    have e := congrArg (Int.cast : ℤ → ℝ) (Int.emod_add_mul_ediv ((x i : ℕ) + w i) M)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at e
    simp only [Pi.sub_apply, Pi.add_apply, x']
    rw [← Int.cast_natCast (_ % (M : ℤ)).toNat, Int.toNat_of_nonneg (a i)]
    field_simp; linarith
  rw [e]
  unfold convex_measure_eq_lem_120 core_arithmetic_le_lem_36
  generalize (fun i => ((x i : ℕ) : ℝ) / M) = p
  refine ⟨x', ?_⟩
  generalize (fun i => ((x' i : ℕ) : ℝ) / M) = q
  refine ⟨ex ((artinGaloisDef_26 (fun i => l i) q - artinGaloisDef_26 p (q + (fun i => (l i : ℝ)) - p) + ∑ j, (l (.inl j) : ℂ) * l (.inr j)) / 2),
    fun τ y => ?_⟩
  rw [show p + (y + (q + (fun i => (l i : ℝ)) - p)) = q + y + fun i => (l i : ℝ) by abel, sum_eq_lem_626, ← mul_assoc,
    ← mul_assoc, mul_right_comm, ← PolynomialRingsNs244.artin_galois_eq_lem_10166, ← PolynomialRingsNs244.artin_galois_eq_lem_10166, ← PolynomialRingsNs244.artin_galois_eq_lem_10166]
  congr 2
  simp only [artinGaloisDef_26, Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct]
  push_cast; ring
theorem polynomial_rings_eq_lem_5528 (o : complexAnalyticDef_96 r) (β v : MatrixLinearNs2262 g r ℝ) : matrix_linear_eventually_lem_106 (core_arithmetic_le_lem_90 o) (matrixMatrixDef_14 ((2 : ℝ)⁻¹ • matrixLinearDef_962 β v)) =
    ex (-(artinGaloisDef_26 (β *ᵥ fun j => suppCoeffDef o j) (v *ᵥ fun j => suppCoeffDef o j) : ℂ) / 2) := by
  have a : ∀ A : MatrixLinearNs1734 r ℝ, (fun j => (suppCoeffDef o j : ℂ)) ⬝ᵥ matrixMatrixDef_14 A *ᵥ (fun j => (suppCoeffDef o j : ℂ)) =
      ((fun j => (suppCoeffDef o j : ℝ)) ⬝ᵥ A *ᵥ (fun j => (suppCoeffDef o j : ℝ)) : ℝ) := fun A => by
    simp [matrixMatrixDef_14, dotProduct, Matrix.mulVec]
  have b : ∀ (p q : MatrixLinearNs2262 g r ℝ) (m : Fin r → ℝ), m ⬝ᵥ (qᵀ * J (Fin g) ℝ * p) *ᵥ m = artinGaloisDef_26 (q *ᵥ m) (p *ᵥ m) := fun p q m => by
    rw [artinGaloisDef_26, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [matrix_linear_eq_lem_3278, a, matrixLinearDef_962, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub, b, b, sum_eq_lem_88]
  congr 2; simp; ring

end OptimalSubvarieties.PolynomialRingsNs58
