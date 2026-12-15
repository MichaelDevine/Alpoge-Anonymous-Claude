import Proofs.MatrixLinear.ArtinGaloisNs1838SubmoduleNeMatrix
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.ArtinGaloisNs1838
open Matrix Complex MatrixLinearNs2372 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r r' : ℕ}

section
variable {k m n K : Type} [Field K] [CharZero K]
theorem submodule_matrix_iff_lem_16 (l : K →ₗ[ℚ] ℚ) (q : ℚ) (x : K) : l (q * x) = q * l x := by rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem complexAnalyticDef_134 [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n K} :
    Y ∈ submoduleMatrixSubmoduleDef K U ↔ ∀ l : K →ₗ[ℚ] ℚ, Y.map l ∈ U := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      exact fun l => Set.mem_of_eq_of_mem (Matrix.ext fun i j => (congrArg l (mul_one _).symm).trans
        ((submodule_matrix_iff_lem_16 l (A i j) 1).trans (mul_comm _ _))) (U.smul_mem (l 1) hA)
    | zero => exact fun l => Matrix.map_zero l (map_zero l) ▸ U.zero_mem
    | add x y _ _ hx hy => exact fun l => Matrix.map_add l (map_add l) x y ▸ U.add_mem (hx l) (hy l)
    | smul c x _ hx => exact fun l => hx (l ∘ₗ LinearMap.mulLeft ℚ c)
  · let b := Module.Basis.ofVectorSpace ℚ K
    refine Set.mem_of_eq_of_mem (Matrix.ext fun i j => ?_) ((submoduleMatrixSubmoduleDef K U).sum_mem
      (t := Finset.univ.biUnion fun p : m × n => (b.repr (Y p.1 p.2)).support)
      fun k _ => Submodule.smul_mem _ (b k) (Submodule.subset_span ⟨_, h (b.coord k), rfl⟩))
    conv_lhs => rw [← b.linearCombination_repr (Y i j), Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset (b.repr (Y i j)) (Finset.subset_biUnion_of_mem
        (fun p : m × n => (b.repr (Y p.1 p.2)).support) (Finset.mem_univ (i, j))) (fun k a => a • b k)
        fun _ _ => zero_smul _ _]
    simp only [Matrix.sum_apply, Matrix.smul_apply, map_apply, Module.Basis.coord_apply, Rat.smul_def, smul_eq_mul,
      mul_comm]
theorem matrix_linear_eq_of_matrix_lem_1434 [Fintype m] (l : K →ₗ[ℚ] ℚ) (A : Matrix m k ℚ) (y : Matrix m n K) :
    ((A.map (Rat.cast : ℚ → K))ᵀ * y).map l = Aᵀ * y.map l := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum, transpose_apply, submodule_matrix_iff_lem_16]
theorem matrix_linear_eq_of_matrix_lem_710 [Fintype m] (l : K →ₗ[ℚ] ℚ) (y : Matrix k m K) (A : Matrix m n ℚ) :
    (y * A.map (Rat.cast : ℚ → K)).map l = y.map l * A := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum, mul_comm (y _ _), submodule_matrix_iff_lem_16, mul_comm (l _)]
theorem matrix_eq_lem_1002 (D : Matrix m n ℚ) : matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 D) = D.map (Rat.cast : ℚ → ℂ) := Matrix.ext fun _ _ => ofReal_ratCast _
theorem matrix_eq_lem_692 [Fintype m] (A : Matrix k m ℝ) (B : Matrix m n ℝ) : matrixMatrixDef_14 (A * B) = matrixMatrixDef_14 A * matrixMatrixDef_14 B :=
  Matrix.map_mul (f := ofRealHom)
theorem matrix_eq_lem_2850 [Fintype m] (A : Matrix k m ℚ) (B : Matrix m n ℚ) : submoduleMatrixMatrixDef_2 (A * B) = submoduleMatrixMatrixDef_2 A * submoduleMatrixMatrixDef_2 B :=
  Matrix.map_mul (f := Rat.castHom ℝ)
end
theorem matrix_linear_eq_lem_10452 (l : ℂ →ₗ[ℚ] ℚ) (c : ℂ) (a : AbelianHeightsNs14 g ℂ) (v : MatrixLinearNs2262 g r ℂ) (S : MatrixLinearNs1734 r ℂ) :
    (linearRecurrenceDef c a v S).map l = linearRecurrenceDef (l c) (a.map l) (v.map l) (S.map l) := by
  have h1 : (vᵀ * J (Fin g) ℂ).map l = (v.map l)ᵀ * J (Fin g) ℚ := by
    rw [← abs_lt_lem_434 ℂ, ← matrix_abs_iff_lem_10, matrix_linear_eq_of_matrix_lem_710, abs_lt_lem_434]
    rfl
  ext i j
  obtain ⟨x, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective i
  obtain ⟨y, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective j
  rw [map_apply, linearRecurrenceDef, linearRecurrenceDef, diff_deriv_eq_lem_2, diff_deriv_eq_lem_2, ← h1]
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp [one_apply, apply_ite l]
section
variable {R : Type} [Field R] (D : Matrix (Fin r) (Fin r') R)
def polynomial_rings_eq_lem_78 : MatrixLinearNs1734 r R →ₗ[R] MatrixLinearNs1734 r' R := mulRightLinearMap _ R D ∘ₗ mulLeftLinearMap _ R Dᵀ
theorem matrix_eq_lem_450 {S : MatrixLinearNs1734 r R} (h : S.IsSymm) : (Dᵀ * S * D).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, h.eq, Matrix.mul_assoc]
theorem matrix_eq_lem_794 (x y : MatrixLinearNs2262 g r R) : matrixLinearDef_962 (x * D) (y * D) = Dᵀ * matrixLinearDef_962 x y * D := by
  simp only [matrixLinearDef_962, transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
def val_exists_lem (m1 : IsMatrixLinearIffPred110) : (R × AbelianHeightsNs14 g R × MatrixLinearNs2262 g r R × MatrixLinearNs1734 r R) →ₗ[R] AbelianHeightsNs14 (g + r') R :=
  matrixLinearDef_1478 R m1 ∘ₗ LinearMap.id.prodMap (LinearMap.id.prodMap ((mulRightLinearMap _ R D).prodMap (polynomial_rings_eq_lem_78 D)))
theorem matrix_linear_exists_lem_1424 (m1 : IsMatrixLinearIffPred110) (x y : R × AbelianHeightsNs14 g R × MatrixLinearNs2262 g r R × MatrixLinearNs1734 r R) (h : PolynomialRingsNs660 x.2.1) (h' : PolynomialRingsNs660 y.2.1) :
    ∃ z, matrixLinearDef_1478 R m1 z = ⁅matrixLinearDef_1478 R m1 x, matrixLinearDef_1478 R m1 y⁆ ∧ val_exists_lem D m1 z = ⁅val_exists_lem D m1 x, val_exists_lem D m1 y⁆ := by
  obtain ⟨c, a, v, S⟩ := x
  obtain ⟨c', a', v', S'⟩ := y
  have e : ∀ (c : R) (a : AbelianHeightsNs14 g R) v S, val_exists_lem D m1 (c, a, v, S) = linearRecurrenceDef c a (v * D) (Dᵀ * S * D) := fun _ _ _ _ => rfl
  refine ⟨(_, _, _, _), (matrix_linear_eq_lem_6970 c c' v v' S S' m1 h h').symm, ?_⟩
  rw [e, e, e, matrix_linear_eq_lem_6970 _ _ _ _ _ _ m1 h h']
  simp only [matrix_eq_lem_794, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc]
end
theorem matrix_linear_eq_of_matrix_lem_184 (τ : ArtinGaloisNs1088 g) (v : MatrixLinearNs2262 g r ℝ) (s : ArtinGaloisNs1088 r) : submoduleDef_176 (IsConvexMeasureExistsPred2 τ v s) = matrixDef_792 τ * matrixMatrixDef_14 v := by
  ext i j
  simp only [submoduleDef_176, IsConvexMeasureExistsPred2, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₂]
theorem matrix_linear_eq_lem_13114 (τ : ArtinGaloisNs1088 g) (v : MatrixLinearNs2262 g r ℝ) (s : ArtinGaloisNs1088 r) : (IsConvexMeasureExistsPred2 τ v s).submatrix (Fin.natAdd g) (Fin.natAdd g) =
    s - (2 : ℂ)⁻¹ • ((matrixMatrixDef_14 v.toRows₂)ᵀ * (matrixDef_792 τ * matrixMatrixDef_14 v) + (matrixDef_792 τ * matrixMatrixDef_14 v)ᵀ * matrixMatrixDef_14 v.toRows₂) := by
  ext i j
  simp only [IsConvexMeasureExistsPred2, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₂₂]

variable (D : Matrix (Fin r) (Fin r') ℚ) (m1 : IsMatrixLinearIffPred110) {𝔩 𝔪 : Lie (g + r)} {T : ArtinGaloisNs1088 (g + r)}
theorem matrix_linear_mem_lem_2662 {c a v S} (h : linearRecurrenceDef c a v S ∈ 𝔩) : linearRecurrenceDef c a (v * D) (Dᵀ * S * D) ∈ mvpoly_poly_coeff_ne_zero_lem D 𝔩 :=
  LieSubalgebra.subset_lieSpan ⟨c, a, v, S, h, rfl⟩
theorem combinatorics_graph_le_lem_1726 (l : ℂ →ₗ[ℚ] ℚ) (c : ℂ) (a : AbelianHeightsNs14 g ℂ) (v : MatrixLinearNs2262 g r ℂ) (S : MatrixLinearNs1734 r ℂ) :
    (linearRecurrenceDef c a (v * matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 D)) ((matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 D))ᵀ * S * matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 D))).map l = linearRecurrenceDef (l c) (a.map l) (v.map l * D) (Dᵀ * S.map l * D) := by
  rw [matrix_linear_eq_lem_10452, matrix_eq_lem_1002, matrix_linear_eq_of_matrix_lem_710, matrix_linear_eq_of_matrix_lem_710, matrix_linear_eq_of_matrix_lem_1434]
theorem matrix_linear_mem_lem_686 (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (hT : T ∈ absDef_574 g r) : pull D T ∈ absDef_574 g r' ∧ tau_2 (pull D T) = tau_2 T ∧
    polynomial_rings_eq_lem_2610 (pull D T) = polynomial_rings_eq_lem_2610 T * submoduleMatrixMatrixDef_2 D ∧ matrixLinearDef_1370 (pull D T) = (matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 D))ᵀ * matrixLinearDef_1370 T * matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 D) :=
  have h := (abelian_heights_eq_lem_2914 g r').2.1 (tau_2 T) hT.2 (polynomial_rings_eq_lem_2610 T * submoduleMatrixMatrixDef_2 D) _ (matrix_eq_lem_450 (matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 D)) ((abelian_heights_eq_lem_2914 g r).1 T hT).2.1)
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
theorem matrix_linear_exists_lem_194 (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_1812 : IsDetIffPred6) (hT : T ∈ absDef_574 g r) : ∃ v S, matrixLinearDef_1292 T = linearRecurrenceDef I (matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T))) v S ∧
    matrixLinearDef_1292 (pull D T) = linearRecurrenceDef I (matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T))) (v * matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 D)) ((matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 D))ᵀ * S * matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 D)) := by
  obtain ⟨a0, a1, a2, a3⟩ := matrix_linear_mem_lem_686 D abelian_heights_eq_lem_2914 hT
  refine ⟨_, _, (val_fld_1812 g r T hT).2.2.1, ?_⟩
  rw [(val_fld_1812 g r' _ a0).2.2.1, a1, a2, a3, ← Matrix.mul_assoc (artinGaloisDef_132 _), matrix_eq_lem_794]
  simp only [matrix_eq_lem_692, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rfl
include m1
theorem matrix_linear_iff_lem_1106 (hp : ∀ A ∈ 𝔩, IsTensorLiouvilleExistsPred10 A) {A} : A ∈ mvpoly_poly_coeff_ne_zero_lem D 𝔩 ↔ ∃ c a v S, linearRecurrenceDef c a v S ∈ 𝔩 ∧ A = linearRecurrenceDef c a (v * D) (Dᵀ * S * D) := by
  refine ⟨fun h => ?_, fun h => LieSubalgebra.subset_lieSpan h⟩
  obtain ⟨x, hx, rfl⟩ := (LieSubalgebra.lieSpan_le (s := {A | ∃ c a v S, linearRecurrenceDef c a v S ∈ 𝔩 ∧ A = linearRecurrenceDef c a (v * D) (Dᵀ * S * D)})
    (K := ⟨(𝔩.toSubmodule.comap (matrixLinearDef_1478 ℚ m1)).map (val_exists_lem D m1), by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    obtain ⟨z, h1, h2⟩ := matrix_linear_exists_lem_1424 D m1 x y (matrix_linear_exists_lem_386 m1 (hp _ hx)).1 (matrix_linear_exists_lem_386 m1 (hp _ hy)).1
    exact ⟨z, Set.mem_of_eq_of_mem (s := (𝔩 : Set _)) h1 (𝔩.lie_mem hx hy), h2⟩⟩)).2
    (fun _ ⟨c, a, v, S, h, e⟩ => ⟨(c, a, v, S), h, e.symm⟩) h
  exact ⟨_, _, _, _, hx, rfl⟩
theorem matrix_linear_mem_lem_1436 (hp : ∀ A ∈ 𝔩, IsTensorLiouvilleExistsPred10 A) : ∀ A ∈ mvpoly_poly_coeff_ne_zero_lem D 𝔩, IsTensorLiouvilleExistsPred10 A := fun _ h =>
  let ⟨c, a, _, _, h, e⟩ := (matrix_linear_iff_lem_1106 D m1 hp).1 h
  (polynomial_rings_ne_zero_lem_164 m1).2 ⟨c, a, _, _, (matrix_linear_exists_lem_386 m1 (hp _ h)).1, matrix_eq_lem_450 D (matrix_linear_exists_lem_386 m1 (hp _ h)).2, e⟩
theorem matrix_linear_le_lem_1010 (hp : ∀ A ∈ 𝔩, IsTensorLiouvilleExistsPred10 A) (hp' : ∀ A ∈ 𝔪, IsTensorLiouvilleExistsPred10 A) (h : 𝔪 ≤ 𝔩.normalizer) : mvpoly_poly_coeff_ne_zero_lem D 𝔪 ≤ (mvpoly_poly_coeff_ne_zero_lem D 𝔩).normalizer :=
  fun A hA => (LieSubalgebra.mem_normalizer_iff _ _).2 fun B hB => by
    obtain ⟨c, a, v, S, h1, rfl⟩ := (matrix_linear_iff_lem_1106 D m1 hp').1 hA
    obtain ⟨c', a', v', S', h2, rfl⟩ := (matrix_linear_iff_lem_1106 D m1 hp).1 hB
    obtain ⟨z, e1, e2⟩ := matrix_linear_exists_lem_1424 D m1 (c, a, v, S) (c', a', v', S') (matrix_linear_exists_lem_386 m1 (hp' _ h1)).1 (matrix_linear_exists_lem_386 m1 (hp _ h2)).1
    exact Set.mem_of_eq_of_mem e2.symm (matrix_linear_mem_lem_2662 D (Set.mem_of_eq_of_mem e1 ((𝔩.mem_normalizer_iff _).1 (h h1) _ h2)))
theorem matrix_linear_eq_lem_11812 (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_1812 : IsDetIffPred6) (val_fld_5106 : IsMatrixLinearIffPred6) (hT : T ∈ absDef_574 g r) : submoduleDef_14 (pull D T) = mvpoly_poly_coeff_ne_zero_lem D (submoduleDef_14 T) := by
  obtain ⟨v, S, e1, e2⟩ := matrix_linear_exists_lem_194 D abelian_heights_eq_lem_2914 val_fld_1812 hT
  obtain ⟨a1, a2, -⟩ := (val_fld_5106 g r).2.2 T hT
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := (val_fld_5106 g r').2.2 _ (matrix_linear_mem_lem_686 D abelian_heights_eq_lem_2914 hT).1
  have h1 := (complexAnalyticDef_134 (U := (submoduleDef_14 (pull D T)).toSubmodule)).1 mvpoly_poly_eq_lem_1986.2.2
  simp only [e2, combinatorics_graph_le_lem_1726] at h1
  refine le_antisymm (polynomial_rings_eq_lem_4406 _ ((complexAnalyticDef_134 (U := (mvpoly_poly_coeff_ne_zero_lem D (submoduleDef_14 T)).toSubmodule)).2 fun l => ?_)) fun A hA => ?_
  · have := (complexAnalyticDef_134 (U := (submoduleDef_14 T).toSubmodule)).1 a1.2.2 l
    rw [e1, matrix_linear_eq_lem_10452] at this
    rw [e2, combinatorics_graph_le_lem_1726]
    exact matrix_linear_mem_lem_2662 D this
  obtain ⟨c, a, v', S', h2, rfl⟩ := (matrix_linear_iff_lem_1106 D m1 a1.2.1).1 hA
  obtain ⟨⟨c', a', v'', S''⟩, h3, e⟩ := a2 ⟨((submoduleDef_14 (pull D T)).toSubmodule.comap (val_exists_lem D m1)).map (matrixLinearDef_1478 ℚ m1), by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    obtain ⟨z, h1, h2⟩ := matrix_linear_exists_lem_1424 D m1 x y (matrix_linear_exists_lem_386 m1 (mvpoly_poly_eq_lem_1986.2.1 _ hx)).1 (matrix_linear_exists_lem_386 m1 (mvpoly_poly_eq_lem_1986.2.1 _ hy)).1
    exact ⟨z, Set.mem_of_eq_of_mem (s := (submoduleDef_14 (pull D T) : Set _)) h2 ((submoduleDef_14 _).lie_mem hx hy), h1⟩⟩
    ((complexAnalyticDef_134 (U := ((submoduleDef_14 (pull D T)).toSubmodule.comap (val_exists_lem D m1)).map (matrixLinearDef_1478 ℚ m1))).2 fun l =>
      ⟨(_, _, _, _), h1 l, by rw [e1, matrix_linear_eq_lem_10452]; rfl⟩) h2
  obtain ⟨h4 | rfl, rfl, rfl, rfl⟩ := (core_arithmetic_eq_lem_3184 c' c a' a v'' v' S'' S' m1).1 e
  swap
  · exact h3
  subst h4
  obtain ⟨l, hl⟩ : ∃ l : ℝ →ₗ[ℚ] ℚ, l 1 = 1 := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := ℝ))
  have h5 := (submoduleDef_14 _).add_mem h3 ((submoduleDef_14 _).smul_mem (c - c') (h1 (l ∘ₗ imLm.restrictScalars ℚ)))
  refine Set.mem_of_eq_of_mem ?_ h5
  refine Eq.trans ?_ ((m1 g r').1 ℚ _ _ _ _ _ _ _ _ _).1.symm
  congr 1
  · simp [hl]
  · ext i j
    simp [matrixMatrixDef_14]
  · ext i j
    simp [Matrix.mul_apply]
  · ext i j
    simp [polynomial_rings_eq_lem_78, Matrix.mul_apply]
theorem matrix_linear_eq_lem_1102 (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_1812 : IsDetIffPred6) (val_fld_5106 : IsMatrixLinearIffPred6) (h : ArtinGaloisNs1668 𝔩 T) : ArtinGaloisNs1668 (mvpoly_poly_coeff_ne_zero_lem D 𝔩) (pull D T) := by
  obtain ⟨a1, -, -, a2, -⟩ := (val_fld_5106 g r).2.2 T h.1
  rw [((val_fld_5106 g r').2.2 _ (matrix_linear_mem_lem_686 D abelian_heights_eq_lem_2914 h.1).1).2.2.2.1 _ (matrix_linear_mem_lem_1436 D m1 h.2.1), matrix_linear_eq_lem_11812 D m1 abelian_heights_eq_lem_2914 val_fld_1812 val_fld_5106 h.1]
  exact matrix_linear_le_lem_1010 D m1 h.2.1 a1.2.1 ((a2 _ h.2.1).1 h)
theorem matrix_linear_subset_lem_98 (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_1812 : IsDetIffPred6) (hT : T ∈ absDef_574 g r) : pull D '' submoduleAbsDef 𝔩 T ⊆ submoduleAbsDef (mvpoly_poly_coeff_ne_zero_lem D 𝔩) (pull D T) := by
  rintro _ ⟨T', h, rfl⟩
  obtain ⟨v, S, e1, e2⟩ := matrix_linear_exists_lem_194 D abelian_heights_eq_lem_2914 val_fld_1812 hT
  obtain ⟨v', S', h_step_hyp_50370, h_finrank_eq_hyp_16⟩ := matrix_linear_exists_lem_194 D abelian_heights_eq_lem_2914 val_fld_1812 h.1
  refine ⟨(matrix_linear_mem_lem_686 D abelian_heights_eq_lem_2914 h.1).1, (complexAnalyticDef_134 (U := (mvpoly_poly_coeff_ne_zero_lem D 𝔩).toSubmodule)).2 fun l => ?_⟩
  have := (complexAnalyticDef_134 (U := 𝔩.toSubmodule)).1 h.2 l
  rw [e1, h_step_hyp_50370, polynomial_rings_mem_lem_640 _ _ _ _ _ _ _ _ m1, matrix_linear_eq_lem_10452] at this
  rw [e2, h_finrank_eq_hyp_16, polynomial_rings_mem_lem_640 _ _ _ _ _ _ _ _ m1, ← Matrix.sub_mul, ← Matrix.sub_mul, ← Matrix.mul_sub, combinatorics_graph_le_lem_1726]
  exact matrix_linear_mem_lem_2662 D this

theorem finrank_eq_zero_lem (l1 : coefficientNorm) (core_arithmetic_le_lem_1308 : MatrixLinearNs2372.ArtinGaloisNs1838) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (val_fld_3346 : PolynomialRingsNs1912) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_1812 : IsDetIffPred6) (val_fld_5106 : IsMatrixLinearIffPred6) (val_fld_4138 : IsMatrixLinearIffPred74) (h : ArtinGaloisNs1668 𝔩 T)
    (hw : IsConvexMeasureLtPred g r ∈ submoduleDef_14 T) : submoduleAbsDef (mvpoly_poly_coeff_ne_zero_lem D 𝔩) (pull D T) ⊆ pull D '' submoduleAbsDef 𝔩 T ∧ ∀ 𝔢 : Sub r, subsetEqualIndicator g 𝔢 ≤ 𝔩 →
      (∀ S ∈ 𝔢, Dᵀ * S * D = 0) → finrankDef_12 (mvpoly_poly_coeff_ne_zero_lem D 𝔩) (pull D T) + Module.finrank ℚ 𝔢 ≤ finrankDef_12 𝔩 T := by
  have hp := h.2.1
  have h' := matrix_linear_eq_lem_1102 D m1 abelian_heights_eq_lem_2914 val_fld_1812 val_fld_5106 h
  obtain ⟨a1, -, -, a2, -⟩ := (val_fld_5106 g r).2.2 T h.1
  have hn := (a2 _ hp).1 h
  have hw' : IsConvexMeasureLtPred g r' ∈ (mvpoly_poly_coeff_ne_zero_lem D 𝔩).normalizer := matrix_linear_le_lem_1010 D m1 hp a1.2.1 hn (by
    simpa only [IsConvexMeasureLtPred, Matrix.zero_mul, Matrix.mul_zero] using matrix_linear_mem_lem_2662 D hw)
  obtain ⟨c0, c1, c2, matrix_linear_eq_lem_12938⟩ := matrix_linear_mem_lem_686 D abelian_heights_eq_lem_2914 h.1
  obtain ⟨-, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := val_fld_4138 g r T h.1
  obtain ⟨t, -, -, core_arithmetic_le_lem_4402⟩ := polynomial_rings_eq_lem_3516 𝔩 hp (hn hw)
  obtain ⟨n1, abelianHeightsDef_260, d1⟩ := core_arithmetic_le_lem_4402 h
  obtain ⟨-, h_eq_hyp_4788, h_mvpoly_poly_hyp_104, -⟩ := val_fld_4138 g r' _ c0
  obtain ⟨t', -, -, h_step_hyp_21040⟩ := h_mvpoly_poly_hyp_104 _ h'.2.1 hw'
  obtain ⟨h_le_hyp_5534, h_step_hyp_36454, h_deriv_hyp_4⟩ := h_step_hyp_21040 h'
  have polynomial_rings_not_lem_24 := ((polynomial_rings_eq_lem_4406 _ _ _ t).2.1 n1).1
  have h_step_hyp_49700 := ((h_eq_hyp_4788 _ _ _ t').2.1 h_le_hyp_5534).1
  rw [c1] at h_step_hyp_49700 h_deriv_hyp_4
  rw [c1, c2, matrix_linear_eq_lem_12938] at h_step_hyp_36454
  have dec : ∀ {c a v S}, linearRecurrenceDef c a v S ∈ mvpoly_poly_coeff_ne_zero_lem D 𝔩 → (∃ c', linearRecurrenceDef c' a 0 0 ∈ 𝔩) ∧
      v ∈ (submoduleAbsDef_2 𝔩).map (mulRightLinearMap _ ℚ D) ∧ S ∈ (core_arithmetic_eq_lem_192 𝔩).map (polynomial_rings_eq_lem_78 D) := fun h => by
    obtain ⟨c', a', v', S', h1, e⟩ := (matrix_linear_iff_lem_1106 D m1 hp).1 h
    obtain ⟨-, rfl, rfl, rfl⟩ := (core_arithmetic_eq_lem_3184 _ _ _ _ _ _ _ _ m1).1 e
    obtain ⟨linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := IsMatrixLinearIffPred80 m1 hp (hn hw) h1
    exact ⟨⟨_, linear_recurrence_eq_lem_476⟩, ⟨_, linear_recurrence_eq_lem_486, rfl⟩, _, linear_recurrence_eq_lem_500, rfl⟩
  have f1 : submoduleAbsDef_2 (mvpoly_poly_coeff_ne_zero_lem D 𝔩) ≤ _ := fun _ h => (dec ((submodule_abs_iff_lem_8 m1).1 h)).2.1
  have f2 : core_arithmetic_eq_lem_192 (mvpoly_poly_coeff_ne_zero_lem D 𝔩) ≤ _ := fun _ h => (dec ((submodule_abs_iff_lem_4 m1).1 h)).2.2
  let ad := LinearMap.mulLeft ℝ (artinGaloisDef_132 (tau_2 T)) - LinearMap.mulRight ℝ (artinGaloisDef_132 (tau_2 T))
  have linear_recurrence_eq_lem_96 : matrixLinearDef_666 (tensorLiouvilleDef_20 (mvpoly_poly_coeff_ne_zero_lem D 𝔩)) ⊓ norm_sum_le_lem (tau_2 T) ≤ matrixLinearDef_666 (tensorLiouvilleDef_20 𝔩) := fun Y hY => by
    have linear_recurrence_eq_lem_486 : ad Y ∈ matrixLinearDef_666 (tensorLiouvilleDef_20 𝔩) := matrix_linear_mem_of_submodule_matrix_lem_4 (U := (tensorLiouvilleDef_20 (mvpoly_poly_coeff_ne_zero_lem D 𝔩)).toSubmodule) _ ad (fun a ha => by
      obtain ⟨c, hc⟩ := (dec ((matrix_linear_iff_lem_96 m1 h'.2.1).1 ha)).1
      refine matrix_linear_mem_of_submodule_matrix_lem_4 (U := (MatrixLinearNs2372.submoduleDef_14 (tau_2 T)).toSubmodule) _ (LinearMap.mulRight ℝ (submoduleMatrixMatrixDef_2 a) - LinearMap.mulLeft ℝ (submoduleMatrixMatrixDef_2 a))
        (fun x hx => ?_) _ ((core_arithmetic_le_lem_2090 g).2.2.2.2 _ h.1.2).1.2.2
      have linear_recurrence_eq_lem_500 := (matrix_linear_iff_lem_96 m1 a1.2.1).1 ((polynomial_rings_exists_lem_690 hw).ge hx)
      have linear_recurrence_eq_lem_320 := (𝔩.mem_normalizer_iff _).1 (hn linear_recurrence_eq_lem_500) _ hc
      rw [matrix_linear_eq_lem_6970 _ _ _ _ _ _ m1 (matrix_linear_exists_lem_386 m1 (a1.2.1 _ linear_recurrence_eq_lem_500)).1 (matrix_linear_exists_lem_386 m1 (hp _ hc)).1] at linear_recurrence_eq_lem_320
      have linear_recurrence_eq_lem_844 := submodule_matrix_mem_lem_38 (K := (tensorLiouvilleDef_20 𝔩).toSubmodule) ((matrix_linear_iff_lem_96 m1 hp).2 (IsMatrixLinearIffPred80 m1 hp (hn hw) linear_recurrence_eq_lem_320).1)
      rw [matrix_eq_lem_1764, map_sub, ← matrix_eq_lem_1764, ← matrix_eq_lem_1764, matrix_eq_lem_2850, matrix_eq_lem_2850] at linear_recurrence_eq_lem_844
      exact linear_recurrence_eq_lem_844) Y hY.1
    have linear_recurrence_eq_lem_500 : ad (ad Y) ∈ matrixLinearDef_666 (tensorLiouvilleDef_20 𝔩) := matrix_linear_mem_of_submodule_matrix_lem_4 (U := (tensorLiouvilleDef_20 𝔩).toSubmodule) _ ad polynomial_rings_not_lem_24.2.2 _ linear_recurrence_eq_lem_486
    have linear_recurrence_eq_lem_320 : Y * artinGaloisDef_132 (tau_2 T) = -(artinGaloisDef_132 (tau_2 T) * Y) := eq_neg_of_add_eq_zero_right hY.2
    have linear_recurrence_eq_lem_844 : ∀ Z, artinGaloisDef_132 (tau_2 T) * (artinGaloisDef_132 (tau_2 T) * Z) = -Z := fun Z => by
      rw [← Matrix.mul_assoc, ((l1 g).1 _ polynomial_rings_not_lem_24.1).1, neg_one_mul]
    refine Set.mem_of_eq_of_mem ?_ ((matrixLinearDef_666 (tensorLiouvilleDef_20 𝔩)).smul_mem (-4⁻¹) linear_recurrence_eq_lem_500)
    simp only [ad, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_sub, sub_mul, mul_assoc,
      linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, mul_neg, neg_mul]
    module
  have _ := core_arithmetic_le_lem_1308
  refine ⟨fun X hX => ?_, fun 𝔢 e1 e2 => ?_⟩
  · rw [h_step_hyp_36454] at hX
    obtain ⟨x0, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := hX
    obtain ⟨h_step_hyp_23472, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, -⟩ := (val_fld_3346 g _ _).1 h_step_hyp_49700
    rw [← linear_recurrence_eq_lem_320] at x1
    obtain ⟨x, hx, ex⟩ := matrix_linear_mem_of_submodule_matrix_lem_4 ((submoduleMatrixSubmoduleDef ℝ (submoduleAbsDef_2 𝔩)).map (mulRightLinearMap _ ℝ (submoduleMatrixMatrixDef_2 D))) LinearMap.id (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := f1 hy
      exact ⟨_, submodule_matrix_mem_lem_38 hz, (matrix_eq_lem_2850 z D).symm⟩) _ core_arithmetic_le_lem_5742
    obtain ⟨y, hy, mvpolyPolyMvpolyDef_202⟩ := matrix_linear_mem_of_submodule_matrix_lem_4 ((submoduleMatrixSubmoduleDef ℂ (core_arithmetic_eq_lem_192 𝔩)).map (polynomial_rings_eq_lem_78 (matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 D)))) LinearMap.id (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := f2 hy
      refine ⟨_, Submodule.subset_span ⟨z, hz, rfl⟩, ?_⟩
      rw [matrix_eq_lem_1002]
      exact ((Matrix.map_mul (f := Rat.castHom ℂ)).trans 
        (congrArg (· * D.map (Rat.castHom ℂ)) (Matrix.map_mul (f := Rat.castHom ℂ) (L := Dᵀ) (M := z)))).symm)
      _ core_arithmetic_le_lem_5916
    obtain ⟨sumDef_200, core_arithmetic_le_lem_1694, y2, h_val_hyp_172, -⟩ := (abelian_heights_eq_lem_2914 g r).2.1 _ x1.1 (polynomial_rings_eq_lem_2610 T + x) _ (((abelian_heights_eq_lem_2914 g r).1 T h.1).2.1.add (submodule_abs_eq_lem_4 ℂ t.2.1 y hy))
    refine ⟨_, abelianHeightsDef_260.ge ⟨sumDef_200, ?_, by rwa [y2, add_sub_cancel_left], by rwa [h_val_hyp_172, add_sub_cancel_left]⟩, ?_⟩
    · rw [core_arithmetic_le_lem_1694]
      exact ⟨x1.1, submodule_ne_of_matrix_lem ℝ (A := h_step_hyp_23472.toSubmodule) (linear_recurrence_eq_lem_500.2 _ ((inf_le_inf_right _
        (submodule_ne_of_matrix_lem ℝ (A := h_step_hyp_23472.toSubmodule) linear_recurrence_eq_lem_486)).trans linear_recurrence_eq_lem_96)) x1.2⟩
    · rw [pull, core_arithmetic_le_lem_1694, y2, h_val_hyp_172, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, show x * submoduleMatrixMatrixDef_2 D = polynomial_rings_eq_lem_2610 X - _ from ex,
        show (matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 D))ᵀ * y * matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 D) = matrixLinearDef_1370 X - _ from mvpolyPolyMvpolyDef_202, add_sub_cancel, add_sub_cancel]
      exact ((abelian_heights_eq_lem_2914 g r').1 X x0).1
  · have linear_recurrence_eq_lem_476 : MatrixLinearNs2372.finrankDef_12 (tensorLiouvilleDef_20 (mvpoly_poly_coeff_ne_zero_lem D 𝔩)) (tau_2 T) ≤ MatrixLinearNs2372.finrankDef_12 (tensorLiouvilleDef_20 𝔩) (tau_2 T) :=
      Nat.div_le_div_right (Submodule.finrank_mono (le_inf linear_recurrence_eq_lem_96 inf_le_right))
    have linear_recurrence_eq_lem_486 := (Submodule.finrank_mono f1).trans (Submodule.finrank_map_le _ _)
    have linear_recurrence_eq_lem_500 := Submodule.finrank_mono f2
    have linear_recurrence_eq_lem_320 := LinearMap.finrank_range_add_finrank_ker ((polynomial_rings_eq_lem_78 D).domRestrict (core_arithmetic_eq_lem_192 𝔩))
    have linear_recurrence_eq_lem_844 := Submodule.finrank_mono (s := 𝔢.comap (core_arithmetic_eq_lem_192 𝔩).subtype) (t := LinearMap.ker ((polynomial_rings_eq_lem_78 D).domRestrict (core_arithmetic_eq_lem_192 𝔩)))
      fun S hS => e2 S.1 hS
    rw [(Submodule.comapSubtypeEquivOfLe fun S hS =>
      (submodule_abs_iff_lem_4 m1).2 (e1 (((m1 g r).2.2.1 𝔢 _).2 ⟨S, hS, rfl⟩))).finrank_eq] at linear_recurrence_eq_lem_844
    rw [LinearMap.range_domRestrict] at linear_recurrence_eq_lem_320
    linarith [(add_le_add linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_844).trans_eq linear_recurrence_eq_lem_320]

theorem matrix_linear_mem_lem_2104 (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (b : MatrixLinearNs2262 g r ℚ) {s : MatrixLinearNs1734 r ℚ} (hs : s.IsSymm) (hp : ∀ A ∈ 𝔩, IsTensorLiouvilleExistsPred10 A) (c : CoreArithmeticNs3204 (combinatorics_graph_eq_lem_20 1 b s) 𝔩 𝔪) :
    ∀ A ∈ mvpoly_poly_coeff_ne_zero_lem D 𝔩, combinatorics_graph_eq_lem_20 1 (b * D) (Dᵀ * s * D) * A * (combinatorics_graph_eq_lem_20 1 (b * D) (Dᵀ * s * D))⁻¹ ∈ mvpoly_poly_coeff_ne_zero_lem D 𝔪 := fun A hA => by
  obtain ⟨t, a, v, S, h, rfl⟩ := (matrix_linear_iff_lem_1106 D m1 hp).1 hA
  have ha := (matrix_linear_exists_lem_386 m1 (hp _ h)).1
  rw [c, core_arithmetic_eq_lem_15342 log_sum_prod_exists_lem (one_mem _) b hs t ha] at h
  rw [core_arithmetic_eq_lem_15342 log_sum_prod_exists_lem (one_mem _) _ (matrix_eq_lem_450 D hs) t ha]
  refine Set.mem_of_eq_of_mem ?_ (matrix_linear_mem_lem_2662 D h)
  simp only [inv_one, Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_assoc a, matrix_eq_lem_794, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
theorem matrix_linear_eq_lem_1934 (sqrtNormIntegralDef : ArtinGaloisNs94) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_1812 : IsDetIffPred6) (b : MatrixLinearNs2262 g r ℚ) {s : MatrixLinearNs1734 r ℚ} (hs : s.IsSymm)
    (hT : T ∈ absDef_574 g r) : pull D (artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 b s) T) = artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 (b * D) (Dᵀ * s * D)) (pull D T) := by
  obtain ⟨c0, c1, c2, matrix_linear_eq_lem_12938⟩ := matrix_linear_mem_lem_686 D abelian_heights_eq_lem_2914 hT
  obtain ⟨a1, a2, a3⟩ := matrix_linear_exists_lem_1406 sqrtNormIntegralDef m1 abelian_heights_eq_lem_2914 hT b hs
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := matrix_linear_exists_lem_1406 sqrtNormIntegralDef m1 abelian_heights_eq_lem_2914 c0 (b * D) (matrix_eq_lem_450 D hs)
  rw [← ((abelian_heights_eq_lem_2914 g r').1 _ ((val_fld_1812 g r' _ c0).2.2.2 _ (matrix_linear_mem_lem_1944 log_sum_prod_exists_lem (one_mem _) (b * D) (matrix_eq_lem_450 D hs))).1).1, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, c1, c2,
    matrix_linear_eq_lem_12938, pull, a1, a2, a3, matrix_eq_lem_2850, matrix_eq_lem_2850, matrix_eq_lem_2850, matrix_eq_lem_794, show submoduleMatrixMatrixDef_2 Dᵀ = (submoduleMatrixMatrixDef_2 D)ᵀ from rfl, ← Matrix.smul_mul,
    ← Matrix.mul_smul, ← Matrix.add_mul _ _ (submoduleMatrixMatrixDef_2 D), ← Matrix.add_mul _ _ (submoduleMatrixMatrixDef_2 D), ← Matrix.mul_add (submoduleMatrixMatrixDef_2 D)ᵀ, matrix_eq_lem_692, matrix_eq_lem_692,
    Matrix.mul_add, Matrix.add_mul _ _ (matrixMatrixDef_14 _)]
  rfl
omit m1 in
theorem matrix_linear_eq_lem_7854 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_le_lem_1308 : MatrixLinearNs2372.ArtinGaloisNs1838) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (val_fld_3346 : PolynomialRingsNs1912) (m1 : IsMatrixLinearIffPred110) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_1812 : IsDetIffPred6)
    (val_fld_5106 : IsMatrixLinearIffPred6) (val_fld_2816 : IsMatrixLinearMemPred62) (val_fld_4138 : IsMatrixLinearIffPred74) : IsMatrixLePred6 := by
  refine fun g r r' D => ⟨fun T hT => ?_, fun 𝔩 hp A => matrix_linear_iff_lem_1106 D m1 hp⟩
  have e := ((abelian_heights_eq_lem_2914 g r).1 T hT).1
  have c0 := (matrix_linear_mem_lem_686 D abelian_heights_eq_lem_2914 hT).1
  refine ⟨c0, matrix_linear_eq_lem_11812 D m1 abelian_heights_eq_lem_2914 val_fld_1812 val_fld_5106 hT, ?_, ?_, fun 𝔩 h => ⟨matrix_linear_eq_lem_1102 D m1 abelian_heights_eq_lem_2914 val_fld_1812 val_fld_5106 h, ?_⟩⟩
  · rw [← congrArg submoduleDef_176 e, pull, matrix_linear_eq_of_matrix_lem_184, matrix_linear_eq_of_matrix_lem_184, matrix_eq_lem_692, Matrix.mul_assoc]
  · rw [← congrArg (fun X : ArtinGaloisNs1088 (g + r) => X.submatrix (Fin.natAdd g) (Fin.natAdd g)) e, pull, matrix_linear_eq_lem_13114, matrix_linear_eq_lem_13114,
      show (polynomial_rings_eq_lem_2610 T * submoduleMatrixMatrixDef_2 D).toRows₂ = (polynomial_rings_eq_lem_2610 T).toRows₂ * submoduleMatrixMatrixDef_2 D from rfl]
    simp only [matrix_eq_lem_692, transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc]
  obtain ⟨⟨b, s, hs, hw⟩, -⟩ := val_fld_4138 g r T hT
  have polynomialRingsDef_1072 := matrix_linear_mem_lem_1944 log_sum_prod_exists_lem (one_mem _) b hs
  have pq' := matrix_linear_mem_lem_1944 log_sum_prod_exists_lem (one_mem _) (b * D) (matrix_eq_lem_450 D hs)
  obtain ⟨𝔪, c⟩ := det_exists_lem_54 (det_iff_lem_4 polynomialRingsDef_1072) 𝔩
  obtain ⟨a1, -, a2, a3⟩ := ((val_fld_2816 g r _ polynomialRingsDef_1072).2.2.2 _ _ c).2.2 T hT
  have c' : CoreArithmeticNs3204 (combinatorics_graph_eq_lem_20 1 (b * D) (Dᵀ * s * D)) (mvpoly_poly_coeff_ne_zero_lem D 𝔩) (mvpoly_poly_coeff_ne_zero_lem D 𝔪) := fun A => ⟨matrix_linear_mem_lem_2104 D m1 log_sum_prod_exists_lem b hs h.2.1 c A, fun hA => by
    have := matrix_linear_mem_lem_2104 D m1 log_sum_prod_exists_lem (-b) hs.neg (a1 h).2.1 (matrix_eq_lem_2966 log_sum_prod_exists_lem b s ▸ artin_galois_eq_lem_822 (det_iff_lem_4 polynomialRingsDef_1072) c) _ hA
    rwa [Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, ← matrix_eq_lem_2966 log_sum_prod_exists_lem, nonsing_inv_nonsing_inv _ (det_iff_lem_4 pq'),
      Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ (det_iff_lem_4 pq'),
      nonsing_inv_mul_cancel_left _ _ (det_iff_lem_4 pq')] at this⟩
  obtain ⟨-, -, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := ((val_fld_2816 g r' _ pq').2.2.2 _ _ c').2.2 _ c0
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := finrank_eq_zero_lem D m1 l1 core_arithmetic_le_lem_1308 core_arithmetic_le_lem_2090 val_fld_3346 abelian_heights_eq_lem_2914 val_fld_1812 val_fld_5106 val_fld_4138 (a1 h) hw
  rw [matrix_linear_eq_lem_1934 D m1 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 val_fld_1812 b hs hT] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  rw [← a2, ← polynomial_rings_eq_lem_4406] at linear_recurrence_eq_lem_486
  rw [a3, polynomial_rings_eq_lem_3516] at linear_recurrence_eq_lem_500
  refine ⟨(matrix_linear_subset_lem_98 D m1 abelian_heights_eq_lem_2914 val_fld_1812 hT).antisymm fun X hX => ?_,
    fun 𝔢 h1 => linear_recurrence_eq_lem_500 𝔢 ((matrix_linear_iff_of_det_lem_4 (det_iff_lem_4 polynomialRingsDef_1072) ((val_fld_2816 g r _ polynomialRingsDef_1072).2.1 𝔢) c).1 h1)⟩
  obtain ⟨_, ⟨Y, hY, rfl⟩, e1⟩ := linear_recurrence_eq_lem_486 ⟨X, hX, rfl⟩
  have can := fun Z IsConvexMeasureExistsPred82 => matrix_linear_eq_lem_12616 sqrtNormIntegralDef val_fld_1812 val_fld_2816 (val_fld_2816 g r' _ pq').1 (T := Z) IsConvexMeasureExistsPred82
  rw [nonsing_inv_nonsing_inv _ (det_iff_lem_4 pq')] at can
  rw [matrix_linear_eq_lem_1934 D m1 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 val_fld_1812 b hs hY.1] at e1
  exact ⟨Y, hY, by rw [← can _ (matrix_linear_mem_lem_686 D abelian_heights_eq_lem_2914 hY.1).1, e1, can X hX.1]⟩

end OptimalSubvarieties.ArtinGaloisNs1838
