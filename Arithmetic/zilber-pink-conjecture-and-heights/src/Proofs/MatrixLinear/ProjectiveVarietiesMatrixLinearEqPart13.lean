import Proofs.MatrixLinear.ProjectiveVarietiesMatrixEq2276

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.ProjectiveVarieties
open Matrix Complex PureShimura PureShimura.L MixedShimura.S Kronecker
open MatrixLinearNs2372 (artinGaloisDef_1040 PolynomialRingsNs660 AbelianHeightsNs14 artinGaloisDef_132 combinatoricsGraphDef_32 IsMultiplicativeSpectrumPoint ConvexMeasureNs412)
open OptimalSubvarieties (linearRecurrenceDef matrixLinearDef_962 core_arithmetic_eq_lem_17920 combinatorics_graph_eq_lem_20 matrix_linear_eq_lem_9940 MatrixLinearNs2262 MatrixLinearNs1734 tau_2 matrixMatrixDef_14 MatrixLinearNs1276 IsMatrixLinearMemPred2)
variable {n g r : ℕ} {D : SchemesCurvesNs262 n} {μ₀ μ μ' : IsPolynomialRingsEqPred490 n ℂ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} (e : CoreArithmeticNs40 D μ₀ r B 𝔲)

theorem matrix_linear_eq_zero_of_matrix_lem_102 {β δ} (h : ∀ x, ∃ y, e.ρ y * β = β * e.ρ x ∧ e.α *ᵥ y = δ *ᵥ e.α *ᵥ x) : ∃ γ, MatrixLinearNs100 e β δ γ := by
  choose y p q using h
  have c : ∀ k, (of fun i k => y (Pi.single k 1) i) *ᵥ Pi.single k 1 = y (Pi.single k 1) := fun k => mulVec_single_one _ k
  refine ⟨of fun i k => y (Pi.single k 1) i, toLin'.injective ((Pi.basisFun ℚ _).ext fun k => ?_), fun x =>
    LinearMap.congr_fun (f := LinearMap.mulRight ℚ β ∘ₗ e.ρ ∘ₗ mulVecLin _) (g := LinearMap.mulLeft ℚ β ∘ₗ e.ρ)
      ((Pi.basisFun ℚ _).ext fun k => ?_) x⟩
  · simp only [Pi.basisFun_apply, toLin'_apply, ← mulVec_mulVec, c, q]
  · simp only [Pi.basisFun_apply, LinearMap.comp_apply, mulVecLin_apply, c]; exact p _
theorem polynomial_rings_eq_of_inj_lem_26 : ConvexMeasureNs412 fun M => ∀ β β' δ γ, MatrixLinearNs100 e β δ γ → β * β' = 1 → ArtinGaloisNs846 M (β - 1) → ArtinGaloisNs846 2⁻¹ β' → ArtinGaloisNs846 M (δ - 1) → ArtinGaloisNs846 1 γ := by
  obtain ⟨l, hl⟩ := (e.ρ.prod e.α.mulVecLin).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 fun x y h => inj e (congrArg Prod.fst h) (congrArg Prod.snd h))
  obtain ⟨N, hN, h1⟩ := matrix_exists_lem_252 (matrix_linear_eq_of_matrix_lem_86 (f := fun X => of fun i (_ : Unit) => (l ∘ₗ .inl ℚ _ _) X i)
    ⟨fun _ _ => by rw [map_add]; rfl, fun _ _ => by rw [map_smul]; rfl⟩ one_pos)
  refine supp_le_lem_24 (matrix_linear_eq_lem_3854 (matrix_linear_eq_of_matrix_lem_86 (f := fun X : CoreArithmeticNs1920 B.D.n ℚ => LinearMap.toMatrix' (l ∘ₗ .inr ℚ _ _) * X * e.α)
    ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩ one_pos) (abs_exists_lem_100 fun k => matrix_linear_eq_of_matrix_lem_86
      (f := fun X => X * e.ρ (Pi.single k 1) - e.ρ (Pi.single k 1) * X) ⟨fun _ _ => by noncomm_ring, by simp [smul_sub]⟩ (Nat.mul_pos hN two_pos)))
    ?_
  rintro M - ⟨h2, h3⟩ β β' δ γ h i p p' q
  suffices ArtinGaloisNs846 (1 : ℕ) (γ - 1) by simpa using this.mvpoly_poly_eq_lem.add matrix_linear_le_lem_66
  intro j k
  have := LinearMap.congr_fun hl ((γ - 1) *ᵥ Pi.single k 1)
  change l (e.ρ _, e.α.mulVecLin _) = _ at this
  rw [← Prod.fst_add_snd (_, _), map_add] at this
  convert add_mem (h1 _ (((h3 k _ p).mul p').mono 1 (by simp)) j ()) (h2 _ q j k) using 1
  have c1 : ∀ v, e.ρ ((γ - 1) *ᵥ v) = ((β - 1) * e.ρ v - e.ρ v * (β - 1)) * β' := fun v => by
    rw [show (β - 1) * e.ρ v - e.ρ v * (β - 1) = (e.ρ (γ *ᵥ v) - e.ρ v) * β by rw [sub_mul (e.ρ _), h.2]; noncomm_ring, mul_assoc, i, mul_one,
      sub_mulVec, one_mulVec, map_sub]
  have c2 : ∀ v, (LinearMap.toMatrix' (l ∘ₗ .inr ℚ _ _) * (δ - 1) * e.α) *ᵥ v = l (0, e.α *ᵥ (γ - 1) *ᵥ v) := fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← toLin'_apply (LinearMap.toMatrix' _), toLin'_toMatrix', sub_mulVec, sub_mulVec, mulVec_sub, h.polynomial_rings_exists_lem_10,
      one_mulVec, one_mulVec]; rfl
  exact .trans (by simp) ((congrFun this j).symm.trans (congrArg₂ (· + ·) (congrArg (fun X => l (X, 0) j) (c1 _))
    ((congrFun (c2 _) j).symm.trans (congrFun (mulVec_single_one _ k) j))))
def CombinatoricsGraphNs6 : Matrix (artinGaloisDef_1040 g × artinGaloisDef_1040 g) (Fin n) ℚ :=
  LinearMap.toMatrix' (⟨⟨vec, fun _ _ => rfl⟩, fun _ _ => rfl⟩ ∘ₗ LinearMap.mulRight ℚ (J (Fin g) ℚ) ∘ₗ core_arithmetic_eq_lem_60 e)
theorem matrix_eq_lem_1846 (x : IsPolynomialRingsEqPred490 n ℚ) : CombinatoricsGraphNs6 e *ᵥ x = vec (core_arithmetic_eq_lem_60 e x * J (Fin g) ℚ) := by rw [← toLin'_apply, CombinatoricsGraphNs6, toLin'_toMatrix']; rfl
theorem matrix_linear_eq_of_matrix_lem_780 {a b : Type} (X : Matrix a a ℚ) (Y : Matrix b b ℚ) :
    mvpolyPolyMvpolyDef_106 ℝ (fromBlocks (X ⊗ₖ X) 0 0 Y) = fromBlocks (mvpolyPolyMvpolyDef_106 ℝ X ⊗ₖ mvpolyPolyMvpolyDef_106 ℝ X) 0 0 (mvpolyPolyMvpolyDef_106 ℝ Y) := by
  ext (i | i) (j | j) <;> simp [mvpolyPolyMvpolyDef_106]
theorem matrix_linear_prop_of_matrix_lem_140 {a b : Type} [DecidableEq a] [DecidableEq b] {q} {X : Matrix a a ℚ} {Y : Matrix b b ℚ} (p : ArtinGaloisNs846 q (X - 1)) (p' : ArtinGaloisNs846 1 X)
    (h : ArtinGaloisNs846 q (Y - 1)) : ArtinGaloisNs846 q (fromBlocks (X ⊗ₖ X) 0 0 Y - 1) := by
  rw [← fromBlocks_one, ← one_kronecker_one]
  rintro (i | i) (j | j)
  · convert add_mem (matrix_linear_mem_lem_1378 (q' := q) 1 (by simp) (matrix_eq_lem_2654 (p i.1 j.1) (p' i.2 j.2)))
      (matrix_linear_mem_lem_1378 1 (by simp) (matrix_eq_lem_2654 (matrix_linear_le_lem_66 i.1 j.1) (p i.2 j.2))) using 1
    change X i.1 j.1 * X i.2 j.2 - (1 : Matrix a a ℚ) i.1 j.1 * (1 : Matrix a a ℚ) i.2 j.2 = _
    simp only [Matrix.sub_apply]; ring
  exacts [sub_mem (zero_mem _) (zero_mem _), sub_mem (zero_mem _) (zero_mem _), h i j]
variable (a : CoreArithmeticStruct268) (h₀ : μ₀ ∈ matrix_linear_nonempty_lem_12 D)
include a
section
variable {e} {F : Fin r → Matrix (Fin n) (artinGaloisDef_1040 g) ℚ} (hF : MatrixLinearNs2386 e F)
include hF
theorem MatrixLinearNs2386.matrix_eq_lem_1490 {A : AbelianHeightsNs14 g ℚ} : (∃ u : CoreArithmeticNs1920 n ℚ, ∀ j, A * core_arithmetic_eq_lem_154 e j = core_arithmetic_eq_lem_154 e j * u) ↔ ∀ i j, A * (core_arithmetic_eq_lem_154 e i * F j) = core_arithmetic_eq_lem_154 e i * F j * A := by
  refine ⟨fun ⟨u, h⟩ i j => ?_, fun h => ?_⟩
  · rw [← mul_one (_ * A), ← hF.1, Finset.mul_sum, ← Matrix.mul_assoc, h, Finset.sum_eq_single j (fun k _ o => ?_) (by simp)]
    all_goals rw [mul_assoc, ← Matrix.mul_assoc A, h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (core_arithmetic_eq_lem_154 e i) (F j), hF.2.2]
    exacts [by rw [if_pos rfl, matrix_linear_exists_lem_950 e a], by simp [o.symm]]
  · rcases isEmpty_or_nonempty (Fin r) with o | ⟨⟨k⟩⟩
    · exact ⟨0, o.elim⟩
    · refine ⟨F k * A * core_arithmetic_eq_lem_154 e k, fun j => ?_⟩
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h, Matrix.mul_assoc, Matrix.mul_assoc, hF.2.2, if_pos rfl, matrix_linear_exists_lem_950 e a]
include h₀
theorem MatrixLinearNs2386.matrix_linear_mem_lem_1578 (m : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (i j) : mvpolyPolyMvpolyDef_106 ℝ (core_arithmetic_eq_lem_154 e i * F j) * artinGaloisDef_132 (tau_2 (e.σ μ).1) = artinGaloisDef_132 (tau_2 (e.σ μ).1) * mvpolyPolyMvpolyDef_106 ℝ (core_arithmetic_eq_lem_154 e i * F j) :=
  matrix_eq_zero_lem_182 fun φ => by
    rw [matrix_eq_lem_744, matrix_eq_lem_1770, matrix_exists_lem_46 e a m]
    refine ((hF.matrix_eq_lem_1490 a).1 ⟨(ad D.L ℚ (φ ∘ IsCardProdExistsPred12 μ) - absDef_436 D ℚ (φ ∘ IsCardProdExistsPred12 μ) • 1) * PolynomialRingsNs244 D ℚ, fun j => matrix_eq_lem_776 fun v => ?_⟩ i j).symm
    conv_lhs => rw [← matrix_linear_exists_lem_950 e a]
    simp only [← mulVec_mulVec, (linear_recurrence_iff_lem_94 e).1 (IsIntegralExistsPred e a h₀ _ (matrix_linear_eq_zero_lem_806 (prod_eq_lem_6 v)).1), sub_mulVec, smul_mulVec, one_mulVec]
end
theorem matrix_mem_lem_96 (m : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) : (mvpolyPolyMvpolyDef_106 ℝ (-J (Fin g) ℚ) * artinGaloisDef_132 (tau_2 (e.σ μ).1)).PosDef := by
  rw [show mvpolyPolyMvpolyDef_106 ℝ (-J (Fin g) ℚ) = -mvpolyPolyMvpolyDef_106 ℝ (J (Fin g) ℚ) from Matrix.ext fun _ _ => Rat.cast_neg _, abs_lt_lem_526, neg_mul]
  exact ((a.G.f.val_fld_574 g).1 _ (polynomial_rings_nonempty_lem e m).1.1.2).2.2.1
include h₀
theorem matrix_linear_eq_lem_10754 (m : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) {θ} (h : θ = fromBlocks (artinGaloisDef_132 (tau_2 (e.σ μ).1) ⊗ₖ artinGaloisDef_132 (tau_2 (e.σ μ).1)) 0 0 (matrixDef_210 B.D.L (e.σ μ).2)) :
    (mvpolyPolyMvpolyDef_106 ℝ (fromBlocks ((-J (Fin g) ℚ) ⊗ₖ (-J (Fin g) ℚ)) 0 0 (-matrix_linear_mem_lem_2370 B.D.L ℚ)) * θ).PosDef ∧
      θ * mvpolyPolyMvpolyDef_106 ℝ (fromRows (CombinatoricsGraphNs6 e) e.α) = mvpolyPolyMvpolyDef_106 ℝ (fromRows (CombinatoricsGraphNs6 e) e.α) * (1 + (2 : ℝ)⁻¹ • ad D.L ℝ (IsCardProdExistsPred12 μ) ^ 2) := by
  subst h
  have sq : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι ℝ} {A : Matrix ι (Fin n) ℝ}, N * A = A * ad D.L ℝ (IsCardProdExistsPred12 μ) →
      (1 + (2 : ℝ)⁻¹ • N ^ 2) * A = A * (1 + (2 : ℝ)⁻¹ • ad D.L ℝ (IsCardProdExistsPred12 μ) ^ 2) := fun h => by
    simp only [pow_two, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, h, Matrix.one_mul, Matrix.mul_one]
    rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]
  constructor
  · simp only [matrix_linear_eq_of_matrix_lem_780, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul]
    refine matrix_linear_eq_zero_of_matrix_lem_54 ((matrix_mem_lem_96 e a m).kronecker (matrix_mem_lem_96 e a m)) ?_
    rw [show mvpolyPolyMvpolyDef_106 ℝ (-matrix_linear_mem_lem_2370 B.D.L ℚ) = -mvpolyPolyMvpolyDef_106 ℝ (matrix_linear_mem_lem_2370 B.D.L ℚ) from Matrix.ext fun _ _ => Rat.cast_neg _, S.matrix_eq_lem_2404, neg_mul]
    exact (connectedComponentIn_subset _ _ (polynomial_rings_nonempty_lem e m).1.2).2
  · rw [show mvpolyPolyMvpolyDef_106 ℝ (fromRows (CombinatoricsGraphNs6 e) e.α) = fromRows (mvpolyPolyMvpolyDef_106 ℝ (CombinatoricsGraphNs6 e)) (mvpolyPolyMvpolyDef_106 ℝ e.α) by ext (i | i) j <;> rfl, fromBlocks_mul_fromRows, fromRows_mul]
    simp only [Matrix.zero_mul, add_zero, zero_add]
    congr 1
    · rw [← sq (N := 1 ⊗ₖ artinGaloisDef_132 (tau_2 (e.σ μ).1) + artinGaloisDef_132 (tau_2 (e.σ μ).1) ⊗ₖ 1) (matrix_eq_zero_lem_182 fun φ => ?_)]
      · congr 1
        simp only [pow_two, add_mul, mul_add, ← mul_kronecker_mul, one_mul, mul_one, ((a.G.f.val_fld_574 g).1 _ (polynomial_rings_nonempty_lem e m).1.1.2).1, tau_2]
        rw [← neg_one_smul ℝ (1 : AbelianHeightsNs14 g ℝ), kronecker_smul, smul_kronecker, one_kronecker_one]
        module
      · rw [matrix_eq_lem_744, matrix_eq_lem_1770, S.submodule_mem_lem_92, show Matrix.map _ φ = 1 ⊗ₖ (artinGaloisDef_132 (tau_2 (e.σ μ).1)).map φ + (artinGaloisDef_132 (tau_2 (e.σ μ).1)).map φ ⊗ₖ 1 by
          ext; simp [one_apply, apply_ite φ], matrix_exists_lem_46 e a m]
        refine matrix_eq_lem_776 fun v => ?_
        simp only [← mulVec_mulVec, matrix_eq_lem_1846, add_mulVec, kronecker_mulVec_vec, (matrix_linear_eq_lem_4314 e a h₀ _ _).1, mul_assoc, matrix_linear_eq_lem_13044 (matrix_linear_exists_lem_734 e a _).2.1, ← vec_add]
        congr 1
        simp [sub_mul, sub_eq_add_neg, add_mul, mul_assoc]
    · rw [← sq (N := ad B.D.L ℝ (mvpolyPolyMvpolyDef_106 ℝ e.α *ᵥ IsCardProdExistsPred12 μ)) (matrix_eq_zero_lem_182 fun φ => by rw [matrix_eq_lem_744, matrix_eq_lem_1770, S.submodule_mem_lem_92, S.submodule_mem_lem_92, matrix_linear_eq_zero_lem_1356, (e.matrix_linear_le_of_matrix_lem_2 _).2.1]),
        sumDef_444 e m, matrix_linear_eq_zero_lem_1314, smul_pow, smul_smul, matrixDef_210]
      norm_num
theorem matrix_linear_eq_lem_192 : ConvexMeasureNs412 fun M => ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∀ μ' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∀ (γ : IsMultiplicativeSpectrumPoint g) δ, PureShimura.IsMatrixLinearEqPred634 B.D.L B.D.y₀ δ → MatrixLinearNs2372.TensorLiouvilleNs68 M γ.1 1 → MatrixLinearNs774 M δ.1 1 →
    mvpolyPolyMvpolyDef_106 ℝ (combinatoricsGraphDef_32 γ.1) * artinGaloisDef_132 (tau_2 (e.σ μ).1) = artinGaloisDef_132 (tau_2 (e.σ μ').1) * mvpolyPolyMvpolyDef_106 ℝ (combinatoricsGraphDef_32 γ.1) → (e.σ μ').2 = arithmeticAction δ (e.σ μ).2 → ∀ x,
      (∃ y, core_arithmetic_eq_lem_60 e y = combinatoricsGraphDef_32 γ.1 * core_arithmetic_eq_lem_60 e x * (combinatoricsGraphDef_32 γ.1)⁻¹ ∧ e.α *ᵥ y = submoduleDef_162 δ *ᵥ e.α *ᵥ x) ∧ combinatoricsGraphDef_32 γ.1 * coreArithmeticDef_584 e x ∈ LinearMap.range (coreArithmeticDef_584 e) := by
  obtain ⟨F, hF⟩ := artinGaloisDef_752 e a
  refine supp_le_lem_24 (matrix_linear_eq_lem_3854 (matrix_eq_lem_1564 (fromBlocks ((-J (Fin g) ℚ) ⊗ₖ (-J (Fin g) ℚ)) 0 0 (-matrix_linear_mem_lem_2370 B.D.L ℚ)) ?_ (fromRows (CombinatoricsGraphNs6 e) e.α))
    (abs_exists_lem_100 fun i => abs_exists_lem_100 fun j => submoduleMatrixAbsDef (-J (Fin g) ℚ) (core_arithmetic_eq_lem_154 e i * F j))) ?_
  · rw [fromBlocks_transpose, ← kroneckerMap_transpose, transpose_neg, transpose_neg, matrix_eq_zero_lem_248, J_transpose]
    ext (i | i) (j | j) <;> simp
  rintro M - ⟨h, h'⟩ μ m μ' m' γ δ d p q c y x
  have s := ((a.G.f.val_fld_4024 g).2.1 γ).1
  have s' : (combinatoricsGraphDef_32 γ.1)ᵀ * -J (Fin g) ℚ * combinatoricsGraphDef_32 γ.1 = -J (Fin g) ℚ := by rw [mul_neg, neg_mul, SymplecticGroup.mem_iff'.1 s]
  have p : ArtinGaloisNs846 M (combinatoricsGraphDef_32 γ.1 - 1) := matrix_linear_prop_of_matrix_lem_290 p
  constructor
  · obtain ⟨u, hu⟩ := h (fromBlocks (combinatoricsGraphDef_32 γ.1 ⊗ₖ combinatoricsGraphDef_32 γ.1) 0 0 (submoduleDef_162 δ)) (fromBlocks (combinatoricsGraphDef_32 γ⁻¹.1 ⊗ₖ combinatoricsGraphDef_32 γ⁻¹.1) 0 0 (submoduleDef_162 δ⁻¹)) _ _ _ _
      (by simp [fromBlocks_multiply, ← mul_kronecker_mul, (matrix_linear_eq_lem_11394 γ).1, (core_arithmetic_eq_lem_376 δ).1, -SymplecticGroup.coe_inv]) (matrix_linear_prop_of_matrix_lem_140 p (polynomial_rings_eq_lem_6602 _) (matrix_linear_prop_of_matrix_lem_290 q))
      (.core_arithmetic_eq_lem_17920 (((polynomial_rings_eq_lem_6602 _).tensorKronecker (polynomial_rings_eq_lem_6602 _)).mono 1 (by simp)) matrix_eq_lem_2054 matrix_eq_lem_2054 (polynomial_rings_eq_lem_6602 _))
      (by simp only [fromBlocks_transpose, ← kroneckerMap_transpose, fromBlocks_multiply, ← mul_kronecker_mul, s', transpose_zero,
        Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]; rw [mul_neg, neg_mul, (matrix_linear_mem_lem_2736 d).matrix_linear_mem_lem_2370 (core_arithmetic_eq_lem_376 δ).1])
      (matrix_linear_eq_lem_10754 e a h₀ m rfl).1 (matrix_linear_eq_lem_10754 e a h₀ m' rfl).1 (matrix_linear_eq_lem_10754 e a h₀ m rfl).2 (matrix_linear_eq_lem_10754 e a h₀ m' rfl).2 (by
        simp only [matrix_linear_eq_of_matrix_lem_780, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul, c]
        rw [y, arithmeticAction, ← matrix_eq_lem_2276, (matrix_linear_iff_lem_194.1 (matrix_linear_mem_lem_2736 d)).matrixDef_210 (g' := mvpolyPolyMvpolyDef_106 ℝ (submoduleDef_162 δ⁻¹)) (by rw [← matrix_eq_lem_2100, (core_arithmetic_eq_lem_376 δ).1, matrix_eq_lem_1778]), mul_assoc, ← matrix_eq_lem_2100,
          (core_arithmetic_eq_lem_376 δ).2, matrix_eq_lem_1778, mul_one])
    rw [fromBlocks_mul_fromRows, fromRows_mul, fromRows_ext_iff] at hu
    simp only [Matrix.zero_mul, add_zero, zero_add] at hu
    refine ⟨u *ᵥ x, ?_, by rw [mulVec_mulVec, ← hu.2, mulVec_mulVec]⟩
    have := congrArg (· *ᵥ x) hu.1
    simp only [← mulVec_mulVec, matrix_eq_lem_1846, kronecker_mulVec_vec, vec_inj] at this
    rw [SymplecticGroup.inv_eq_symplectic_inv _ s]
    linear_combination (norm := noncomm_ring) this * J (Fin g) ℚ + core_arithmetic_eq_lem_60 e (u *ᵥ x) * J_squared (Fin g) ℚ
  · obtain ⟨u, hu⟩ := (hF.matrix_eq_lem_1490 a).2 fun i j => h' i j _ _ _ _ (matrix_linear_eq_lem_11394 γ).1 p (polynomial_rings_eq_lem_6602 _) s' (matrix_mem_lem_96 e a m') (hF.matrix_linear_mem_lem_1578 a h₀ m i j) (hF.matrix_linear_mem_lem_1578 a h₀ m' i j) c
    exact ⟨u *ᵥ x, ((linear_recurrence_iff_lem_94 e).2 fun j => by rw [mulVec_mulVec, hu, mulVec_mulVec]).symm⟩
theorem matrix_mem_lem_144 {s} (h : s ∈ G D ℚ 2) : MatrixLinearNs100 e (combinatorics_graph_eq_lem_20 1 0 (mvpolyPolyIdealDef_138 e s)) 1 (1 + ad D.L ℚ s) := by
  refine ⟨by rw [Matrix.mul_add, (e.matrix_linear_le_of_matrix_lem_2 s).2.1, matrix_linear_eq_zero_lem_952 e h, sum_eq_zero_lem_176]; simp, fun x => ?_⟩
  rw [add_mulVec, one_mulVec, matrix_eq_lem_1910, matrix_linear_eq_lem_6646 (matrix_linear_eq_lem_2146 h₀) x h, ← neg_smul, map_add, map_smul, sum_eq_lem_32 e a h₀ x, coreArithmeticDef_14 e a h,
    ((a.l.val_fld_388 g r).1 ℚ _ _ _ _ _ _ _ _ _).1, val_lt_lem_128 a (one_mem _) _ _ _ _ _ (matrix_linear_exists_lem_734 e a x).2.1]
  simp [matrixLinearDef_962]
theorem finrank_exists_of_card_abs_lem : ConvexMeasureNs412 fun M => ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∀ μ' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∀ (β : IsMultiplicativeSpectrumPoint (g + r)) δ, MatrixLinearNs1276 β → PureShimura.IsMatrixLinearEqPred634 B.D.L B.D.y₀ δ →
    MatrixLinearNs2372.TensorLiouvilleNs68 M (OptimalSubvarieties.artin_galois_mem_lem_1100 β.1) 1 → (∀ i j, (M : ℤ) ∣ β.1 (matrix_linear_eq_lem_9940 g r (.inl i)) (.inr (Fin.natAdd g j))) → MatrixLinearNs774 M δ.1 1 →
      e.σ μ' = (MatrixLinearNs2372.arithmeticAction β.1 (e.σ μ).1, arithmeticAction δ (e.σ μ).2) → ∃ γ, ArtinGaloisNs846 1 γ ∧ MatrixLinearNs100 e (combinatoricsGraphDef_32 β.1) (submoduleDef_162 δ) γ := by
  refine supp_le_lem_24 (matrix_linear_eq_lem_3854 (matrix_linear_eq_lem_3854 (matrix_linear_eq_lem_192 e a h₀) (polynomial_rings_eq_of_inj_lem_26 e)) (Q := (2 ∣ ·)) ⟨2, two_pos, fun _ _ h => h⟩)
    ?_
  rintro M - ⟨⟨h, h'⟩, k, hk⟩ μ m μ' m' β δ p d c1 c2 matrix_linear_eq_lem_12938 w
  obtain ⟨-, γ, b, c, e1, e2⟩ := (a.l.val_fld_346 g r).2.2.1 β p
  have s := ((a.G.f.val_fld_4024 g).2.1 γ).1
  have hb : ArtinGaloisNs846 M (b.map (Int.cast : ℤ → ℚ)) := by
    rw [← (congrArg (IsMatrixCardAbsExistsPred _ _) e2).trans (matrix_linear_eq_lem_11410 ..)]
    exact matrix_linear_eq_of_matrix_lem_1442 (Z := β.1.submatrix _ _) c2
  have hc := polynomial_rings_eq_lem_6602 c
  generalize b.map (Int.cast : ℤ → ℚ) = b, c.map (Int.cast : ℤ → ℚ) = c at e2 hb hc
  have key := fun (φ : ℂ →ₗ[ℚ] ℚ) t A v S (u : e.ρ (φ ∘ ((2 * I) • μ)) = linearRecurrenceDef t A v S) (i : PolynomialRingsNs660 A) => core_arithmetic_eq_lem_304 e a (x := φ ∘ ((2 * I) • μ'))
    ((IsUnit.of_mul_eq_one _ (e2 ▸ (matrix_linear_eq_lem_11394 β).1)).mul_right_cancel (.trans (by
      have := congrArg (Matrix.map · φ) (matrix_linear_mem_lem_1110 a p (polynomial_rings_nonempty_lem e m).1.1).2
      simp only [matrix_eq_lem_744, matrix_eq_lem_1770, show MatrixLinearNs2372.arithmeticAction β.1 (e.σ μ).1 = _ from (congrArg Prod.fst w).symm, (polynomial_rings_nonempty_lem e m).2.2, (polynomial_rings_nonempty_lem e m').2.2, matrix_linear_eq_of_matrix_lem_386] at this
      rwa [← e2, ← u]) (val_lt_lem_128 a s b ((2 : ℚ)⁻¹ • c) t v S i)))
  replace h := h μ m μ' m' γ δ d (e1 ▸ c1) matrix_linear_eq_lem_12938 (matrix_eq_zero_lem_182 fun φ => by
    rw [matrix_eq_lem_744, matrix_eq_lem_1770, matrix_exists_lem_46 e a m, matrix_exists_lem_46 e a m', show core_arithmetic_eq_lem_60 e (φ ∘ IsCardProdExistsPred12 μ') = _ from (key (φ ∘ₗ reLm.restrictScalars ℚ) _ _ _ _ (sum_eq_lem_32 e a h₀ _)
      (matrix_linear_exists_lem_734 e a _).2.1).1, inv_eq_right_inv (matrix_linear_eq_lem_11394 γ).1, mul_assoc, (matrix_linear_eq_lem_11394 γ).2, mul_one]; rfl) (congrArg Prod.snd w)
  have r1 : ∀ x, ∀ v ∈ LinearMap.range (coreArithmeticDef_584 e), core_arithmetic_eq_lem_60 e x * v ∈ LinearMap.range (coreArithmeticDef_584 e) := by
    rintro x _ ⟨y, rfl⟩
    exact ⟨_, by rw [← IsIntegralExistsPred e a h₀ x (matrix_linear_eq_zero_lem_806 (prod_eq_lem_6 y)).1, (polynomial_rings_eq_lem_3520 e a y).2.1]⟩
  have r2 : ∀ v ∈ LinearMap.range (coreArithmeticDef_584 e), ∀ v' ∈ LinearMap.range (coreArithmeticDef_584 e), matrixLinearDef_962 v v' ∈ LinearMap.range (mvpolyPolyIdealDef_138 e) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨_, by rw [← core_arithmetic_eq_lem_9548 e a h₀ (matrix_linear_eq_zero_lem_806 (prod_eq_lem_6 x)).1 (matrix_linear_eq_zero_lem_806 (prod_eq_lem_6 y)).1, (polynomial_rings_eq_lem_3520 e a y).2.1, (polynomial_rings_eq_lem_3520 e a x).2.1]⟩
  obtain ⟨φ, q⟩ := matrix_eq_lem_888 e a
  obtain ⟨-, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := key φ _ _ _ _ (q μ m _ rfl).1 (by simp [PolynomialRingsNs660])
  simp only [mul_zero, zero_mul, Matrix.zero_mul, sub_zero, one_smul, (matrix_linear_eq_zero_lem_1312 _).2.1, smul_zero, mul_one, smul_smul] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  have coreArithmeticDef_2492 : b ∈ LinearMap.range (coreArithmeticDef_584 e) := by
    rw [← sub_eq_iff_eq_add'.2 linear_recurrence_eq_lem_486]; exact sub_mem ⟨_, rfl⟩ (h _).2
  obtain ⟨z, hz⟩ : (2 : ℚ)⁻¹ • c ∈ LinearMap.range (mvpolyPolyIdealDef_138 e) := Submodule.smul_mem _ _ (by
    rw [mul_inv_cancel₀ two_ne_zero, one_smul] at linear_recurrence_eq_lem_500
    rw [← sub_eq_iff_eq_add'.2 linear_recurrence_eq_lem_500]; exact sub_mem ⟨_, rfl⟩ (add_mem ⟨_, rfl⟩ (r2 _ coreArithmeticDef_2492 _ (h _).2)))
  rw [← (polynomial_rings_eq_lem_3520 e a z).2.2] at hz
  have log_sum_prod_exists_lem := log_sum_prod_exists_lem (D := D) z
  generalize BinaryPolynomial D ℚ *ᵥ z = z at hz log_sum_prod_exists_lem
  obtain ⟨u, hu⟩ := matrix_linear_eq_zero_of_matrix_lem_102 e (β := combinatorics_graph_eq_lem_20 (combinatoricsGraphDef_32 γ.1) b 0) (δ := submoduleDef_162 δ) fun x => by
    obtain ⟨⟨y, core_arithmetic_le_lem_1694, y2⟩, h_val_hyp_172⟩ := h x
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := add_mem (sub_mem h_val_hyp_172 (r1 y _ coreArithmeticDef_2492)) (Submodule.smul_mem _ (-absDef_436 D ℚ x) coreArithmeticDef_2492)
    obtain ⟨t, ht⟩ := sub_mem (add_mem (LinearMap.mem_range_self _ x) (r2 _ coreArithmeticDef_2492 _ h_val_hyp_172)) (Submodule.smul_mem _ (2 : ℚ)⁻¹ (r2 _ coreArithmeticDef_2492 _ (r1 y _ coreArithmeticDef_2492)))
    obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := mk e a (-absDef_436 D ℚ x) y v t
    exact ⟨u, by rw [sum_eq_lem_32 e a h₀ x, val_lt_lem_128 a s _ _ _ _ _ (matrix_linear_exists_lem_734 e a x).2.1, u1, core_arithmetic_eq_lem_15176, ht, core_arithmetic_le_lem_1694, smul_zero, add_zero], core_arithmetic_eq_lem_20322.trans y2⟩
  have matrix_linear_eq_lem_9940 : combinatorics_graph_eq_lem_20 1 0 (mvpolyPolyIdealDef_138 e z) * combinatorics_graph_eq_lem_20 (combinatoricsGraphDef_32 γ.1) b 0 = combinatoricsGraphDef_32 β.1 := by
    rw [(((a.l.val_fld_346 g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, e2, hz]; simp [matrixLinearDef_962]
  have core_arithmetic_le_lem_4728 : ArtinGaloisNs846 2⁻¹ (combinatorics_graph_eq_lem_20 1 (0 : MatrixLinearNs2262 g r ℚ) (mvpolyPolyIdealDef_138 e z) - 1) :=
    matrix_linear_prop_lem_1692 (by simpa using matrix_eq_lem_2054) matrix_eq_lem_2054 (by simpa using matrix_eq_lem_2054) (by simpa [hz] using hc.matrix_linear_le_lem_2338 2⁻¹)
  have IsPolynomialRingsIffPred36 : ArtinGaloisNs846 1 (ad D.L ℚ z) := by
    have := e.polynomial_rings_ne_zero_of_matrix_abs_lem z log_sum_prod_exists_lem fun i j => by
      obtain ⟨k, hk⟩ := core_arithmetic_le_lem_4728 i j
      rw [coreArithmeticDef_14 e a log_sum_prod_exists_lem, show linearRecurrenceDef 0 0 0 (mvpolyPolyIdealDef_138 e z) i j = (combinatorics_graph_eq_lem_20 1 (0 : MatrixLinearNs2262 g r ℚ) (mvpolyPolyIdealDef_138 e z) - 1) i j by
        obtain ⟨i, rfl⟩ := (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r).surjective i
        obtain ⟨j, rfl⟩ := (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r).surjective j
        rcases i with i | i | i <;> rcases j with j | j | j <;> simp [combinatorics_graph_eq_lem_20, linearRecurrenceDef, core_arithmetic_eq_lem_17920, one_apply], ← hk]
      simp [mul_left_comm]
    intro i j
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact sum_mem fun k _ => ⟨(z k).num * D.L.c k i j, by simp [Rat.coe_int_num_of_den_eq_one (this k)]⟩
  refine ⟨_, (matrix_linear_le_lem_66.add IsPolynomialRingsIffPred36).artin_galois_iff_lem_86 (h' _ (combinatoricsGraphDef_32 β⁻¹.1 * combinatorics_graph_eq_lem_20 1 0 (mvpolyPolyIdealDef_138 e z)) _ _ hu (mul_eq_one_comm.1 (by rw [mul_assoc, matrix_linear_eq_lem_9940, (matrix_linear_eq_lem_11394 β).2]))
    (matrix_linear_prop_lem_1692 (matrix_linear_prop_of_matrix_lem_290 (e1 ▸ c1)) hb ((hb.mvpoly_poly_eq_lem_4.artin_galois_iff_lem_86 matrix_linear_eq_lem_5636).artin_galois_iff_lem_86 (polynomial_rings_eq_lem_6602 _)) (matrix_eq_lem_2054.core_arithmetic_prop_lem_12 ((((hb.mvpoly_poly_eq_lem_4.artin_galois_iff_lem_86 matrix_linear_eq_lem_5636).mul hb).matrix_linear_le_lem_2338 _).mono k ?_)))
    ((polynomial_rings_eq_lem_6602 _).artin_galois_le_lem_818 ?_) (matrix_linear_prop_of_matrix_lem_290 matrix_linear_eq_lem_12938)), by simpa [matrix_linear_eq_lem_9940] using (matrix_mem_lem_144 e a h₀ log_sum_prod_exists_lem).mul hu⟩
  · rw [hk]; push_cast; ring
  · simpa using core_arithmetic_le_lem_4728.add (matrix_linear_le_lem_66.mono 2 (by simp))
end MixedShimura.ProjectiveVarieties
