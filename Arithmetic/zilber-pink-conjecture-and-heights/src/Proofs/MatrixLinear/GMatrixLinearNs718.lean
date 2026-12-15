import Proofs.MatrixLinear.GSpanCoreArithmetic926
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.G
open Matrix Complex MatrixLinearNs2372 Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_30 complexAnalyticDef_136)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs1746 ConvexMeasureNs1988 complexAnalyticDef_70 complexAnalyticDef_68 submoduleDef_244 submoduleDef_294 complexAnalyticDef_62 complexAnalyticDef_72 matrix_linear_eq_lem_120 ArtinGaloisClosureNs ConvexMeasureNs104)
open MatrixLinearNs2372.ComplexAnalyticNs108.G hiding subsetEqualIndicator matrix_linear_prop_of_matrix_lem
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

structure MatrixLinearNs718 : Prop where
  (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (m1 : IsMatrixLinearIffPred110) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_1812 : IsDetIffPred6) (val_fld_5106 : IsMatrixLinearIffPred6) (val_fld_2816 : IsMatrixLinearMemPred62) (val_fld_3294 : IsMatrixLinearIffPred28) (val_fld_146 : IsMatrixLinearIffPred48)
section
variable {K : Type} [Field K] [CharZero K] [Algebra ℚ K]
omit [Algebra ℚ K] in
theorem matrix_linear_eq_lem_9756 : coreArithmeticDef_926 K (primeDef g r ℚ) = primeDef g r K := abs_lt_lem_322 (Rat.castHom K)
omit [Algebra ℚ K] in
theorem matrix_linear_eq_lem_12232 : coreArithmeticDef_926 K (pp g r ℚ) = pp g r K := ideal_le_lem_10 (Rat.castHom K)
omit [Algebra ℚ K] in
theorem matrix_linear_eq_lem_9458 {G : ℕ} {A : AbelianHeightsNs14 G ℚ} (h : PolynomialRingsNs660 A) : PolynomialRingsNs660 (coreArithmeticDef_926 K A) := by
  have := congrArg (coreArithmeticDef_926 K) h
  rwa [matrix_eq_lem_2126, matrix_eq_lem_2582, matrix_eq_lem_2582, abs_lt_lem_436, matrix_eq_zero_lem_274] at this
omit [CharZero K] in
theorem matrix_linear_eq_lem_11670 {G : ℕ} {Y : AbelianHeightsNs14 G K} (h : PolynomialRingsNs660 Y) (l : K →ₗ[ℚ] ℚ) : PolynomialRingsNs660 (Y.map l) := by
  have := congrArg (fun M : AbelianHeightsNs14 G K => M.map l) h
  simp only [← abs_lt_lem_436 (K := K), matrix_eq_lem_1312, matrix_eq_lem_2970, matrix_eq_lem_2876, Matrix.map_zero _ (map_zero l)] at this
  exact this
omit [Algebra ℚ K] in
theorem MatrixLinearSpanNs2.coreArithmeticDef_926 {c : ℚ} {A : AbelianHeightsNs14 (g + r) ℚ} (h : MatrixLinearSpanNs2 c A) : MatrixLinearSpanNs2 (c : K) (coreArithmeticDef_926 K A) :=
  ⟨matrix_linear_eq_lem_9458 h.1, by rw [← matrix_linear_eq_lem_9756, ← matrix_eq_lem_2582, h.2, matrix_eq_lem_1316]⟩
theorem MatrixLinearSpanNs2.artin_galois_le_lem_818 {c : K} {Y : AbelianHeightsNs14 (g + r) K} (h : MatrixLinearSpanNs2 c Y) (l : K →ₗ[ℚ] ℚ) : MatrixLinearSpanNs2 (l c) (Y.map l) :=
  ⟨matrix_linear_eq_lem_11670 h.1 l, by rw [← matrix_eq_lem_2876, matrix_linear_eq_lem_9756, h.2, ← matrix_linear_eq_lem_9756, matrix_eq_lem_652]⟩
end
def matrix_linear_eq_of_matrix_lem_4 (g r : ℕ) : Lie (g + r) := matrixLinearDef_438 (fun A => ∃ c, MatrixLinearSpanNs2 c A) ⟨0, matrix_linear_eq_lem_6800⟩ (fun _ _ ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.add k⟩)
  (fun c _ ⟨_, h⟩ => ⟨_, h.smul c⟩) fun _ _ ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.matrix_linear_le_of_matrix_lem_2 k⟩
theorem matrix_linear_iff_lem_1000 {𝔲 : Sub r} {T : ArtinGaloisNs1088 (g + r)} {A : AbelianHeightsNs14 (g + r) ℚ} :
    A ∈ combinatorics_graph_mem_lem_360 𝔲 T ↔ (∀ b ∈ tensorLiouvilleDef_70 𝔲 T, A * b - b * A ∈ tensorLiouvilleDef_70 𝔲 T) ∧ IsTensorLiouvilleExistsPred10 A :=
  (LieSubalgebra.mem_inf _ _ _).trans (and_congr matrix_linear_iff_lem_1230 ⟨fun h => polynomial_rings_ne_zero_lem_164.2
    (LieSubalgebra.lieSpan_le (K := matrix_linear_eq_of_matrix_lem_4 g r).2 (fun _ h => polynomial_rings_ne_zero_lem_164.1 h) h), fun h => LieSubalgebra.subset_lieSpan h⟩)
theorem mvpoly_poly_iff_lem_178 {G : ℕ} {𝔩 : Lie G} {Y : AbelianHeightsNs14 G ℂ} : Y ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔩 ↔ ∀ l : ℂ →ₗ[ℚ] ℚ, Y.map l ∈ 𝔩 :=
  matrix_linear_mem_of_submodule_matrix_lem_38 (U := 𝔩.toSubmodule)
theorem submodule_le_lem_112 {G : ℕ} {𝔩 : Lie G} {A : AbelianHeightsNs14 G ℚ} (h : A ∈ 𝔩) : coreArithmeticDef_926 ℂ A ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔩 := submodule_matrix_mem_lem_40 (U := 𝔩.toSubmodule) h
theorem submodule_le_lem_38 {G : ℕ} {𝔩 h_step_hyp_27536 : Lie G} (h : 𝔩 ≤ h_step_hyp_27536) : OptimalSubvarieties.core_arithmetic_le_lem 𝔩 ≤ OptimalSubvarieties.core_arithmetic_le_lem h_step_hyp_27536 := Submodule.span_mono (Set.image_mono h)
theorem linear_recurrence_eq_zero_lem_28 {G : ℕ} {U V W : Lie G} (h : ∀ A ∈ U, ∀ B ∈ V, A * B - B * A ∈ W) :
    ∀ Y ∈ OptimalSubvarieties.core_arithmetic_le_lem U, ∀ Z ∈ OptimalSubvarieties.core_arithmetic_le_lem V, Y * Z - Z * Y ∈ OptimalSubvarieties.core_arithmetic_le_lem W :=
  matrix_linear_mem_of_submodule_matrix_lem_30 (U := U.toSubmodule) (V := V.toSubmodule) (W := W.toSubmodule) h
theorem submodule_abs_exists_lem_10 {𝔩 : Lie (g + r)} (h : ∀ A ∈ 𝔩, IsTensorLiouvilleExistsPred10 A) {Y : AbelianHeightsNs14 (g + r) ℂ} (hY : Y ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔩) : ∃ c, MatrixLinearSpanNs2 c Y := by
  induction hY using Submodule.span_induction with
  | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; obtain ⟨c, hc⟩ := polynomial_rings_ne_zero_lem_164.1 (h A hA); exact ⟨_, hc.coreArithmeticDef_926⟩
  | zero => exact ⟨0, matrix_linear_eq_lem_6800⟩
  | add x y _ _ hx hy => exact ⟨_, hx.choose_spec.add hy.choose_spec⟩
  | smul a x _ hx => exact ⟨_, hx.choose_spec.smul a⟩
theorem matrix_eq_lem_1514 {A : AbelianHeightsNs14 (g + r) ℚ} (h : IsTensorLiouvilleExistsPred10 A) {γ : IsMultiplicativeSpectrumPoint (g + r)} (k : MatrixLinearNs1276 γ) : IsTensorLiouvilleExistsPred10 (complexAnalyticDef_136 ℚ γ A) :=
  polynomial_rings_ne_zero_lem_164.2 ((polynomial_rings_ne_zero_lem_164.1 h).imp fun _ h => h.MatrixLinearNs2008 k)
theorem matrix_eq_lem_692 {m n k : Type} [Fintype n] (A : Matrix m n ℝ) (B : Matrix n k ℝ) : matrixMatrixDef_14 (A * B) = matrixMatrixDef_14 A * matrixMatrixDef_14 B :=
  Matrix.map_mul (f := ofRealHom)
theorem matrix_eq_lem_682 {m n : Type} (A B : Matrix m n ℝ) : matrixMatrixDef_14 (A - B) = matrixMatrixDef_14 A - matrixMatrixDef_14 B := by ext; simp [matrixMatrixDef_14]
theorem matrix_linear_eq_of_matrix_lem_1142 {m n : Type} (A : Matrix m n ℚ) : matrixMatrixDef_14 (coreArithmeticDef_926 ℝ A) = coreArithmeticDef_926 ℂ A := by ext; simp [matrixMatrixDef_14]
theorem matrix_linear_eq_lem_13796 {G : ℕ} (γ : IsMultiplicativeSpectrumPoint G) (A : AbelianHeightsNs14 G ℝ) : matrixMatrixDef_14 (complexAnalyticDef_136 ℝ γ A) = complexAnalyticDef_136 ℂ γ (matrixMatrixDef_14 A) := by
  rw [complexAnalyticDef_136, matrix_eq_lem_692, matrix_eq_lem_692, ← submodule_matrix_mem_lem_28 (K := ℝ) γ, ← submodule_matrix_mem_lem_28 (K := ℝ) γ⁻¹, matrix_linear_eq_of_matrix_lem_1142, matrix_linear_eq_of_matrix_lem_1142, submodule_matrix_mem_lem_28, submodule_matrix_mem_lem_28]; rfl

namespace MatrixLinearNs718
variable (F : MatrixLinearNs718) {T : ArtinGaloisNs1088 (g + r)} {𝔲 : Sub r}
include F
theorem matrix_linear_eq_lem_13516 (h : T ∈ absDef_574 g r) : OptimalSubvarieties.ConvexMeasureNs1540 (OptimalSubvarieties.submoduleDef_14 T) T := ((F.val_fld_5106 g r).2.2 T h).1
theorem matrix_linear_le_lem_1848 (h : T ∈ absDef_574 g r) {𝔥 : Lie (g + r)} (k : matrixLinearDef_1292 T ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔥) : OptimalSubvarieties.submoduleDef_14 T ≤ 𝔥 := ((F.val_fld_5106 g r).2.2 T h).2.1 𝔥 k
theorem matrix_linear_eq_lem_9732 (h : T ∈ absDef_574 g r) (u : PolynomialRingsNs2078 𝔲) : OptimalSubvarieties.ConvexMeasureNs1540 (tensorLiouvilleDef_70 𝔲 T) T := (((F.val_fld_5106 g r).2.2 T h).2.2.2.2.2 𝔲 u).1
theorem matrix_linear_prop_lem_2132 {𝔥 : Lie (g + r)} (h : OptimalSubvarieties.ConvexMeasureNs1540 𝔥 T) : OptimalSubvarieties.ArtinGaloisNs1668 𝔥 T := (((F.val_fld_5106 g r).2.2 T h.1).2.2.1 𝔥 h).1
theorem matrix_linear_iff_lem_1104 (h : T ∈ absDef_574 g r) {𝔩 : Lie (g + r)} (k : ∀ A ∈ 𝔩, IsTensorLiouvilleExistsPred10 A) : OptimalSubvarieties.ArtinGaloisNs1668 𝔩 T ↔ OptimalSubvarieties.submoduleDef_14 T ≤ 𝔩.normalizer :=
  ((F.val_fld_5106 g r).2.2 T h).2.2.2.1 𝔩 k
theorem matrix_linear_mem_lem_2684 (h : T ∈ absDef_574 g r) : MatrixLinearSpanNs2 (-I) (matrixLinearDef_1292 T) :=
  ⟨(submodule_abs_exists_lem_10 (F.matrix_linear_eq_lem_13516 h).2.1 (F.matrix_linear_eq_lem_13516 h).2.2).choose_spec.1, convex_measure_iff_lem_120.1 (((F.val_fld_1812 g r T h).2.1 _).2 rfl).2.2⟩
theorem matrix_linear_eq_zero_of_det_lem_22 (h : T ∈ absDef_574 g r) : matrixLinearDef_1292 T * matrixLinearDef_1292 T = -1 := by
  have d := (F.val_fld_1812 g r T h).1.isUnit
  have e : (fromBlocks (I • 1) 0 0 (-I • 1) : AbelianHeightsNs14 (g + r) ℂ) * fromBlocks (I • 1) 0 0 (-I • 1) = -1 := by
    rw [← fromBlocks_one, fromBlocks_neg, fromBlocks_multiply]; simp [smul_smul]
  unfold matrixLinearDef_1292
  generalize (fromBlocks (I • 1) 0 0 (-I • 1) : AbelianHeightsNs14 (g + r) ℂ) = D at e
  linear_combination (norm := noncomm_ring) matrixLinearDef_1116 T * D * nonsing_inv_mul _ d * D * (matrixLinearDef_1116 T)⁻¹ + matrixLinearDef_1116 T * e * (matrixLinearDef_1116 T)⁻¹
    - mul_nonsing_inv _ d
theorem matrix_linear_eq_lem_12902 {R : Type} [Field R] (c : R) (a : AbelianHeightsNs14 g R) (v : OptimalSubvarieties.MatrixLinearNs2262 g r R) (S : MatrixLinearNs1734 r R) : artin_galois_mem_lem_1100 (linearRecurrenceDef c a v S) = a :=
  ((F.m1 g r).1 R c c c a a v v S S).2.2.1
theorem matrix_linear_eq_lem_10328 (h : T ∈ absDef_574 g r) : artin_galois_mem_lem_1100 (matrixLinearDef_1292 T) = matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T)) := by rw [(F.val_fld_1812 g r T h).2.2.1, F.matrix_linear_eq_lem_12902]
theorem polynomialRingsDef_1072 {γ : IsMultiplicativeSpectrumPoint (g + r)} (k : MatrixLinearNs1276 γ) : IsMatrixLinearMemPred2 (combinatoricsGraphDef_32 γ.1) := ((F.log_sum_prod_exists_lem g r).2.2.1 γ k).1
theorem matrix_linear_eq_lem_6006 {G : ℕ} (γ : AbelianHeightsNs14 G ℤ) (τ : ArtinGaloisNs1088 G) : arithmeticAction γ τ = artinGaloisDef_1512 (combinatoricsGraphDef_32 γ) τ := (F.sqrtNormIntegralDef G).1 γ τ
theorem matrix_linear_mem_lem_830 (h : T ∈ absDef_574 g r) {γ : IsMultiplicativeSpectrumPoint (g + r)} (k : MatrixLinearNs1276 γ) :
    arithmeticAction γ.1 T ∈ absDef_574 g r ∧ matrixLinearDef_1292 (arithmeticAction γ.1 T) = complexAnalyticDef_136 ℂ γ (matrixLinearDef_1292 T) := by
  obtain ⟨a, b, -⟩ := (F.val_fld_1812 g r T h).2.2.2 _ (F.polynomialRingsDef_1072 k)
  rw [F.matrix_linear_eq_lem_6006, b, show OptimalSubvarieties.toC (combinatoricsGraphDef_32 γ.1) = complexAnalyticDef_30 ℂ γ from submodule_matrix_mem_lem_28 γ, matrix_eq_lem_544]
  exact ⟨a, rfl⟩
theorem matrix_linear_eq_lem_5850 (h : T ∈ absDef_574 g r) {γ δ : IsMultiplicativeSpectrumPoint (g + r)} (k : MatrixLinearNs1276 γ) (k' : MatrixLinearNs1276 δ) :
    arithmeticAction (γ * δ).1 T = arithmeticAction γ.1 (arithmeticAction δ.1 T) := by
  rw [F.matrix_linear_eq_lem_6006, F.matrix_linear_eq_lem_6006, F.matrix_linear_eq_lem_6006, Submonoid.coe_mul, ComplexAnalyticNs108.G.matrix_eq_lem_772]
  exact ((F.val_fld_1812 g r T h).2.2.2 _ (F.polynomialRingsDef_1072 k')).2.2 _ (F.polynomialRingsDef_1072 k)
theorem matrix_linear_eq_lem_3418 (h : T ∈ absDef_574 g r) {γ : IsMultiplicativeSpectrumPoint (g + r)} (k : MatrixLinearNs1276 γ) : arithmeticAction (γ⁻¹).1 (arithmeticAction γ.1 T) = T := by
  rw [← F.matrix_linear_eq_lem_5850 h (matrix_linear_eq_lem_3084 k) k, inv_mul_cancel, ComplexAnalyticNs108.G.core_arithmetic_eq_lem_248 F.sqrtNormIntegralDef]
theorem matrix_eq_lem_1976 (h : T ∈ absDef_574 g r) {γ : IsMultiplicativeSpectrumPoint (g + r)} (k : MatrixLinearNs1276 γ) {γ₀ : IsMultiplicativeSpectrumPoint g} (e : γ₀.1 = artin_galois_mem_lem_1100 γ.1) :
    tau_2 (arithmeticAction γ.1 T) = arithmeticAction γ₀.1 (tau_2 T) := by
  obtain ⟨a, b⟩ := F.matrix_linear_mem_lem_830 h k
  obtain ⟨c, d⟩ := matrix_linear_eq_lem_13876 F.sqrtNormIntegralDef γ₀ (τ := tau_2 T) h.2
  refine (F.l1 g).2.1 a.2 c (Matrix.map_injective ofReal_injective ?_)
  change matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 _)) = matrixMatrixDef_14 _
  rw [← F.matrix_linear_eq_lem_10328 a, b, matrix_linear_eq_lem_2514 (F.matrix_linear_mem_lem_2684 h) k e, F.matrix_linear_eq_lem_10328 h, d, matrix_linear_eq_lem_13796]
theorem cont_eq_of_det_lem : ContinuousOn matrixLinearDef_1292 (absDef_574 g r) := fun T h => by
  have c1 : Continuous (matrixDef_106 : ArtinGaloisNs1088 (g + r) → _) := continuous_matrix fun a b => by
    rcases a with a | a
    · exact continuous_id.matrix_elem a b
    · exact continuous_const
  have c2 : Continuous (matrixLinearDef_1116 : ArtinGaloisNs1088 (g + r) → _) := continuous_matrix fun a b => by
    rcases b with b | b
    · exact c1.matrix_elem a b
    · induction b using Fin.addCases with
      | left b => simpa [matrixLinearDef_1116] using (c1.matrix_elem a (Fin.castAdd r b)).star
      | right b => simpa [matrixLinearDef_1116] using continuous_const
  have e : (fun T : ArtinGaloisNs1088 (g + r) => (matrixLinearDef_1116 T)⁻¹) = fun T => ((matrixLinearDef_1116 T).det)⁻¹ • (matrixLinearDef_1116 T).adjugate := by
    funext σ; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have matrix_linear_eq_lem_12938 : ContinuousAt (fun T : ArtinGaloisNs1088 (g + r) => (matrixLinearDef_1116 T)⁻¹) T :=
    e ▸ ((c2.matrix_det.continuousAt).inv₀ (F.val_fld_1812 g r T h).1).smul c2.matrix_adjugate.continuousAt
  exact ((c2.continuousAt.mul continuousAt_const).mul matrix_linear_eq_lem_12938).continuousWithinAt
theorem matrix_linear_exists_lem_154 {R : Type} [Field R] {c : R} {A : AbelianHeightsNs14 (g + r) R} (h : MatrixLinearSpanNs2 c A) :
    ∃ (v : OptimalSubvarieties.MatrixLinearNs2262 g r R) (S : MatrixLinearNs1734 r R), PolynomialRingsNs660 (artin_galois_mem_lem_1100 A) ∧ S.IsSymm ∧ A = linearRecurrenceDef (-c) (artin_galois_mem_lem_1100 A) v S := by
  obtain ⟨a, v, S, h1, h2, h3⟩ := ((F.m1 g r).2.1 R A (-c)).1 ⟨h.1, by rw [neg_neg]; exact convex_measure_iff_lem_120.2 h.2⟩
  have : artin_galois_mem_lem_1100 A = a := by rw [h3, F.matrix_linear_eq_lem_12902]
  exact ⟨v, S, this ▸ h1, h2, this ▸ h3⟩
theorem matrix_linear_eq_lem_6970 {R : Type} [Field R] (c c' : R) {a a' : AbelianHeightsNs14 g R} (v v' : OptimalSubvarieties.MatrixLinearNs2262 g r R) (S S' : MatrixLinearNs1734 r R) (h : PolynomialRingsNs660 a)
    (h' : PolynomialRingsNs660 a') : linearRecurrenceDef c a v S * linearRecurrenceDef c' a' v' S' - linearRecurrenceDef c' a' v' S' * linearRecurrenceDef c a v S =
      linearRecurrenceDef 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (matrixLinearDef_962 v v' + (2 * c') • S - (2 * c) • S') :=
  ((F.m1 g r).1 R c c' c a a' v v' S S').2.2.2.2 h h'
theorem matrix_linear_mem_lem_2518 {A u : AbelianHeightsNs14 (g + r) ℚ} (h : IsTensorLiouvilleExistsPred10 A) (hu : u ∈ subsetEqualIndicator g 𝔲) : A * u - u * A ∈ subsetEqualIndicator g 𝔲 := by
  obtain ⟨c, h⟩ := polynomial_rings_ne_zero_lem_164.1 h
  obtain ⟨v, S, h1, -, h3⟩ := F.matrix_linear_exists_lem_154 h
  obtain ⟨S', k, rfl⟩ := ((F.m1 g r).2.2.1 𝔲 u).1 hu
  refine ((F.m1 g r).2.2.1 𝔲 _).2 ⟨(2 * c) • S', 𝔲.smul_mem _ k, ?_⟩
  rw [h3, F.matrix_linear_eq_lem_6970 _ _ _ _ _ _ h1 tendsto_sum_mem_lem_12]
  simp [matrixLinearDef_962]
theorem artin_galois_le_lem_2424 (h : T ∈ absDef_574 g r) (u : PolynomialRingsNs2078 𝔲) : tensorLiouvilleDef_70 𝔲 T ≤ combinatorics_graph_mem_lem_360 𝔲 T := fun A hA =>
  matrix_linear_iff_lem_1000.2 ⟨fun _ hb => matrix_linear_mem_of_submodule_lem_232 hA hb, (F.matrix_linear_eq_lem_9732 h u).2.1 A hA⟩
theorem matrix_linear_mem_lem_1506 (h : T ∈ absDef_574 g r) (u : PolynomialRingsNs2078 𝔲) : OptimalSubvarieties.ConvexMeasureNs1540 (combinatorics_graph_mem_lem_360 𝔲 T) T :=
  ⟨h, fun _ hA => (matrix_linear_iff_lem_1000.1 hA).2, submodule_le_lem_38 (F.artin_galois_le_lem_2424 h u) (F.matrix_linear_eq_lem_9732 h u).2.2⟩
theorem matrix_linear_mem_lem_2450 (h : T ∈ absDef_574 g r) (u : PolynomialRingsNs2078 𝔲) {Y : AbelianHeightsNs14 (g + r) ℂ} (k : Y ∈ OptimalSubvarieties.core_arithmetic_le_lem (combinatorics_graph_mem_lem_360 𝔲 T)) :
    Y * matrixLinearDef_1292 T - matrixLinearDef_1292 T * Y ∈ OptimalSubvarieties.core_arithmetic_le_lem (tensorLiouvilleDef_70 𝔲 T) := linear_recurrence_eq_zero_lem_28 (fun _ hA => (matrix_linear_iff_lem_1000.1 hA).1) Y k _ (F.matrix_linear_eq_lem_9732 h u).2.2
theorem matrix_linear_mem_lem_1916 (h : T ∈ absDef_574 g r) (u : PolynomialRingsNs2078 𝔲) {A : AbelianHeightsNs14 (g + r) ℚ} (hA : IsTensorLiouvilleExistsPred10 A)
    (k : coreArithmeticDef_926 ℂ A * matrixLinearDef_1292 T - matrixLinearDef_1292 T * coreArithmeticDef_926 ℂ A ∈ OptimalSubvarieties.core_arithmetic_le_lem (combinatorics_graph_mem_lem_360 𝔲 T)) : A ∈ combinatorics_graph_mem_lem_360 𝔲 T := by
  have linear_recurrence_eq_lem_500 := F.matrix_linear_mem_lem_2450 h u (submodule_le_lem_38 (F.artin_galois_le_lem_2424 h u) (F.matrix_linear_mem_lem_2450 h u k))
  have linear_recurrence_eq_lem_320 : coreArithmeticDef_926 ℂ A * matrixLinearDef_1292 T - matrixLinearDef_1292 T * coreArithmeticDef_926 ℂ A ∈ OptimalSubvarieties.core_arithmetic_le_lem (tensorLiouvilleDef_70 𝔲 T) := by
    refine (Submodule.smul_mem_iff _ (show ((4 : ℕ) : ℂ) ≠ 0 by norm_num)).1 ?_
    rw [Nat.cast_smul_eq_nsmul]
    convert neg_mem linear_recurrence_eq_lem_500 using 1
    have s := F.matrix_linear_eq_zero_of_det_lem_22 h
    generalize matrixLinearDef_1292 T = j at *
    generalize coreArithmeticDef_926 ℂ A = a
    linear_combination (norm := noncomm_ring) a * j * s - 3 * j * a * s + 3 * s * a * j - s * j * a
  have : tensorLiouvilleDef_70 𝔲 T ≤ matrix_linear_le_lem_32 A (tensorLiouvilleDef_70 𝔲 T) := sup_le (F.matrix_linear_le_lem_1848 h (submodule_mem_lem_62 (F.matrix_linear_eq_lem_9732 h u).2.2 linear_recurrence_eq_lem_320)) fun x hx =>
    ⟨(le_sup_right : subsetEqualIndicator g 𝔲 ≤ tensorLiouvilleDef_70 𝔲 T) hx, (le_sup_right : subsetEqualIndicator g 𝔲 ≤ tensorLiouvilleDef_70 𝔲 T) (F.matrix_linear_mem_lem_2518 hA hx)⟩
  exact matrix_linear_iff_lem_1000.2 ⟨fun b hb => (this hb).2, hA⟩
theorem matrix_linear_mem_lem_2378 (h : T ∈ absDef_574 g r) (u : PolynomialRingsNs2078 𝔲) {A : AbelianHeightsNs14 (g + r) ℚ} (hA : IsTensorLiouvilleExistsPred10 A) (k : A ∈ (combinatorics_graph_mem_lem_360 𝔲 T).normalizer) :
    A ∈ combinatorics_graph_mem_lem_360 𝔲 T := F.matrix_linear_mem_lem_1916 h u hA (linear_recurrence_eq_zero_lem_28 (fun _ hA => matrix_linear_iff_lem_1230.1 hA) _ (submodule_le_lem_112 k) _ (F.matrix_linear_mem_lem_1506 h u).2.2)
theorem finrank_submodule_subset_lem (h : T ∈ absDef_574 g r) (u : PolynomialRingsNs2078 𝔲) : OptimalSubvarieties.submoduleAbsDef (combinatorics_graph_mem_lem_360 𝔲 T) T ⊆ OptimalSubvarieties.submoduleAbsDef (tensorLiouvilleDef_70 𝔲 T) T := by
  refine ((F.val_fld_3294 g r _ T (F.matrix_linear_prop_lem_2132 (F.matrix_linear_mem_lem_1506 h u))).2.2.2.1 _ (F.matrix_linear_prop_lem_2132 (F.matrix_linear_eq_lem_9732 h u))).2.2.2.1.2 ?_
  rw [inf_eq_right.2 (F.artin_galois_le_lem_2424 h u)]
  refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨A, hA, rfl⟩
  have r1 : matrixLinearDef_1292 T * matrixDef_106 T = I • matrixDef_106 T := (((F.val_fld_1812 g r T h).2.1 _).2 rfl).1
  have e : matrixDef_792 T = (matrixDef_106 T)ᵀ * J (Fin (g + r)) ℂ := by
    rw [matrixDef_106, transpose_fromRows, h.1.eq, J, fromCols_mul_fromBlocks]; simp [matrixDef_792]
  have r2 : matrixDef_792 T * matrixLinearDef_1292 T = -(I • matrixDef_792 T) := by
    rw [e, Matrix.mul_assoc, eq_neg_of_add_eq_zero_right (F.matrix_linear_mem_lem_2684 h).1, Matrix.mul_neg, ← Matrix.mul_assoc,
      ← transpose_mul, r1, transpose_smul, Matrix.smul_mul]
  let f : AbelianHeightsNs14 (g + r) ℂ →ₗ[ℂ] ArtinGaloisNs1088 (g + r) :=
    ⟨⟨fun Y => matrixDef_792 T * Y * matrixDef_106 T, fun _ _ => by simp [Matrix.mul_add, Matrix.add_mul]⟩, fun _ _ => by simp⟩
  have k : matrixDef_792 T * (coreArithmeticDef_926 ℂ A * matrixLinearDef_1292 T - matrixLinearDef_1292 T * coreArithmeticDef_926 ℂ A) * matrixDef_106 T ∈ submodule_abs_mem_lem_20 (tensorLiouvilleDef_70 𝔲 T) T :=
    matrix_linear_mem_of_submodule_matrix_lem_44 (U := (tensorLiouvilleDef_70 𝔲 T).toSubmodule) f (submodule_abs_mem_lem_20 (tensorLiouvilleDef_70 𝔲 T) T) (fun B hB => Submodule.subset_span ⟨B, hB, rfl⟩) _ (F.matrix_linear_mem_lem_2450 h u (submodule_le_lem_112 hA))
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc _ (matrixLinearDef_1292 T), r2, ← Matrix.mul_assoc, Matrix.mul_assoc _ (matrixLinearDef_1292 T), r1,
    Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, sub_neg_eq_add, ← add_smul] at k
  exact (Submodule.smul_mem_iff _ (by simp [← two_mul])).1 k
theorem tensor_liouville_prop_lem_220 (h : T ∈ absDef_574 g r) {γ : IsMultiplicativeSpectrumPoint (g + r)} (k : MatrixLinearNs1276 γ) : MatrixLinearNs2372.CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) (tensorLiouvilleDef_70 𝔲 T) (tensorLiouvilleDef_70 𝔲 (arithmeticAction γ.1 T)) := by
  rw [F.matrix_linear_eq_lem_6006]; exact (F.val_fld_2816 g r _ (F.polynomialRingsDef_1072 k)).2.2.1 𝔲 T h
theorem matrix_linear_eq_lem_13846 (h : T ∈ absDef_574 g r) {γ : IsMultiplicativeSpectrumPoint (g + r)} (k : MatrixLinearNs1276 γ) : MatrixLinearNs2372.CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) (combinatorics_graph_mem_lem_360 𝔲 T) (combinatorics_graph_mem_lem_360 𝔲 (arithmeticAction γ.1 T)) := by
  have c := matrix_linear_iff_lem_1280 (F.tensor_liouville_prop_lem_220 (𝔲 := 𝔲) h k)
  refine matrix_linear_exists_lem_382 fun A => ?_
  rw [matrix_linear_iff_lem_1000, matrix_linear_iff_lem_1000]
  refine ⟨fun ⟨a, b⟩ => ⟨fun x hx => ?_, matrix_eq_lem_1514 b k⟩, fun ⟨a, b⟩ => ⟨fun x hx => ?_, ?_⟩⟩
  · have := (c _).1 (a (complexAnalyticDef_136 ℚ γ⁻¹ x) ((c _).2 (by rwa [core_arithmetic_eq_lem_15126])))
    rwa [matrix_linear_eq_lem_964, core_arithmetic_eq_lem_15126] at this
  · rw [c, matrix_linear_eq_lem_964]; exact a _ ((c x).1 hx)
  · have := matrix_eq_lem_1514 b (matrix_linear_eq_lem_3084 k)
    rwa [core_arithmetic_eq_lem_5390] at this
theorem complex_analytic_eq_of_exp_lem (h : T ∈ absDef_574 g r) : ∃ w ∈ OptimalSubvarieties.submoduleDef_14 T, MatrixLinearSpanNs2 (-1) w ∧ artin_galois_mem_lem_1100 w = 0 := by
  obtain ⟨l, hl⟩ := matrix_linear_eq_lem_6192 ℝ
  refine ⟨_, mvpoly_poly_iff_lem_178.1 (F.matrix_linear_eq_lem_13516 h).2.2 (l ∘ₗ imLm.restrictScalars ℚ), ?_, ?_⟩
  · have := (F.matrix_linear_mem_lem_2684 h).artin_galois_le_lem_818 (l ∘ₗ imLm.restrictScalars ℚ)
    simpa [hl] using this
  · change (artin_galois_mem_lem_1100 (matrixLinearDef_1292 T)).map (l ∘ₗ imLm.restrictScalars ℚ) = (0 : AbelianHeightsNs14 g ℚ)
    rw [F.matrix_linear_eq_lem_10328 h]; ext; simp [matrixMatrixDef_14]
end MatrixLinearNs718

end OptimalSubvarieties.MatrixLinearNs1842.G
