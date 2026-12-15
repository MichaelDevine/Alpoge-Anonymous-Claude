import Proofs.AbelianHeights.MatrixLinearNs1842PrimeAbsStruct
import Proofs.CoreArithmetic.GCoreArithmeticEq
import Proofs.MatrixLinear.GMatrixLinearMemPart2
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.G
open Matrix Complex MatrixLinearNs2372 Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_30 complexAnalyticDef_136)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs1746 ConvexMeasureNs1988 complexAnalyticDef_70 complexAnalyticDef_68 submoduleDef_244 submoduleDef_294 complexAnalyticDef_62 complexAnalyticDef_72 matrix_linear_eq_lem_120 ArtinGaloisClosureNs ConvexMeasureNs104)
open MatrixLinearNs2372.ComplexAnalyticNs108.G hiding subsetEqualIndicator matrix_linear_prop_of_matrix_lem
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section span
variable {K : Type} [Field K] [CharZero K] [Algebra ℚ K] {m n k : Type}
abbrev coreArithmeticDef_926 (K : Type) [Field K] (A : Matrix m n ℚ) : Matrix m n K := A.map (Rat.cast : ℚ → K)
omit [CharZero K] in
theorem polynomial_rings_eq_lem_38 (l : K →ₗ[ℚ] ℚ) (q : ℚ) (y : K) : l ((q : K) * y) = q * l y := by
  rw [← eq_ratCast (algebraMap ℚ K) q, ← Algebra.smul_def, map_smul, smul_eq_mul]
omit [CharZero K] in
theorem matrix_eq_lem_2970 [Fintype n] (l : K →ₗ[ℚ] ℚ) (A : Matrix m n ℚ) (Y : Matrix n k K) : (coreArithmeticDef_926 K A * Y).map l = A * Y.map l := by
  ext i j; simp only [map_apply, Matrix.mul_apply, map_sum, polynomial_rings_eq_lem_38]
omit [CharZero K] in
theorem matrix_eq_lem_2876 [Fintype n] (l : K →ₗ[ℚ] ℚ) (Y : Matrix m n K) (A : Matrix n k ℚ) : (Y * coreArithmeticDef_926 K A).map l = Y.map l * A := by
  ext i j; simp only [map_apply, Matrix.mul_apply, map_sum, mul_comm (Y _ _), polynomial_rings_eq_lem_38, mul_comm (A _ _)]
omit [CharZero K] in
theorem matrix_eq_lem_2644 (l : K →ₗ[ℚ] ℚ) (Y Z : Matrix m n K) : (Y - Z).map l = Y.map l - Z.map l := by ext; simp
omit [CharZero K] in
theorem matrix_eq_lem_1312 (l : K →ₗ[ℚ] ℚ) (Y Z : Matrix m n K) : (Y + Z).map l = Y.map l + Z.map l := by ext; simp
omit [CharZero K] in
theorem matrix_eq_lem_652 (l : K →ₗ[ℚ] ℚ) (c : K) (A : Matrix m n ℚ) : (c • coreArithmeticDef_926 K A).map l = l c • A := by
  ext i j; simp only [map_apply, Matrix.smul_apply, smul_eq_mul, mul_comm c, polynomial_rings_eq_lem_38, mul_comm (l c)]
omit [Algebra ℚ K] in
theorem matrix_eq_lem_2582 [Fintype n] (A : Matrix m n ℚ) (B : Matrix n k ℚ) : coreArithmeticDef_926 K (A * B) = coreArithmeticDef_926 K A * coreArithmeticDef_926 K B :=
  Matrix.map_mul (f := Rat.castHom K)
omit [Algebra ℚ K] in
theorem matrix_eq_lem_770 (A B : Matrix m n ℚ) : coreArithmeticDef_926 K (A - B) = coreArithmeticDef_926 K A - coreArithmeticDef_926 K B := by ext; simp
omit [Algebra ℚ K] in
theorem matrix_eq_lem_2126 (A B : Matrix m n ℚ) : coreArithmeticDef_926 K (A + B) = coreArithmeticDef_926 K A + coreArithmeticDef_926 K B := by ext; simp
omit [Algebra ℚ K] in
theorem matrix_eq_lem_1316 (c : ℚ) (A : Matrix m n ℚ) : coreArithmeticDef_926 K (c • A) = (c : K) • coreArithmeticDef_926 K A := by ext; simp
omit [Algebra ℚ K] in
theorem matrix_linear_eq_of_matrix_lem_498 {A B : Matrix m n ℚ} (h : coreArithmeticDef_926 K A = coreArithmeticDef_926 K B) : A = B := by
  ext i j; exact Rat.cast_injective (α := K) (congrFun (congrFun h i) j)
omit [CharZero K] [Algebra ℚ K] in
theorem matrix_eq_zero_lem_274 : coreArithmeticDef_926 K (0 : Matrix m n ℚ) = 0 := by ext; simp
omit [CharZero K] [Algebra ℚ K] in
theorem matrix_eq_lem_2794 [DecidableEq n] : coreArithmeticDef_926 K (1 : Matrix n n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
omit [CharZero K] [Algebra ℚ K] in
theorem abs_lt_lem_436 (G : ℕ) : coreArithmeticDef_926 K (J (Fin G) ℚ) = J (Fin G) K := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite (Rat.cast : ℚ → K)]
omit [CharZero K] [Algebra ℚ K] in
theorem submodule_matrix_mem_lem_28 {G : ℕ} (γ : IsMultiplicativeSpectrumPoint G) : coreArithmeticDef_926 K (complexAnalyticDef_30 ℚ γ) = complexAnalyticDef_30 K γ := by ext; simp [complexAnalyticDef_30]
omit [CharZero K] [Algebra ℚ K] in
theorem submodule_matrix_mem_lem_40 {U : Submodule ℚ (Matrix m n ℚ)} {A : Matrix m n ℚ} (h : A ∈ U) : coreArithmeticDef_926 K A ∈ submoduleMatrixSubmoduleDef K U :=
  Submodule.subset_span ⟨A, h, rfl⟩
omit [CharZero K] [Algebra ℚ K] in
theorem matrix_linear_mem_of_submodule_matrix_lem_44 {W : Type} [AddCommGroup W] [Module K W] {U : Submodule ℚ (Matrix m n ℚ)} (f : Matrix m n K →ₗ[K] W)
    (V : Submodule K W) (h : ∀ A ∈ U, f (coreArithmeticDef_926 K A) ∈ V) : ∀ Y ∈ submoduleMatrixSubmoduleDef K U, f Y ∈ V := fun _ hy =>
  (Submodule.span_le (p := V.comap f)).2 (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) hy
omit [CharZero K] in
theorem matrix_linear_mem_of_submodule_matrix_lem_38 [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n K} :
    Y ∈ submoduleMatrixSubmoduleDef K U ↔ ∀ l : K →ₗ[ℚ] ℚ, Y.map l ∈ U := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      intro l
      have := matrix_eq_lem_652 l 1 A
      rw [one_smul] at this
      exact this ▸ U.smul_mem _ hA
    | zero => intro l; rw [Matrix.map_zero _ (map_zero l)]; exact zero_mem _
    | add x y _ _ hx hy => intro l; rw [matrix_eq_lem_1312]; exact add_mem (hx l) (hy l)
    | smul a x _ hx => exact fun l => hx (l ∘ₗ LinearMap.mulLeft ℚ a)
  · let b := Module.Basis.ofVectorSpace ℚ K
    have e : Y = ∑ i ∈ Finset.univ.biUnion fun p : m × n => (b.repr (Y p.1 p.2)).support,
        b i • coreArithmeticDef_926 K (Y.map (b.coord i)) := by
      ext a c
      conv_lhs => rw [← b.linearCombination_repr (Y a c), Finsupp.linearCombination_apply,
        Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
          (fun p : m × n => (b.repr (Y p.1 p.2)).support) (Finset.mem_univ (a, c))) _ (by simp)]
      rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, eq_ratCast, mul_comm]; rfl
    rw [e]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (submodule_matrix_mem_lem_40 (h _))
theorem matrix_linear_eq_lem_6192 (K : Type) [Field K] [Algebra ℚ K] : ∃ l : K →ₗ[ℚ] ℚ, l 1 = 1 := by
  obtain ⟨l, hl⟩ := (Algebra.linearMap ℚ K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ K).injective)
  exact ⟨l, by simpa using LinearMap.congr_fun hl 1⟩
omit [CharZero K] in
theorem matrix_linear_mem_of_submodule_matrix_lem_12 [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {A : Matrix m n ℚ} (h : coreArithmeticDef_926 K A ∈ submoduleMatrixSubmoduleDef K U) :
    A ∈ U := by
  obtain ⟨l, hl⟩ := matrix_linear_eq_lem_6192 K
  have e := matrix_eq_lem_652 l 1 A
  rw [one_smul, hl, one_smul] at e
  exact e ▸ matrix_linear_mem_of_submodule_matrix_lem_38.1 h l
omit [Algebra ℚ K] in
theorem matrix_linear_mem_of_submodule_matrix_lem_30 [Fintype n] [DecidableEq n] {U V W : Submodule ℚ (Matrix n n ℚ)}
    (h : ∀ A ∈ U, ∀ B ∈ V, A * B - B * A ∈ W) : ∀ Y ∈ submoduleMatrixSubmoduleDef K U, ∀ Z ∈ submoduleMatrixSubmoduleDef K V, Y * Z - Z * Y ∈ submoduleMatrixSubmoduleDef K W := fun Y hY Z IsConvexMeasureExistsPred82 =>
  matrix_linear_mem_of_submodule_matrix_lem_44 (LinearMap.mulRight K Z - LinearMap.mulLeft K Z) _ (fun A hA =>
    matrix_linear_mem_of_submodule_matrix_lem_44 (LinearMap.mulLeft K (coreArithmeticDef_926 K A) - LinearMap.mulRight K (coreArithmeticDef_926 K A)) _ (fun B hB => by
      have := submodule_matrix_mem_lem_40 (K := K) (h A hA B hB)
      rwa [matrix_eq_lem_770, matrix_eq_lem_2582, matrix_eq_lem_2582] at this) Z IsConvexMeasureExistsPred82) Y hY
omit [CharZero K] in
theorem matrix_linear_eq_lem_7408 {G : ℕ} (l : K →ₗ[ℚ] ℚ) (γ : IsMultiplicativeSpectrumPoint G) (Y : AbelianHeightsNs14 G K) : (complexAnalyticDef_136 K γ Y).map l = complexAnalyticDef_136 ℚ γ (Y.map l) := by
  rw [complexAnalyticDef_136, ← submodule_matrix_mem_lem_28 (K := K) γ, ← submodule_matrix_mem_lem_28 (K := K) γ⁻¹, matrix_eq_lem_2876, matrix_eq_lem_2970]; rfl
omit [Algebra ℚ K] in
theorem submodule_matrix_iff_lem_24 {G : ℕ} (γ : IsMultiplicativeSpectrumPoint G) (A : AbelianHeightsNs14 G ℚ) : coreArithmeticDef_926 K (complexAnalyticDef_136 ℚ γ A) = complexAnalyticDef_136 K γ (coreArithmeticDef_926 K A) := by
  rw [complexAnalyticDef_136, matrix_eq_lem_2582, matrix_eq_lem_2582, submodule_matrix_mem_lem_28, submodule_matrix_mem_lem_28]; rfl
end span
theorem matrix_linear_iff_of_submodule_matrix_lem {m n : Type} [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n ℝ} :
    matrixMatrixDef_14 Y ∈ submoduleMatrixSubmoduleDef ℂ U ↔ Y ∈ submoduleMatrixSubmoduleDef ℝ U := by
  simp only [matrix_linear_mem_of_submodule_matrix_lem_38]
  exact ⟨fun h l => h (l ∘ₗ reLm.restrictScalars ℚ), fun h l => h (l ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)⟩

def matrixLinearDef_438 {G : ℕ} (P : AbelianHeightsNs14 G ℚ → Prop) (h0 : P 0) (ha : ∀ a b, P a → P b → P (a + b)) (hs : ∀ (c : ℚ) a, P a → P (c • a))
    (hb : ∀ a b, P a → P b → P (a * b - b * a)) : Lie G where
  carrier := {a | P a}
  zero_mem' := h0
  add_mem' := ha _ _
  smul_mem' := hs
  lie_mem' := hb _ _
theorem matrix_linear_mem_of_submodule_lem_232 {G : ℕ} {𝔩 : Lie G} {a b : AbelianHeightsNs14 G ℚ} (h : a ∈ 𝔩) (k : b ∈ 𝔩) : a * b - b * a ∈ 𝔩 := 𝔩.lie_mem h k
theorem matrix_linear_iff_lem_1230 {G : ℕ} {𝔩 : Lie G} {a : AbelianHeightsNs14 G ℚ} : a ∈ 𝔩.normalizer ↔ ∀ b ∈ 𝔩, a * b - b * a ∈ 𝔩 :=
  LieSubalgebra.mem_normalizer_iff _ _
def matrix_linear_le_lem_32 {G : ℕ} (A : AbelianHeightsNs14 G ℚ) (𝔪 : Lie G) : Lie G := matrixLinearDef_438 (fun y => y ∈ 𝔪 ∧ A * y - y * A ∈ 𝔪) (by simp)
  (fun a b h k => ⟨add_mem h.1 k.1, by convert add_mem h.2 k.2 using 1; noncomm_ring⟩)
  (fun c a h => ⟨𝔪.smul_mem c h.1, by convert 𝔪.smul_mem c h.2 using 1; simp [smul_sub]⟩)
  fun a b h k => ⟨matrix_linear_mem_of_submodule_lem_232 h.1 k.1, by convert add_mem (matrix_linear_mem_of_submodule_lem_232 h.2 k.1) (matrix_linear_mem_of_submodule_lem_232 h.1 k.2) using 1; noncomm_ring⟩
theorem submodule_mem_lem_62 {K : Type} [Field K] [Algebra ℚ K] {G : ℕ} {A : AbelianHeightsNs14 G ℚ} {𝔪 : Lie G} {Y : AbelianHeightsNs14 G K}
    (h : Y ∈ submoduleMatrixSubmoduleDef K 𝔪.toSubmodule) (k : coreArithmeticDef_926 K A * Y - Y * coreArithmeticDef_926 K A ∈ submoduleMatrixSubmoduleDef K 𝔪.toSubmodule) : Y ∈ submoduleMatrixSubmoduleDef K (matrix_linear_le_lem_32 A 𝔪).toSubmodule :=
  matrix_linear_mem_of_submodule_matrix_lem_38.2 fun l => ⟨matrix_linear_mem_of_submodule_matrix_lem_38.1 h l, by
    have := matrix_linear_mem_of_submodule_matrix_lem_38.1 k l
    rwa [matrix_eq_lem_2644, matrix_eq_lem_2970, matrix_eq_lem_2876] at this⟩
section
variable {R : Type} [CommRing R] {G : ℕ}
theorem matrix_linear_eq_lem_14118 (γ : IsMultiplicativeSpectrumPoint G) (x y : AbelianHeightsNs14 G R) : complexAnalyticDef_136 R γ (x + y) = complexAnalyticDef_136 R γ x + complexAnalyticDef_136 R γ y := by
  simp only [complexAnalyticDef_136]; noncomm_ring
theorem matrix_linear_eq_zero_lem_116 (γ : IsMultiplicativeSpectrumPoint G) (c : R) (x : AbelianHeightsNs14 G R) : complexAnalyticDef_136 R γ (c • x) = c • complexAnalyticDef_136 R γ x := by simp [complexAnalyticDef_136]
theorem matrix_linear_eq_zero_lem_1720 (γ : IsMultiplicativeSpectrumPoint G) : complexAnalyticDef_136 R γ (0 : AbelianHeightsNs14 G R) = 0 := by simp [complexAnalyticDef_136]
theorem matrix_linear_eq_lem_964 (γ : IsMultiplicativeSpectrumPoint G) (x y : AbelianHeightsNs14 G R) :
    complexAnalyticDef_136 R γ (x * y - y * x) = complexAnalyticDef_136 R γ x * complexAnalyticDef_136 R γ y - complexAnalyticDef_136 R γ y * complexAnalyticDef_136 R γ x := by rw [core_arithmetic_eq_lem_14810, core_arithmetic_eq_lem_13320, core_arithmetic_eq_lem_13320]
theorem combinatorics_graph_eq_of_tendsto_lem_4 {x y : AbelianHeightsNs14 G R} (h : PolynomialRingsNs660 x) (k : PolynomialRingsNs660 y) : PolynomialRingsNs660 (x + y) := by
  simp only [PolynomialRingsNs660, transpose_add] at h k ⊢
  linear_combination (norm := noncomm_ring) h + k
theorem abelian_heights_mem_lem_122 (c : R) {x : AbelianHeightsNs14 G R} (h : PolynomialRingsNs660 x) : PolynomialRingsNs660 (c • x) := by
  simp only [PolynomialRingsNs660, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add] at h ⊢
  rw [h, smul_zero]
theorem tendsto_sum_mem_lem_12 : PolynomialRingsNs660 (0 : AbelianHeightsNs14 G R) := by simp [PolynomialRingsNs660]
end
def IsMatrixLinearIffPred84 {G : ℕ} {ι : Type} (σ : ι → IsMultiplicativeSpectrumPoint G) (𝔩 : Lie G) : Lie G := matrixLinearDef_438 (fun A => ∀ i, complexAnalyticDef_136 ℚ (σ i) A ∈ 𝔩)
  (fun i => by rw [matrix_linear_eq_zero_lem_1720]; exact zero_mem _) (fun a b h k i => by rw [matrix_linear_eq_lem_14118]; exact add_mem (h i) (k i))
  (fun c a h i => by rw [matrix_linear_eq_zero_lem_116]; exact 𝔩.smul_mem c (h i)) fun a b h k i => by rw [matrix_linear_eq_lem_964]; exact matrix_linear_mem_of_submodule_lem_232 (h i) (k i)
theorem matrix_linear_exists_lem_382 {G : ℕ} {α : IsMultiplicativeSpectrumPoint G} {𝔩 h_step_hyp_27536 : Lie G} (h : ∀ A, A ∈ 𝔩 ↔ complexAnalyticDef_136 ℚ α A ∈ h_step_hyp_27536) : MatrixLinearNs2372.CoreArithmeticNs3204 (combinatoricsGraphDef_32 α.1) 𝔩 h_step_hyp_27536 := fun A => by
  rw [h A, show (combinatoricsGraphDef_32 α.1)⁻¹ = complexAnalyticDef_30 ℚ α⁻¹ from matrix_eq_lem_544 α]; rfl
theorem matrix_linear_exists_lem_996 {G : ℕ} (α : IsMultiplicativeSpectrumPoint G) (𝔩 : Lie G) : ∃ h_step_hyp_27536, MatrixLinearNs2372.CoreArithmeticNs3204 (combinatoricsGraphDef_32 α.1) 𝔩 h_step_hyp_27536 :=
  ⟨IsMatrixLinearIffPred84 (fun _ : Unit => α⁻¹) 𝔩, matrix_linear_exists_lem_382 fun A => ⟨fun h _ => by rwa [core_arithmetic_eq_lem_5390], fun h => by
    have := h (); rwa [core_arithmetic_eq_lem_5390] at this⟩⟩
theorem matrix_linear_iff_lem_180 {G : ℕ} {α : IsMultiplicativeSpectrumPoint G} {𝔩 h_step_hyp_27536 : Lie G} (h : MatrixLinearNs2372.CoreArithmeticNs3204 (combinatoricsGraphDef_32 α.1) 𝔩 h_step_hyp_27536) (Y : AbelianHeightsNs14 G ℂ) :
    Y ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔩 ↔ complexAnalyticDef_136 ℂ α Y ∈ OptimalSubvarieties.core_arithmetic_le_lem h_step_hyp_27536 :=
  (matrix_linear_mem_of_submodule_matrix_lem_38 (U := 𝔩.toSubmodule)).trans (.trans (forall_congr' fun l => by rw [matrix_linear_eq_lem_7408]; exact matrix_linear_iff_lem_1280 h _)
    (matrix_linear_mem_of_submodule_matrix_lem_38 (U := h_step_hyp_27536.toSubmodule)).symm)

section par
variable (g r) (R : Type) [CommRing R]
def mvpoly_poly_det_exists_lem_2 (i : Fin (g + r)) : R := Fin.addCases (motive := fun _ => R) (fun _ => 0) (fun _ => 1) i
def primeDef : AbelianHeightsNs14 (g + r) R := diagonal (Sum.elim (mvpoly_poly_det_exists_lem_2 g r R) 0)
def pp : AbelianHeightsNs14 (g + r) R := diagonal (Sum.elim 0 (mvpoly_poly_det_exists_lem_2 g r R))
theorem matrix_linear_lt_lem_268 (i : Fin (g + r)) : mvpoly_poly_det_exists_lem_2 g r R i * mvpoly_poly_det_exists_lem_2 g r R i = mvpoly_poly_det_exists_lem_2 g r R i := by
  induction i using Fin.addCases <;> simp [mvpoly_poly_det_exists_lem_2]
theorem abs_lt_lem_206 : primeDef g r R * primeDef g r R = primeDef g r R := by
  rw [primeDef, diagonal_mul_diagonal]; congr 1; ext (i | i) <;> simp [matrix_linear_lt_lem_268]
theorem matrix_linear_eq_lem_7698 : pp g r R * pp g r R = pp g r R := by
  rw [pp, diagonal_mul_diagonal]; congr 1; ext (i | i) <;> simp [matrix_linear_lt_lem_268]
theorem abs_eq_zero_lem_160 : pp g r R * primeDef g r R = 0 := by
  rw [pp, primeDef, diagonal_mul_diagonal, ← diagonal_zero]; congr 1; ext (i | i) <;> simp
theorem abs_eq_zero_lem_110 : primeDef g r R * pp g r R = 0 := by
  rw [pp, primeDef, diagonal_mul_diagonal, ← diagonal_zero]; congr 1; ext (i | i) <;> simp
theorem matrix_linear_eq_lem_8566 : (primeDef g r R)ᵀ = primeDef g r R := diagonal_transpose _
theorem matrix_linear_eq_lem_800 : (pp g r R)ᵀ = pp g r R := diagonal_transpose _
theorem abs_lt_lem_70 : J (Fin (g + r)) R * primeDef g r R = pp g r R * J (Fin (g + r)) R := by
  ext (i | i) (j | j) <;> simp [primeDef, pp, J, one_apply]
  split_ifs with h <;> simp [h]
theorem abs_iff_lem_92 : J (Fin (g + r)) R * pp g r R = primeDef g r R * J (Fin (g + r)) R := by
  ext (i | i) (j | j) <;> simp [primeDef, pp, J, one_apply]
  split_ifs with h <;> simp [h]
variable {g r R}
theorem convex_measure_iff_lem_120 {A : AbelianHeightsNs14 (g + r) R} {c : R} :
    (∀ j, A *ᵥ low R g j = c • low R g j) ↔ A * primeDef g r R = c • primeDef g r R := by
  refine ⟨fun h => ?_, fun h j => ?_⟩
  · ext a (b | b)
    · induction b using Fin.addCases with
      | left b => by_cases e : a = .inl (Fin.castAdd r b) <;> simp [primeDef, mvpoly_poly_det_exists_lem_2, diagonal_apply, e]
      | right b =>
        have := congrFun (h b) a
        by_cases e : a = .inl (Fin.natAdd g b) <;> simpa [primeDef, mvpoly_poly_det_exists_lem_2, low, diagonal_apply, e] using this
    · by_cases e : a = .inr b <;> simp [primeDef, diagonal_apply, e]
  · ext a
    have := congrFun (congrFun h a) (.inl (Fin.natAdd g j))
    by_cases e : a = .inl (Fin.natAdd g j) <;> simpa [primeDef, mvpoly_poly_det_exists_lem_2, low, diagonal_apply, e] using this
def MatrixLinearSpanNs2 (c : R) (A : AbelianHeightsNs14 (g + r) R) : Prop := PolynomialRingsNs660 A ∧ A * primeDef g r R = c • primeDef g r R
theorem MatrixLinearSpanNs2.p {c : R} {A : AbelianHeightsNs14 (g + r) R} (h : MatrixLinearSpanNs2 c A) : pp g r R * A = -(c • pp g r R) := by
  have h1 := h.1
  have h2 := congrArg transpose h.2
  have h3 := abs_iff_lem_92 g r R
  have h4 := J_squared (Fin (g + r)) R
  rw [transpose_mul, transpose_smul, matrix_linear_eq_lem_8566] at h2
  have h5 : J (Fin (g + r)) R * (c • pp g r R) = (c • primeDef g r R) * J (Fin (g + r)) R := by
    rw [mul_smul_comm, smul_mul_assoc, h3]
  unfold PolynomialRingsNs660 at h1
  generalize c • pp g r R = P at *
  generalize c • primeDef g r R = Q at *
  generalize J (Fin (g + r)) R = j at *
  linear_combination (norm := noncomm_ring) h4 * (pp g r R * A + P) - j * h3 * A - j * h5 - j * primeDef g r R * h1 + j * h2 * j
theorem MatrixLinearSpanNs2.core_arithmetic_prop_lem_12 {c d : R} {A B : AbelianHeightsNs14 (g + r) R} (h : MatrixLinearSpanNs2 c A) (k : MatrixLinearSpanNs2 d B) : MatrixLinearSpanNs2 (c - d) (A - B) :=
  ⟨core_arithmetic_eq_lem_6976 h.1 k.1, by rw [sub_mul, h.2, k.2, sub_smul]⟩
theorem MatrixLinearSpanNs2.add {c d : R} {A B : AbelianHeightsNs14 (g + r) R} (h : MatrixLinearSpanNs2 c A) (k : MatrixLinearSpanNs2 d B) : MatrixLinearSpanNs2 (c + d) (A + B) :=
  ⟨combinatorics_graph_eq_of_tendsto_lem_4 h.1 k.1, by rw [add_mul, h.2, k.2, add_smul]⟩
theorem MatrixLinearSpanNs2.smul {c : R} {A : AbelianHeightsNs14 (g + r) R} (h : MatrixLinearSpanNs2 c A) (d : R) : MatrixLinearSpanNs2 (d * c) (d • A) :=
  ⟨abelian_heights_mem_lem_122 d h.1, by rw [smul_mul_assoc, h.2, smul_smul]⟩
theorem MatrixLinearSpanNs2.matrix_linear_le_of_matrix_lem_2 {c d : R} {A B : AbelianHeightsNs14 (g + r) R} (h : MatrixLinearSpanNs2 c A) (k : MatrixLinearSpanNs2 d B) : MatrixLinearSpanNs2 0 (A * B - B * A) :=
  ⟨matrix_linear_eq_lem_2094 h.1 k.1, by
    rw [sub_mul, mul_assoc, mul_assoc, h.2, k.2, mul_smul_comm, mul_smul_comm, h.2, k.2, smul_comm, sub_self, zero_smul]⟩
theorem matrix_linear_eq_lem_6800 : MatrixLinearSpanNs2 (0 : R) (0 : AbelianHeightsNs14 (g + r) R) := ⟨tendsto_sum_mem_lem_12, by simp⟩
theorem abs_lt_lem_322 {S : Type} [CommRing S] (f : R →+* S) : (primeDef g r R).map f = primeDef g r S := by
  rw [primeDef, diagonal_map (map_zero f)]; congr 1
  ext (i | i)
  · induction i using Fin.addCases <;> simp [mvpoly_poly_det_exists_lem_2]
  · simp
theorem ideal_le_lem_10 {S : Type} [CommRing S] (f : R →+* S) : (pp g r R).map f = pp g r S := by
  rw [pp, diagonal_map (map_zero f)]; congr 1
  ext (i | i)
  · simp
  · induction i using Fin.addCases <;> simp [mvpoly_poly_det_exists_lem_2]
theorem matrix_linear_iff_lem_364 {γ : IsMultiplicativeSpectrumPoint (g + r)} : MatrixLinearNs1276 γ ↔ γ.1 * primeDef g r ℤ = primeDef g r ℤ := by
  have := convex_measure_iff_lem_120 (A := γ.1) (c := 1)
  simp only [one_smul] at this
  exact this
theorem matrix_linear_eq_lem_12212 {γ : IsMultiplicativeSpectrumPoint (g + r)} (h : MatrixLinearNs1276 γ) : complexAnalyticDef_30 R γ * primeDef g r R = primeDef g r R := by
  have := congrArg (fun M : AbelianHeightsNs14 (g + r) ℤ => M.map (Int.castRingHom R)) (matrix_linear_iff_lem_364.1 h)
  simp only [Matrix.map_mul, abs_lt_lem_322] at this
  exact this
theorem matrix_linear_eq_lem_10010 {γ δ : IsMultiplicativeSpectrumPoint (g + r)} (h : MatrixLinearNs1276 γ) (k : MatrixLinearNs1276 δ) : MatrixLinearNs1276 (γ * δ) :=
  matrix_linear_iff_lem_364.2 (by rw [Submonoid.coe_mul, mul_assoc, matrix_linear_iff_lem_364.1 k, matrix_linear_iff_lem_364.1 h])
theorem matrix_linear_eq_lem_3084 {γ : IsMultiplicativeSpectrumPoint (g + r)} (h : MatrixLinearNs1276 γ) : MatrixLinearNs1276 γ⁻¹ :=
  matrix_linear_iff_lem_364.2 (by linear_combination (norm := noncomm_ring) core_arithmetic_eq_lem_15762 γ * primeDef g r ℤ - (γ⁻¹).1 * matrix_linear_iff_lem_364.1 h)
theorem matrix_linear_eq_lem_12654 : MatrixLinearNs1276 (1 : IsMultiplicativeSpectrumPoint (g + r)) := matrix_linear_iff_lem_364.2 (one_mul _)
theorem matrix_linear_eq_lem_8662 {γ : IsMultiplicativeSpectrumPoint (g + r)} (h : MatrixLinearNs1276 γ) : pp g r R * complexAnalyticDef_30 R γ = pp g r R := by
  have h1 := core_arithmetic_eq_lem_11582 (R := R) γ
  have h2 := congrArg transpose (matrix_linear_eq_lem_12212 (R := R) h)
  have h3 := abs_iff_lem_92 g r R
  have h4 := J_squared (Fin (g + r)) R
  rw [transpose_mul, matrix_linear_eq_lem_8566] at h2
  generalize J (Fin (g + r)) R = j at *
  generalize complexAnalyticDef_30 R γ = a at *
  linear_combination (norm := noncomm_ring) h4 * (pp g r R * a - pp g r R) - j * h3 * (a - 1) - j * primeDef g r R * h1
    + j * h2 * j * a
theorem MatrixLinearSpanNs2.MatrixLinearNs2008 {c : R} {A : AbelianHeightsNs14 (g + r) R} (h : MatrixLinearSpanNs2 c A) {γ : IsMultiplicativeSpectrumPoint (g + r)} (k : MatrixLinearNs1276 γ) : MatrixLinearSpanNs2 c (complexAnalyticDef_136 R γ A) :=
  ⟨core_arithmetic_eq_lem_24092 _ _ h.1, by rw [complexAnalyticDef_136, mul_assoc, matrix_linear_eq_lem_12212 (matrix_linear_eq_lem_3084 k), mul_assoc, h.2, mul_smul_comm, matrix_linear_eq_lem_12212 k]⟩
theorem matrix_linear_eq_lem_5698 (A B : AbelianHeightsNs14 (g + r) R) : artin_galois_mem_lem_1100 (A - B) = artin_galois_mem_lem_1100 A - artin_galois_mem_lem_1100 B := rfl
theorem matrix_linear_eq_lem_8096 (A B : AbelianHeightsNs14 (g + r) R) : artin_galois_mem_lem_1100 (A + B) = artin_galois_mem_lem_1100 A + artin_galois_mem_lem_1100 B := rfl
theorem matrix_linear_eq_lem_3496 (c : R) (A : AbelianHeightsNs14 (g + r) R) : artin_galois_mem_lem_1100 (c • A) = c • artin_galois_mem_lem_1100 A := rfl
theorem inj_eq_lem_324 : artin_galois_mem_lem_1100 (1 : AbelianHeightsNs14 (g + r) R) = 1 :=
  submatrix_one _ (Function.Injective.sumMap (Fin.castAdd_injective _ _) (Fin.castAdd_injective _ _))
theorem matrix_linear_eq_lem_5092 {A B X Y : AbelianHeightsNs14 (g + r) R} (h : A * primeDef g r R = primeDef g r R * X) (k : pp g r R * B = Y * pp g r R) :
    artin_galois_mem_lem_1100 (A * B) = artin_galois_mem_lem_1100 A * artin_galois_mem_lem_1100 B := by
  ext a b
  have h1 : ∀ j, A (Sum.map (Fin.castAdd r) (Fin.castAdd r) a) (.inl (Fin.natAdd g j)) = 0 := fun j => by
    have := congrFun (congrFun h (Sum.map (Fin.castAdd r) (Fin.castAdd r) a)) (.inl (Fin.natAdd g j))
    rcases a with a | a <;> simpa [primeDef, mvpoly_poly_det_exists_lem_2] using this
  have h2 : ∀ j, B (.inr (Fin.natAdd g j)) (Sum.map (Fin.castAdd r) (Fin.castAdd r) b) = 0 := fun j => by
    have := congrFun (congrFun k (.inr (Fin.natAdd g j))) (Sum.map (Fin.castAdd r) (Fin.castAdd r) b)
    rcases b with b | b <;> simpa [pp, mvpoly_poly_det_exists_lem_2] using this
  simp [artin_galois_mem_lem_1100, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_add, h1, h2]
theorem matrix_linear_eq_lem_13980 {c d : R} {A B : AbelianHeightsNs14 (g + r) R} (h : MatrixLinearSpanNs2 c A) (k : MatrixLinearSpanNs2 d B) : artin_galois_mem_lem_1100 (A * B) = artin_galois_mem_lem_1100 A * artin_galois_mem_lem_1100 B :=
  matrix_linear_eq_lem_5092 (X := c • 1) (Y := -(d • 1)) (by simp [h.2]) (by simp [k.p])
theorem matrix_linear_eq_lem_1522 {c : R} {A : AbelianHeightsNs14 (g + r) R} (h : MatrixLinearSpanNs2 c A) (k : artin_galois_mem_lem_1100 A = 0) :
    A = A * pp g r R + primeDef g r R * A - primeDef g r R * A * pp g r R := by
  have e : (1 - pp g r R - primeDef g r R) * A * (1 - pp g r R - primeDef g r R) = 0 := by
    rw [pp, primeDef, ← diagonal_one, diagonal_sub, diagonal_sub]
    ext (a | a) (b | b) <;> induction a using Fin.addCases <;> induction b using Fin.addCases <;> simp [mvpoly_poly_det_exists_lem_2]
    exacts [congrFun (congrFun k (.inl _)) (.inl _), congrFun (congrFun k (.inl _)) (.inr _),
      congrFun (congrFun k (.inr _)) (.inl _), congrFun (congrFun k (.inr _)) (.inr _)]
  have a1 : primeDef g r R * (A * primeDef g r R) = A * primeDef g r R := by rw [h.2, mul_smul_comm, abs_lt_lem_206]
  have a2 : pp g r R * (A * primeDef g r R) = 0 := by rw [h.2, mul_smul_comm, abs_eq_zero_lem_160, smul_zero]
  have a3 : pp g r R * A * pp g r R = pp g r R * A := by rw [h.p, neg_mul, smul_mul_assoc, matrix_linear_eq_lem_7698]
  linear_combination (norm := noncomm_ring) e - a1 - a2 - a3
theorem matrix_linear_eq_lem_2514 {c : R} {A : AbelianHeightsNs14 (g + r) R} (h : MatrixLinearSpanNs2 c A) {γ : IsMultiplicativeSpectrumPoint (g + r)} (k : MatrixLinearNs1276 γ) {γ₀ : IsMultiplicativeSpectrumPoint g} (e : γ₀.1 = artin_galois_mem_lem_1100 γ.1) :
    artin_galois_mem_lem_1100 (complexAnalyticDef_136 R γ A) = complexAnalyticDef_136 R γ₀ (artin_galois_mem_lem_1100 A) := by
  have e1 : complexAnalyticDef_30 R γ₀ = artin_galois_mem_lem_1100 (complexAnalyticDef_30 R γ) := by rw [complexAnalyticDef_30, e]; rfl
  have h1 : artin_galois_mem_lem_1100 (complexAnalyticDef_136 R γ A * complexAnalyticDef_30 R γ) = artin_galois_mem_lem_1100 (complexAnalyticDef_136 R γ A) * complexAnalyticDef_30 R γ₀ :=
    e1 ▸ matrix_linear_eq_lem_5092 (X := c • 1) (Y := 1) (by simp [(h.MatrixLinearNs2008 k).2]) (by simp [matrix_linear_eq_lem_8662 k])
  have h2 : artin_galois_mem_lem_1100 (complexAnalyticDef_30 R γ * A) = complexAnalyticDef_30 R γ₀ * artin_galois_mem_lem_1100 A :=
    e1 ▸ matrix_linear_eq_lem_5092 (X := 1) (Y := -(c • 1)) (by simp [matrix_linear_eq_lem_12212 k]) (by simp [h.p])
  have h3 : complexAnalyticDef_136 R γ A * complexAnalyticDef_30 R γ = complexAnalyticDef_30 R γ * A := by rw [complexAnalyticDef_136, mul_assoc, core_arithmetic_eq_lem_11396, mul_one]
  rw [h3, h2] at h1
  generalize artin_galois_mem_lem_1100 (complexAnalyticDef_136 R γ A) = X at *
  rw [complexAnalyticDef_136, h1, mul_assoc, core_arithmetic_eq_lem_23010, mul_one]
end par
theorem polynomial_rings_ne_zero_lem_164 {A : AbelianHeightsNs14 (g + r) ℚ} : IsTensorLiouvilleExistsPred10 A ↔ ∃ c, MatrixLinearSpanNs2 c A := by simp only [IsTensorLiouvilleExistsPred10, MatrixLinearSpanNs2, convex_measure_iff_lem_120, exists_and_left]

end OptimalSubvarieties.MatrixLinearNs1842.G
