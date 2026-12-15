import Proofs.MatrixLinear.GMatrixLinearNs718
import Proofs.LinearRecurrence.MatrixLinearNs440MatrixIff46
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.G
open Matrix Complex MatrixLinearNs2372 Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_30 complexAnalyticDef_136)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs1746 ConvexMeasureNs1988 complexAnalyticDef_70 complexAnalyticDef_68 submoduleDef_244 submoduleDef_294 complexAnalyticDef_62 complexAnalyticDef_72 matrix_linear_eq_lem_120 ArtinGaloisClosureNs ConvexMeasureNs104)
open MatrixLinearNs2372.ComplexAnalyticNs108.G hiding subsetEqualIndicator matrix_linear_prop_of_matrix_lem
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {K : Type} [Field K] [CharZero K] {m n k : Type} [Fintype n]
def matrixLinearDef_444 (A : Matrix m n K) : Matrix n k K →ₗ[K] Matrix m k K :=
  ⟨⟨fun Y => A * Y, Matrix.mul_add A⟩, fun c Y => Matrix.mul_smul A c Y⟩
def submodule_iff_lem_122 (B : Matrix n k K) : Matrix m n K →ₗ[K] Matrix m k K :=
  ⟨⟨fun Y => Y * B, fun X Y => Matrix.add_mul X Y B⟩, fun c Y => Matrix.smul_mul c Y B⟩
theorem matrix_linear_mem_of_submodule_matrix_lem_18 {U : Submodule ℚ (Matrix m n ℚ)} {V : Submodule ℚ (Matrix n k ℚ)} {W : Submodule ℚ (Matrix m k ℚ)}
    (h : ∀ A ∈ U, ∀ b ∈ V, A * b ∈ W) : ∀ Y ∈ submoduleMatrixSubmoduleDef K U, ∀ z ∈ submoduleMatrixSubmoduleDef K V, Y * z ∈ submoduleMatrixSubmoduleDef K W := fun Y hY z hz =>
  matrix_linear_mem_of_submodule_matrix_lem_44 (submodule_iff_lem_122 z) _ (fun A hA => matrix_linear_mem_of_submodule_matrix_lem_44 (matrixLinearDef_444 (coreArithmeticDef_926 K A)) _ (fun b hb => by
    have := submodule_matrix_mem_lem_40 (K := K) (h A hA b hb)
    rwa [matrix_eq_lem_2582] at this) z hz) Y hY
theorem submodule_matrix_mem_lem_2 (A : Matrix n n ℚ) : (coreArithmeticDef_926 K A).trace = (A.trace : ℚ) := by simp [trace]
omit [Fintype n] in
theorem submodule_mem_of_matrix_lem_6 {W : Type} [AddCommGroup W] [Module K W] {s : Set (Matrix m n ℚ)} (f : Matrix m n K →ₗ[K] W)
    (V : Submodule K W) (h : ∀ A ∈ s, f (coreArithmeticDef_926 K A) ∈ V) : ∀ A ∈ Submodule.span ℚ s, f (coreArithmeticDef_926 K A) ∈ V := fun A hA => by
  induction hA using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [matrix_eq_zero_lem_274, map_zero]; exact zero_mem _
  | add x y _ _ a b => rw [matrix_eq_lem_2126, map_add]; exact add_mem a b
  | smul c x _ a => rw [matrix_eq_lem_1316, map_smul]; exact V.smul_mem _ a
theorem matrix_linear_eq_zero_of_matrix_lem_22 [Fintype k] {Q : Matrix n n ℝ} (hQ : Q.PosDef) {x : Matrix n k ℝ} (h : (xᵀ * Q * x).trace = 0) : x = 0 := by
  have := (hQ.posSemidef.conjTranspose_mul_mul_same x).trace_eq_zero_iff.1 h
  ext i j
  by_contra h0
  have p := hQ.dotProduct_mulVec_pos (x := fun i => x i j) fun e => h0 (congrFun e i)
  rw [Matrix.mul_assoc] at this
  exact p.ne' (congrFun (congrFun this j) j)
end
theorem matrix_linear_mem_lem_32 {U V W : Lie g} (h : ∀ A ∈ U, ∀ B ∈ V, A * B - B * A ∈ W) : ∀ Y ∈ matrixLinearDef_666 U, ∀ Z ∈ matrixLinearDef_666 V, Y * Z - Z * Y ∈ matrixLinearDef_666 W :=
  matrix_linear_mem_of_submodule_matrix_lem_30 (U := U.toSubmodule) (V := V.toSubmodule) (W := W.toSubmodule) h
section
variable (l1 : coefficientNorm) {τ : ArtinGaloisNs1088 g} {κ : Type} [Fintype κ]
include l1
theorem polynomial_rings_dvd_of_mvpoly_poly_lem (hτ : τ ∈ absDef_314 g) {W : Submodule ℚ (Matrix (artinGaloisDef_1040 g) κ ℚ)} (hW : ∀ w ∈ W, artinGaloisDef_132 τ * coreArithmeticDef_926 ℝ w ∈ submoduleMatrixSubmoduleDef ℝ W) {x}
    (hx : x ∈ W) (h : ∀ w ∈ W, (xᵀ * J (Fin g) ℚ * w).trace = 0) : x = 0 := by
  have : ((coreArithmeticDef_926 ℝ x)ᵀ * J (Fin g) ℝ * (artinGaloisDef_132 τ * coreArithmeticDef_926 ℝ x)).trace = 0 :=
    matrix_linear_mem_of_submodule_matrix_lem_44 (traceLinearMap κ ℝ ℝ ∘ₗ matrixLinearDef_444 ((coreArithmeticDef_926 ℝ x)ᵀ * J (Fin g) ℝ)) ⊥ (fun w hw => by
      have := submodule_matrix_mem_lem_2 (K := ℝ) (xᵀ * J (Fin g) ℚ * w)
      rw [h w hw, matrix_eq_lem_2582, matrix_eq_lem_2582, abs_lt_lem_436, Rat.cast_zero] at this
      exact this) _ (hW x hx)
  refine matrix_linear_eq_of_matrix_lem_498 (K := ℝ) ((matrix_linear_eq_zero_of_matrix_lem_22 ((l1 g).1 τ hτ).2.2.1 ?_).trans matrix_eq_zero_lem_274.symm)
  rw [matrixMatrixDef_250, Matrix.mul_neg, Matrix.neg_mul, trace_neg, neg_eq_zero, ← this]
  simp only [Matrix.mul_assoc]
theorem matrix_linear_exists_lem_22 {𝒰 : Lie g} (hn : MatrixLinearNs2372.ArtinGaloisNs1668 𝒰 τ) {B : Submodule ℚ (Matrix (artinGaloisDef_1040 g) κ ℚ)} (h1 : ∀ x ∈ 𝒰, ∀ b ∈ B, x * b ∈ B)
    (h2 : ∀ w ∈ B, artinGaloisDef_132 τ * coreArithmeticDef_926 ℝ w ∈ submoduleMatrixSubmoduleDef ℝ B) : ∀ b ∈ B, ∃ b₁ ∈ Submodule.span ℚ {y | ∃ x ∈ 𝒰, ∃ w ∈ B, y = x * w},
      ∀ x ∈ 𝒰, x * (b - b₁) = 0 := fun b hb => by
  set W := Submodule.span ℚ {y | ∃ x ∈ 𝒰, ∃ w ∈ B, y = x * w}
  have le : W ≤ B := Submodule.span_le.2 (by rintro _ ⟨x, hx, w, hw, rfl⟩; exact h1 x hx w hw)
  have m := matrix_linear_mem_of_submodule_matrix_lem_18 (K := ℝ) (U := 𝒰.toSubmodule) (V := B) (W := W) fun x hx w hw => Submodule.subset_span ⟨x, hx, w, hw, rfl⟩
  have hW : ∀ w ∈ W, artinGaloisDef_132 τ * coreArithmeticDef_926 ℝ w ∈ submoduleMatrixSubmoduleDef ℝ W := submodule_mem_of_matrix_lem_6 (matrixLinearDef_444 (artinGaloisDef_132 τ)) _ (by
    rintro _ ⟨x, hx, w, hw, rfl⟩
    have := add_mem (m _ (hn.2.2 x hx) _ (submodule_matrix_mem_lem_40 hw)) (m _ (submodule_matrix_mem_lem_40 hx) _ (h2 w hw))
    rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc] at this
    change artinGaloisDef_132 τ * (coreArithmeticDef_926 ℝ x * coreArithmeticDef_926 ℝ w) - coreArithmeticDef_926 ℝ x * (artinGaloisDef_132 τ * coreArithmeticDef_926 ℝ w) + coreArithmeticDef_926 ℝ x * (artinGaloisDef_132 τ * coreArithmeticDef_926 ℝ w) ∈ submoduleMatrixSubmoduleDef ℝ W at this
    rw [sub_add_cancel] at this
    rw [matrix_eq_lem_2582]; exact this)
  let ArtinGaloisNs1484 : LinearMap.BilinForm ℚ (Matrix (artinGaloisDef_1040 g) κ ℚ) := LinearMap.mk₂ ℚ (fun b b' => (bᵀ * J (Fin g) ℚ * b').trace)
    (fun _ _ _ => by simp [Matrix.add_mul]) (fun _ _ _ => by simp) (fun _ _ _ => by simp [Matrix.mul_add])
    fun _ _ _ => by simp
  have norm_le_lem_972 : ArtinGaloisNs1484.IsRefl := fun x y h => by
    change (yᵀ * J (Fin g) ℚ * x).trace = 0
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg,
      trace_neg, neg_eq_zero, ← Matrix.mul_assoc]
    exact h
  have co := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (W := W) norm_le_lem_972).2 (Submodule.disjoint_def.2 fun x hx ho =>
    polynomial_rings_dvd_of_mvpoly_poly_lem l1 hn.1 hW hx fun w hw => norm_le_lem_972 _ _ (LinearMap.BilinForm.mem_orthogonal_iff.1 ho w hw))
  obtain ⟨b₁, linear_recurrence_eq_lem_486, b₂, linear_recurrence_eq_lem_500, rfl⟩ := Submodule.mem_sup.1 (co.sup_eq_top ▸ Submodule.mem_top (x := b))
  refine ⟨b₁, linear_recurrence_eq_lem_486, fun x hx => polynomial_rings_dvd_of_mvpoly_poly_lem l1 hn.1 h2 (h1 x hx _ (sub_mem hb (le linear_recurrence_eq_lem_486))) fun w hw => ?_⟩
  have : (b₂ᵀ * J (Fin g) ℚ * (x * w)).trace = 0 :=
    norm_le_lem_972 _ _ (LinearMap.BilinForm.mem_orthogonal_iff.1 linear_recurrence_eq_lem_500 _ (Submodule.subset_span ⟨x, hx, w, hw, rfl⟩))
  rw [add_sub_cancel_left, transpose_mul, Matrix.mul_assoc b₂ᵀ, eq_neg_of_add_eq_zero_left (hn.2.1 x hx), Matrix.mul_neg,
    Matrix.neg_mul, trace_neg, neg_eq_zero, ← this]
  simp only [Matrix.mul_assoc]
end
structure WittSubspaceNs1200 (𝒰 : Lie g) (ε : AbelianHeightsNs14 g ℚ) : Prop where
  idem : ε * ε = ε
  adj : εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε
  unit : ∀ y ∈ matrixLinearDef_666 𝒰, coreArithmeticDef_926 ℝ ε * y = y
  kill : ∀ (κ : Type) (b : Matrix (artinGaloisDef_1040 g) κ ℝ), (∀ x ∈ 𝒰, coreArithmeticDef_926 ℝ x * b = 0) → coreArithmeticDef_926 ℝ ε * b = 0
  comm : ∀ A : AbelianHeightsNs14 g ℚ, (∀ y ∈ matrixLinearDef_666 𝒰, coreArithmeticDef_926 ℝ A * y - y * coreArithmeticDef_926 ℝ A ∈ matrixLinearDef_666 𝒰) → A * ε = ε * A
theorem expDef_4 (l1 : coefficientNorm) {τ : ArtinGaloisNs1088 g} {𝒰 : Lie g} (hn : MatrixLinearNs2372.ArtinGaloisNs1668 𝒰 τ) : ∃ ε, WittSubspaceNs1200 𝒰 ε := by
  obtain ⟨ε, e1, e2⟩ := matrix_linear_exists_lem_22 l1 hn (κ := artinGaloisDef_1040 g) (B := ⊤) (fun _ _ _ _ => trivial) (fun _ _ => matrix_linear_mem_of_submodule_matrix_lem_38.2 fun _ => trivial) 1 trivial
  have h_step_hyp_3140 : ∀ (κ : Type) (Y : Matrix κ (artinGaloisDef_1040 g) ℝ), (∀ x ∈ 𝒰, Y * coreArithmeticDef_926 ℝ x = 0) → Y * coreArithmeticDef_926 ℝ ε = 0 := fun κ Y h =>
    submodule_mem_of_matrix_lem_6 (matrixLinearDef_444 Y) ⊥ (by
      rintro _ ⟨x, hx, w, -, rfl⟩
      change Y * coreArithmeticDef_926 ℝ (x * w) = 0
      rw [matrix_eq_lem_2582, ← Matrix.mul_assoc, h x hx, Matrix.zero_mul]) ε e1
  have matrix_eq_zero_lem_168 := J_squared (Fin g) ℚ
  have a1 : ∀ x ∈ 𝒰, (εᵀ * J (Fin g) ℚ - J (Fin g) ℚ) * x = 0 := fun x hx => by
    have := congrArg transpose (e2 x hx)
    have s := hn.2.1 x hx
    rw [transpose_mul, transpose_sub, transpose_one, transpose_zero] at this
    unfold PolynomialRingsNs660 at s
    linear_combination (norm := noncomm_ring) this * J (Fin g) ℚ - (1 - εᵀ) * s
  have a2 : (εᵀ * J (Fin g) ℚ - J (Fin g) ℚ) * ε = 0 := matrix_linear_eq_of_matrix_lem_498 (K := ℝ) (by
    rw [matrix_eq_lem_2582, matrix_eq_zero_lem_274]; exact h_step_hyp_3140 _ _ fun x hx => by rw [← matrix_eq_lem_2582, a1 x hx, matrix_eq_zero_lem_274])
  have adj : εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε := by
    have := congrArg transpose a2
    rw [transpose_mul, transpose_sub, transpose_mul, transpose_transpose, J_transpose, transpose_zero] at this
    linear_combination (norm := noncomm_ring) a2 + this
  have u1 : ∀ y ∈ matrixLinearDef_666 𝒰, (1 - coreArithmeticDef_926 ℝ ε) * y = 0 := matrix_linear_mem_of_submodule_lem_44 (LinearMap.mulLeft ℝ _) ⊥ fun x hx => by
    change _ * coreArithmeticDef_926 ℝ x = 0
    rw [← matrix_eq_lem_2794, ← matrix_eq_lem_770, ← matrix_eq_lem_2582, ← matrix_eq_zero_lem_274]; congr 1
    linear_combination (norm := noncomm_ring) J (Fin g) ℚ * a1 x hx - J (Fin g) ℚ * adj * x + matrix_eq_zero_lem_168 * (1 - ε) * x
  have core_arithmetic_eq_lem_20322 : ∀ y ∈ matrixLinearDef_666 𝒰, y * (1 - coreArithmeticDef_926 ℝ ε) = 0 := matrix_linear_mem_of_submodule_lem_44 (LinearMap.mulRight ℝ _) ⊥ fun x hx => by
    change coreArithmeticDef_926 ℝ x * _ = 0
    rw [← matrix_eq_lem_2794, ← matrix_eq_lem_770, ← matrix_eq_lem_2582, e2 x hx, matrix_eq_zero_lem_274]
  have h_eq_hyp_4270 : ∀ (κ : Type) (b : Matrix (artinGaloisDef_1040 g) κ ℝ), (∀ x ∈ 𝒰, coreArithmeticDef_926 ℝ x * b = 0) → coreArithmeticDef_926 ℝ ε * b = 0 := fun κ b h => by
    have := h_step_hyp_3140 κ (bᵀ * J (Fin g) ℝ) fun x hx => by
      rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_right (matrix_linear_eq_lem_9458 (K := ℝ) (hn.2.1 x hx)), Matrix.mul_neg, ← Matrix.mul_assoc,
        ← transpose_mul, h x hx]; simp
    rw [Matrix.mul_assoc, ← abs_lt_lem_436, ← matrix_eq_lem_2582, ← adj, matrix_eq_lem_2582, abs_lt_lem_436, ← Matrix.mul_assoc] at this
    have k := congrArg (· * J (Fin g) ℝ) this
    simp only [Matrix.mul_assoc, J_squared, Matrix.mul_neg, Matrix.mul_one, Matrix.zero_mul, neg_eq_zero] at k
    rw [← transpose_eq_zero, transpose_mul]; exact k
  refine ⟨ε, ?_, adj, fun y hy => ?_, h_eq_hyp_4270, fun A h => matrix_linear_eq_of_matrix_lem_498 (K := ℝ) ?_⟩
  · linear_combination (norm := noncomm_ring) J (Fin g) ℚ * adj * ε - J (Fin g) ℚ * a2 + matrix_eq_zero_lem_168 * (ε * ε - ε)
  · linear_combination (norm := noncomm_ring) -u1 y hy
  · have mvpoly_poly_eq_lem_1986 := h_step_hyp_3140 _ ((1 - coreArithmeticDef_926 ℝ ε) * coreArithmeticDef_926 ℝ A) fun x hx => by
      have m : coreArithmeticDef_926 ℝ x ∈ matrixLinearDef_666 𝒰 := submodule_mem_lem_302 hx
      linear_combination (norm := noncomm_ring) u1 _ (h _ m) + u1 _ m * coreArithmeticDef_926 ℝ A
    have polynomial_rings_eq_lem_4406 := h_eq_hyp_4270 _ (coreArithmeticDef_926 ℝ A * (1 - coreArithmeticDef_926 ℝ ε)) fun x hx => by
      have m : coreArithmeticDef_926 ℝ x ∈ matrixLinearDef_666 𝒰 := submodule_mem_lem_302 hx
      linear_combination (norm := noncomm_ring) coreArithmeticDef_926 ℝ A * core_arithmetic_eq_lem_20322 _ m - core_arithmetic_eq_lem_20322 _ (h _ m)
    rw [matrix_eq_lem_2582, matrix_eq_lem_2582]
    linear_combination (norm := noncomm_ring) mvpoly_poly_eq_lem_1986 - polynomial_rings_eq_lem_4406

theorem matrix_linear_eq_zero_lem_416 (l1 : coefficientNorm) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) {z : AbelianHeightsNs14 g ℝ} (h : z * artinGaloisDef_132 τ = artinGaloisDef_132 τ * z) :
    (zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ).trace ≤ 0 ∧ ((zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ).trace = 0 → z = 0) := by
  by_cases h0 : z = 0
  · simp [h0]
  obtain ⟨a1, -, a3, -⟩ := (l1 g).1 τ hτ
  have := matrix_linear_lt_of_matrix_lem_10 a3 a3.inv (y := zᵀ) (by rwa [Ne, transpose_eq_zero])
  have matrix_eq_zero_lem_168 := J_squared (Fin g) ℝ
  rw [Matrix.inv_eq_right_inv (B := -(artinGaloisDef_132 τ * J (Fin g) ℝ)) (by
    unfold matrixMatrixDef_250; linear_combination (norm := noncomm_ring) J (Fin g) ℝ * a1 * J (Fin g) ℝ - matrix_eq_zero_lem_168), transpose_transpose,
    show zᵀ * matrixMatrixDef_250 τ * z * -(artinGaloisDef_132 τ * J (Fin g) ℝ) = -(zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ) by
      unfold matrixMatrixDef_250
      linear_combination (norm := noncomm_ring) zᵀ * J (Fin g) ℝ * artinGaloisDef_132 τ * h * J (Fin g) ℝ
        + zᵀ * J (Fin g) ℝ * a1 * z * J (Fin g) ℝ, trace_neg] at this
  exact ⟨by linarith, fun e => by linarith⟩
theorem matrix_linear_exists_lem_294 (x : AbelianHeightsNs14 g ℝ) : (J (Fin g) ℝ * x * J (Fin g) ℝ).trace = -x.trace := by
  rw [trace_mul_comm, ← mul_assoc, J_squared]; simp
theorem prod_mem_of_submodule_lem_12 (l1 : coefficientNorm) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) {𝔩 : Lie g} {τ : ArtinGaloisNs1088 g} (hn : MatrixLinearNs2372.ArtinGaloisNs1668 𝔩 τ) {X : AbelianHeightsNs14 g ℝ}
    (h : ∀ Y ∈ matrixLinearDef_666 𝔩, X * Y - Y * X ∈ matrixLinearDef_666 𝔩) : ∃ z, X - z ∈ matrixLinearDef_666 𝔩 ∧ (∀ Y ∈ matrixLinearDef_666 𝔩, z * Y = Y * z ∧ (z * Y).trace = 0) ∧
      (artinGaloisDef_132 τ * X + X * artinGaloisDef_132 τ = 0 → artinGaloisDef_132 τ * z + z * artinGaloisDef_132 τ = 0) := by
  obtain ⟨-, a2, ⟨N, a3⟩, polynomial_rings_le_lem_1128, -, polynomial_rings_exists_lem_148⟩ := core_arithmetic_le_lem_6338 g 𝔩 τ hn
  obtain ⟨v, hp⟩ := (polynomial_rings_le_lem_1128 N).1 a3
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := polynomial_rings_exists_lem_148 N v hp
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast hp.1.ne'
  generalize matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℝ)) = e at *
  have m := (matrixLinearDef_666 𝔩).smul_mem (N : ℝ)⁻¹ (mvpoly_poly_eq_lem_1986 X)
  have matrix_linear_le_of_matrix_lem_2 := matrix_linear_mem_lem_32 (U := 𝔩) fun _ a _ b => matrix_linear_mem_of_submodule_lem_232 a b
  have o : ∀ Y ∈ matrixLinearDef_666 𝔩, ((X - (N : ℝ)⁻¹ • e X) * Y).trace = 0 := fun Y hY => by
    rw [sub_mul, smul_mul_assoc, trace_sub, trace_smul, polynomial_rings_eq_lem_3516, polynomial_rings_eq_lem_4406 Y hY, mul_smul_comm, trace_smul, smul_smul,
      inv_mul_cancel₀ hN, one_smul, sub_self]
  refine ⟨X - (N : ℝ)⁻¹ • e X, by rwa [sub_sub_cancel], fun Y hY => ⟨sub_eq_zero.1 (a2 _ ?_ fun Z IsConvexMeasureExistsPred82 => ?_), o Y hY⟩,
    fun k => ?_⟩
  · convert sub_mem (h Y hY) (matrix_linear_le_of_matrix_lem_2 _ m Y hY) using 1
    generalize (N : ℝ)⁻¹ • e X = X'
    noncomm_ring
  · rw [← o _ (matrix_linear_le_of_matrix_lem_2 Y hY Z IsConvexMeasureExistsPred82)]
    generalize X - (N : ℝ)⁻¹ • e X = z
    rw [sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, mul_assoc, trace_mul_comm Y, mul_assoc]
  · have s := ((l1 g).1 τ hn.1).1
    have e1 : artinGaloisDef_132 τ * ((2⁻¹ : ℝ) • (X * artinGaloisDef_132 τ)) - (2⁻¹ : ℝ) • (X * artinGaloisDef_132 τ) * artinGaloisDef_132 τ = X := by
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, show artinGaloisDef_132 τ * (X * artinGaloisDef_132 τ) - X * artinGaloisDef_132 τ * artinGaloisDef_132 τ = X + X by
        linear_combination (norm := noncomm_ring) k * artinGaloisDef_132 τ - 2 * X * s]
      module
    have e2 := polynomial_rings_exists_lem_690 ((2⁻¹ : ℝ) • (X * artinGaloisDef_132 τ))
    rw [e1] at e2
    have matrix_linear_eq_lem_9940 : artinGaloisDef_132 τ * e X + e X * artinGaloisDef_132 τ = 0 := by
      rw [e2]
      generalize e ((2⁻¹ : ℝ) • (X * artinGaloisDef_132 τ)) = y
      linear_combination (norm := noncomm_ring) s * y - y * s
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, sub_add_sub_comm, ← smul_add, k, matrix_linear_eq_lem_9940]; simp
theorem matrix_linear_exists_lem_634 {𝔪 : Lie g} {τ : ArtinGaloisNs1088 g} (h : MatrixLinearNs2372.ConvexMeasureNs1540 𝔪 τ) : MatrixLinearNs2372.ArtinGaloisNs1668 𝔪 τ :=
  ⟨h.1, h.2.1, fun _ hA => matrix_linear_mem_lem_32 (fun _ a _ b => matrix_linear_mem_of_submodule_lem_232 a b) _ h.2.2 _ (submodule_mem_lem_302 hA)⟩
theorem matrix_linear_exists_lem_958 (l1 : coefficientNorm) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) {𝔪 : Lie g} {τ : ArtinGaloisNs1088 g} (h : MatrixLinearNs2372.ConvexMeasureNs1540 𝔪 τ) {x : AbelianHeightsNs14 g ℚ} (x1 : PolynomialRingsNs660 x)
    (core_arithmetic_le_lem_5742 : x * x = 0) (core_arithmetic_le_lem_5916 : x ∈ 𝔪.normalizer) : x ∈ 𝔪 := by
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, -⟩ := prod_mem_of_submodule_lem_12 l1 core_arithmetic_le_lem_6338 (matrix_linear_exists_lem_634 h) (matrix_linear_mem_lem_32 (fun _ a => matrix_linear_iff_lem_1230.1 a) (coreArithmeticDef_926 ℝ x) (submodule_mem_lem_302 core_arithmetic_le_lem_5916))
  have s := core_arithmetic_eq_lem_6976 (matrix_linear_eq_lem_9458 (K := ℝ) x1) (submodule_abs_mem_lem_8 core_arithmetic_le_lem_2090 h.2.1 matrix_linear_mem_lem_1776)
  rw [sub_sub_cancel] at s
  have core_arithmetic_le_lem_306 : coreArithmeticDef_926 ℝ x * coreArithmeticDef_926 ℝ x = 0 := by rw [← matrix_eq_lem_2582, core_arithmetic_le_lem_5742, matrix_eq_zero_lem_274]
  obtain ⟨c1, c2⟩ := matrix_linear_ne_zero_lem_38 _ matrix_linear_mem_lem_1776
  have t : (z * coreArithmeticDef_926 ℝ x).trace = 0 := (isNilpotent_trace_of_isNilpotent ⟨2, by
    linear_combination (norm := noncomm_ring) z * z * core_arithmetic_le_lem_306 - z * c1 * coreArithmeticDef_926 ℝ x⟩).eq_zero
  rw [mul_sub, trace_sub, t, zero_sub] at c2
  have := (matrix_linear_eq_zero_lem_416 l1 h.1 (matrix_linear_ne_zero_lem_38 _ h.2.2).1).2 (by
    rw [eq_neg_of_add_eq_zero_left s, neg_mul, neg_mul, trace_neg, mul_assoc (J (Fin g) ℝ) z z, matrix_linear_exists_lem_294, c2, neg_zero])
  rw [this, sub_zero] at matrix_linear_mem_lem_1776
  exact matrix_linear_mem_of_submodule_matrix_lem_12 (U := 𝔪.toSubmodule) matrix_linear_mem_lem_1776
theorem norm_integral_eq_of_measurable_lem (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) {A : AbelianHeightsNs14 g ℚ} (h : coreArithmeticDef_926 ℝ A * artinGaloisDef_132 τ - artinGaloisDef_132 τ * coreArithmeticDef_926 ℝ A ∈ matrixLinearDef_666 (MatrixLinearNs2372.submoduleDef_14 τ)) :
    A ∈ (MatrixLinearNs2372.submoduleDef_14 τ).normalizer := matrix_linear_iff_lem_1230.2 fun _ hb =>
  (((core_arithmetic_le_lem_2090 g).2.2.2.2 τ hτ).2 (matrix_linear_le_lem_32 A (MatrixLinearNs2372.submoduleDef_14 τ)) (submodule_mem_lem_62 ((core_arithmetic_le_lem_2090 g).2.2.2.2 τ hτ).1.2.2 h) hb).2
theorem matrix_linear_mem_lem_1062 {𝔪 : Lie g} {j Y : AbelianHeightsNs14 g ℝ} (s : j * j = -1) (hj : j ∈ matrixLinearDef_666 𝔪) (a : j * Y + Y * j = 0)
    (h : Y * j - j * Y ∈ matrixLinearDef_666 𝔪) : Y ∈ matrixLinearDef_666 𝔪 := by
  refine ((matrixLinearDef_666 𝔪).smul_mem_iff (show ((4 : ℕ) : ℝ) ≠ 0 by norm_num)).1 ?_
  rw [Nat.cast_smul_eq_nsmul]
  convert matrix_linear_mem_lem_32 (fun _ a _ b => matrix_linear_mem_of_submodule_lem_232 a b) _ hj _ h using 1
  linear_combination (norm := noncomm_ring) s * Y + 3 * Y * s - 2 * a * j
theorem matrix_linear_le_lem_1004 {A : AbelianHeightsNs14 g ℝ} (h : A + A = 0) : A = 0 := by
  rw [← two_smul ℝ] at h; simpa using h
theorem core_arithmetic_eq_lem_5498 (l1 : coefficientNorm) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) {𝒰 : Lie g} {τ : ArtinGaloisNs1088 g} (hn : MatrixLinearNs2372.ArtinGaloisNs1668 𝒰 τ) {Y x : AbelianHeightsNs14 g ℝ}
    (a : artinGaloisDef_132 τ * Y + Y * artinGaloisDef_132 τ = 0) (c : ∀ y ∈ matrixLinearDef_666 𝒰, Y * y = y * Y) (hx : x ∈ matrixLinearDef_666 𝒰) (core_arithmetic_le_lem_5742 : x * x = 0) : x * Y = 0 := by
  obtain ⟨s, -, a3, -⟩ := (l1 g).1 τ hn.1
  have m := (core_arithmetic_le_lem_6338 g 𝒰 τ hn).1 x hx
  have c1 := c _ hx
  have c2 := c _ (add_mem hx m)
  have matrix_linear_eq_lem_12938 := c _ (matrix_linear_mem_lem_1346 hn.2.2 x hx)
  have sumDef_80 := submodule_abs_mem_lem_8 core_arithmetic_le_lem_2090 hn.2.1 (sub_mem hx m)
  unfold PolynomialRingsNs660 at sumDef_80
  have p0 : (x + artinGaloisDef_132 τ * x * artinGaloisDef_132 τ) * Y = 0 := matrix_linear_le_lem_1004 (by
    generalize artinGaloisDef_132 τ = j at *
    linear_combination (norm := noncomm_ring) j * matrix_linear_eq_lem_12938 - c2 + s * x * Y - a * (j * x - x * j) + Y * s * x)
  have polynomial_rings_le_lem_1506 : (x - artinGaloisDef_132 τ * x * artinGaloisDef_132 τ) * artinGaloisDef_132 τ = artinGaloisDef_132 τ * (x - artinGaloisDef_132 τ * x * artinGaloisDef_132 τ) := by
    linear_combination (norm := noncomm_ring) s * x * artinGaloisDef_132 τ - artinGaloisDef_132 τ * x * s
  have IsCoreArithmeticLePred110 : (x - artinGaloisDef_132 τ * x * artinGaloisDef_132 τ) * (x - artinGaloisDef_132 τ * x * artinGaloisDef_132 τ) * Y = 0 := by
    generalize artinGaloisDef_132 τ * x * artinGaloisDef_132 τ = u at *
    linear_combination (norm := noncomm_ring) 4 * core_arithmetic_le_lem_5742 * Y - (x - u) * p0 - 2 * p0 * x + 2 * (x + u) * c1
  have linear_recurrence_eq_lem_476 : (x - artinGaloisDef_132 τ * x * artinGaloisDef_132 τ) * Y = 0 := matrix_linear_eq_zero_of_matrix_lem_22 a3 (by
    generalize x - artinGaloisDef_132 τ * x * artinGaloisDef_132 τ = k at *
    rw [← trace_zero (artinGaloisDef_1040 g) ℝ, transpose_mul, matrixMatrixDef_250]; congr 1
    linear_combination (norm := noncomm_ring) Yᵀ * J (Fin g) ℝ * polynomial_rings_le_lem_1506 * k * Y + Yᵀ * J (Fin g) ℝ * artinGaloisDef_132 τ * IsCoreArithmeticLePred110
      - Yᵀ * sumDef_80 * artinGaloisDef_132 τ * k * Y)
  exact matrix_linear_le_lem_1004 (by linear_combination (norm := noncomm_ring) p0 + linear_recurrence_eq_lem_476)

end OptimalSubvarieties.MatrixLinearNs1842.G
