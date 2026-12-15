import Proofs.ArtinGalois.MatrixLinearNs1854AlgClosureLoc10

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1854.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem matrix_eq_lem_766 (A B : AbelianHeightsNs14 g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem matrix_eq_lem_1460 (A B : AbelianHeightsNs14 g ℚ) : toR (A - B) = toR A - toR B := by ext; simp [toR]
theorem matrix_linear_eq_lem_1430 (A B : AbelianHeightsNs14 g ℚ) : toR (A + B) = toR A + toR B := by ext; simp [toR]
theorem matrix_linear_eq_zero_lem_526 (c : ℚ) (A : AbelianHeightsNs14 g ℚ) : toR (c • A) = (c : ℝ) • toR A := by ext; simp [toR]
theorem matrix_linear_mem_lem_1104 (A : AbelianHeightsNs14 g ℚ) : (toR A).trace = (A.trace : ℚ) := by simp [toR, trace]
theorem matrix_abs_lt_lem_42 : toR (J (Fin g) ℚ) = J (Fin g) ℝ := Matrix.map_J _ (Rat.castHom ℝ)
theorem matrix_eq_lem_772 (A B : AbelianHeightsNs14 g ℤ) : combinatoricsGraphDef_32 (A * B) = combinatoricsGraphDef_32 A * combinatoricsGraphDef_32 B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem matrix_linear_eq_lem_9496 (A B : AbelianHeightsNs14 g ℤ) : combinatoricsGraphDef_32 (A - B) = combinatoricsGraphDef_32 A - combinatoricsGraphDef_32 B := by ext; simp [combinatoricsGraphDef_32]
theorem matrix_linear_eq_lem_6060 (A B : AbelianHeightsNs14 g ℤ) : combinatoricsGraphDef_32 (A + B) = combinatoricsGraphDef_32 A + combinatoricsGraphDef_32 B := by ext; simp [combinatoricsGraphDef_32]
theorem matrix_eq_lem_1510 (c : ℤ) (A : AbelianHeightsNs14 g ℤ) : combinatoricsGraphDef_32 (c • A) = (c : ℚ) • combinatoricsGraphDef_32 A :=
  Matrix.ext fun i j => Int.cast_mul c (A i j)
theorem matrix_linear_eq_lem_4956 (A : AbelianHeightsNs14 g ℤ) : (combinatoricsGraphDef_32 A).trace = (A.trace : ℤ) := by simp [combinatoricsGraphDef_32, trace]
theorem abs_lt_lem_476 : combinatoricsGraphDef_32 (J (Fin g) ℤ) = J (Fin g) ℚ := Matrix.map_J _ (Int.castRingHom ℚ)
theorem matrix_eq_lem_1702 : combinatoricsGraphDef_32 (1 : AbelianHeightsNs14 g ℤ) = 1 := Matrix.map_one _ (by simp) (by simp)
theorem core_arithmetic_exists_lem_626 {A B : AbelianHeightsNs14 g ℤ} (h : combinatoricsGraphDef_32 A = combinatoricsGraphDef_32 B) : A = B := Matrix.ext fun i j => by
  simpa [combinatoricsGraphDef_32] using congrFun (congrFun h i) j
theorem core_arithmetic_eq_lem_9436 (A : AbelianHeightsNs14 g ℤ) : toR (combinatoricsGraphDef_32 A) = matrixMatrixDef_80 A := by ext; simp [toR, combinatoricsGraphDef_32, matrixMatrixDef_80]

theorem tensorLiouvilleDef_6 (A : AbelianHeightsNs14 g ℚ) : ∃ (m : ℤ) (B : AbelianHeightsNs14 g ℤ), (m : ℚ) ≠ 0 ∧ combinatoricsGraphDef_32 B = (m : ℚ) • A := by
  obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : artinGaloisDef_1040 g × artinGaloisDef_1040 g => A p.1 p.2
  choose c hc using hm
  exact ⟨m, of fun i j => c (i, j), Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero m.2),
    Matrix.ext fun i j => by simpa [combinatoricsGraphDef_32] using hc (i, j)⟩

variable {𝔩 h_step_hyp_27536 : Lie g} {τ : ArtinGaloisNs1088 g} {Y Z : AbelianHeightsNs14 g ℝ}

theorem submodule_iff_lem_198 {P : Submodule ℝ (AbelianHeightsNs14 g ℝ)} (h : ∀ A ∈ 𝔩, toR A ∈ P) : matrixLinearDef_666 𝔩 ≤ P :=
  Submodule.span_le.2 (by rintro _ ⟨A, hA, rfl⟩; exact h A hA)
theorem matrix_linear_iff_lem_1258 {A} (h : A ∈ 𝔩) : toR A ∈ matrixLinearDef_666 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem submodule_iff_lem_134 (h : 𝔩 ≤ h_step_hyp_27536) : matrixLinearDef_666 𝔩 ≤ matrixLinearDef_666 h_step_hyp_27536 := submodule_iff_lem_198 fun _ hA => matrix_linear_iff_lem_1258 (h hA)
theorem matrix_linear_mem_lem_1070 (h : ArtinGaloisNs1668 𝔩 τ) (hY : Y ∈ matrixLinearDef_666 𝔩) : artinGaloisDef_132 τ * Y - Y * artinGaloisDef_132 τ ∈ matrixLinearDef_666 𝔩 :=
  submodule_iff_lem_198 (P := (matrixLinearDef_666 𝔩).comap (LinearMap.mulLeft ℝ (artinGaloisDef_132 τ) - LinearMap.mulRight ℝ (artinGaloisDef_132 τ))) h.2.2 hY
theorem matrix_linear_eq_lem_8956 (h : ∀ A ∈ 𝔩, Z * toR A = toR A * Z) (hY : Y ∈ matrixLinearDef_666 𝔩) : Z * Y = Y * Z :=
  submodule_iff_lem_198 (P := LinearMap.eqLocus (LinearMap.mulLeft ℝ Z) (LinearMap.mulRight ℝ Z)) h hY
theorem matrix_linear_eq_zero_lem_1620 (h : ∀ A ∈ 𝔩, (Z * toR A).trace = 0) (hY : Y ∈ matrixLinearDef_666 𝔩) : (Z * Y).trace = 0 :=
  submodule_iff_lem_198 (P := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ Z)) h hY
theorem matrix_linear_eq_lem_11096 (h : IsMatrixMatrixEqZeroPred2 𝔩) (hY : Y ∈ matrixLinearDef_666 𝔩) : PolynomialRingsNs660 Y :=
  submodule_iff_lem_198 (P := LinearMap.ker (LinearMap.mulRight ℝ (J (Fin g) ℝ) ∘ₗ
    (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap + LinearMap.mulLeft ℝ (J (Fin g) ℝ))) (fun A hA => by
      have := congrArg toR (h A hA)
      rw [matrix_linear_eq_lem_1430, matrix_eq_lem_766, matrix_eq_lem_766, matrix_abs_lt_lem_42] at this
      exact this.trans (Matrix.map_zero _ (by simp))) hY
theorem submodule_eq_lem_226 (h4 : ConvexMeasureNs386) (𝔩 h_step_hyp_27536 : Lie g) : matrixLinearDef_666 (𝔩 ⊓ h_step_hyp_27536) = matrixLinearDef_666 𝔩 ⊓ matrixLinearDef_666 h_step_hyp_27536 := by
  have := (h4 g).1 {𝔩, h_step_hyp_27536}
  rwa [sInf_pair, iInf_pair] at this
theorem matrix_linear_eq_lem_5754 {R : Type} [CommRing R] (a b c : AbelianHeightsNs14 g R) :
    ((a * b - b * a) * c).trace = (a * (b * c - c * b)).trace := by
  rw [sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc b, trace_mul_comm b, mul_assoc, mul_assoc]
theorem matrix_linear_eq_lem_8776 (τ : ArtinGaloisNs1088 g) : J (Fin g) ℝ * matrixMatrixDef_250 τ = artinGaloisDef_132 τ := by simp [matrixMatrixDef_250, ← mul_assoc, J_squared]

end MatrixLinearNs2372.MatrixLinearNs1854.T
