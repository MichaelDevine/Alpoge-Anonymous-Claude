import Proofs.IntermediateField.IntermediateFieldMatrixTrace2

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_7320.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem aux_eq_lem_4133 (A B : AuxNs196 g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem aux_eq_lem_7875 (A B : AuxNs196 g ℚ) : toR (A - B) = toR A - toR B := by ext; simp [toR]
theorem aux_eq_lem_1742 (A B : AuxNs196 g ℚ) : toR (A + B) = toR A + toR B := by ext; simp [toR]
theorem aux_eq_lem_5416 (c : ℚ) (A : AuxNs196 g ℚ) : toR (c • A) = (c : ℝ) • toR A := by ext; simp [toR]
theorem trace_eq_lem_32 (A : AuxNs196 g ℚ) : (toR A).trace = (A.trace : ℚ) := by simp [toR, trace]
theorem aux_eq_lem_7760 : toR (J (Fin g) ℚ) = J (Fin g) ℝ := Matrix.map_J _ (Rat.castHom ℝ)
theorem aux_sym_2869 (A B : AuxNs196 g ℤ) : aux_sym_345 (A * B) = aux_sym_345 A * aux_sym_345 B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem aux_eq_lem_11200 (A B : AuxNs196 g ℤ) : aux_sym_345 (A - B) = aux_sym_345 A - aux_sym_345 B := by ext; simp [aux_sym_345]
theorem aux_eq_lem_7101 (A B : AuxNs196 g ℤ) : aux_sym_345 (A + B) = aux_sym_345 A + aux_sym_345 B := by ext; simp [aux_sym_345]
theorem aux_eq_lem_8133 (c : ℤ) (A : AuxNs196 g ℤ) : aux_sym_345 (c • A) = (c : ℚ) • aux_sym_345 A :=
  Matrix.ext fun i j => Int.cast_mul c (A i j)
theorem trace_eq_lem_29 (A : AuxNs196 g ℤ) : (aux_sym_345 A).trace = (A.trace : ℤ) := by simp [aux_sym_345, trace]
theorem aux_sym_9508 : aux_sym_345 (J (Fin g) ℤ) = J (Fin g) ℚ := Matrix.map_J _ (Int.castRingHom ℚ)
theorem aux_eq_lem_9282 : aux_sym_345 (1 : AuxNs196 g ℤ) = 1 := Matrix.map_one _ (by simp) (by simp)
theorem aux_sym_5009 {A B : AuxNs196 g ℤ} (h : aux_sym_345 A = aux_sym_345 B) : A = B := Matrix.ext fun i j => by
  simpa [aux_sym_345] using congrFun (congrFun h i) j
theorem aux_eq_lem_6066 (A : AuxNs196 g ℤ) : toR (aux_sym_345 A) = matrixDef_73 A := by ext; simp [toR, aux_sym_345, matrixDef_73]

theorem aux_sym_226 (A : AuxNs196 g ℚ) : ∃ (m : ℤ) (B : AuxNs196 g ℤ), (m : ℚ) ≠ 0 ∧ aux_sym_345 B = (m : ℚ) • A := by
  obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : aux_sym_6975 g × aux_sym_6975 g => A p.1 p.2
  choose c hc using hm
  exact ⟨m, of fun i j => c (i, j), Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero m.2),
    Matrix.ext fun i j => by simpa [aux_sym_345] using hc (i, j)⟩

variable {𝔩 h_step_24355 : Lie g} {τ : aux_sym_3628 g} {Y Z : AuxNs196 g ℝ}

theorem aux_lem_31391 {P : Submodule ℝ (AuxNs196 g ℝ)} (h : ∀ A ∈ 𝔩, toR A ∈ P) : aux_sym_4713 𝔩 ≤ P :=
  Submodule.span_le.2 (by rintro _ ⟨A, hA, rfl⟩; exact h A hA)
theorem aux_lem_33201 {A} (h : A ∈ 𝔩) : toR A ∈ aux_sym_4713 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem aux_sym_7129 (h : 𝔩 ≤ h_step_24355) : aux_sym_4713 𝔩 ≤ aux_sym_4713 h_step_24355 := aux_lem_31391 fun _ hA => aux_lem_33201 (h hA)
theorem aux_mem_lem_1057 (h : aux_sym_5787 𝔩 τ) (hY : Y ∈ aux_sym_4713 𝔩) : aux_sym_822 τ * Y - Y * aux_sym_822 τ ∈ aux_sym_4713 𝔩 :=
  aux_lem_31391 (P := (aux_sym_4713 𝔩).comap (LinearMap.mulLeft ℝ (aux_sym_822 τ) - LinearMap.mulRight ℝ (aux_sym_822 τ))) h.2.2 hY
theorem aux_lem_21089 (h : ∀ A ∈ 𝔩, Z * toR A = toR A * Z) (hY : Y ∈ aux_sym_4713 𝔩) : Z * Y = Y * Z :=
  aux_lem_31391 (P := LinearMap.eqLocus (LinearMap.mulLeft ℝ Z) (LinearMap.mulRight ℝ Z)) h hY
theorem trace_eq_zero_lem_17 (h : ∀ A ∈ 𝔩, (Z * toR A).trace = 0) (hY : Y ∈ aux_sym_4713 𝔩) : (Z * Y).trace = 0 :=
  aux_lem_31391 (P := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ Z)) h hY
theorem aux_lem_26271 (h : auxDef_7669 𝔩) (hY : Y ∈ aux_sym_4713 𝔩) : aux_sym_2941 Y :=
  aux_lem_31391 (P := LinearMap.ker (LinearMap.mulRight ℝ (J (Fin g) ℝ) ∘ₗ
    (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap + LinearMap.mulLeft ℝ (J (Fin g) ℝ))) (fun A hA => by
      have := congrArg toR (h A hA)
      rw [aux_eq_lem_1742, aux_eq_lem_4133, aux_eq_lem_4133, aux_eq_lem_7760] at this
      exact this.trans (Matrix.map_zero _ (by simp))) hY
theorem aux_eq_lem_7561 (h4 : aux_sym_1764) (𝔩 h_step_24355 : Lie g) : aux_sym_4713 (𝔩 ⊓ h_step_24355) = aux_sym_4713 𝔩 ⊓ aux_sym_4713 h_step_24355 := by
  have := (h4 g).1 {𝔩, h_step_24355}
  rwa [sInf_pair, iInf_pair] at this
theorem trace_eq_lem_36 {R : Type} [CommRing R] (a b c : AuxNs196 g R) :
    ((a * b - b * a) * c).trace = (a * (b * c - c * b)).trace := by
  rw [sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc b, trace_mul_comm b, mul_assoc, mul_assoc]
theorem aux_eq_lem_10300 (τ : aux_sym_3628 g) : J (Fin g) ℝ * aux_sym_9137 τ = aux_sym_822 τ := by simp [aux_sym_9137, ← mul_assoc, J_squared]

end aux_sym_9078.aux_sym_7320.T
