import Proofs.MatrixLinear.CanonicalHeightsSubmodule172
import Proofs.MatrixLinear.MatrixLinearNs2782SubmoduleProd
set_option autoImplicit false

theorem CanonicalHeights.P.core_arithmetic_eq_lem_18518 : CanonicalHeights.MatrixLinearStruct150 := by
  intro ι Z _ y S k₀ m N J hy hS
  have : Infinite CanonicalHeights.Q := Infinite.of_injective (Nat.cast : ℕ → CanonicalHeights.Q) Nat.cast_injective
  have : Nonempty S := hS.to_subtype
  have hy' : ∀ z : S, (fun z : S => y z) z ≠ 0 := fun z => hy z
  have hr : ∀ e, CanonicalHeights.artinGaloisDef_56 e y S = Module.finrank CanonicalHeights.Q (CanonicalHeights.P.MatrixLinearNs2782.submoduleProdDef e fun z : S => y z) := fun e => rfl
  have PolynomialRingsNs244 := fun e => CanonicalHeights.P.MatrixLinearNs2782.finrank_card_le_lem_54 (fun z : S => y z) hy' e
  refine ⟨fun e => ?_, fun hN matrix_eq_zero_lem_168 => ?_⟩
  · simp only [hr]
    exact PolynomialRingsNs244 e
  · obtain ⟨i, hi, h⟩ := CanonicalHeights.P.MatrixLinearNs2782.matrix_linear_exists_lem_400 (fun i => CanonicalHeights.artinGaloisDef_56 (k₀ + i * m) y S) N J hN
      (by simp only [hr]; exact (PolynomialRingsNs244 _).1)
      (lt_of_le_of_lt (by simp only [hr]; exact (PolynomialRingsNs244 _).2.2) matrix_eq_zero_lem_168)
    refine ⟨i, hi, ?_⟩
    have h' : N * CanonicalHeights.artinGaloisDef_56 (k₀ + (i + 1) * m) y S ≤ (N + 1) * CanonicalHeights.artinGaloisDef_56 (k₀ + i * m) y S := h
    have e1 : k₀ + (i + 1) * m = k₀ + i * m + m := by ring
    rw [e1] at h'
    exact h'
