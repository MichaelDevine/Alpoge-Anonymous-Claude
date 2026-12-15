module
public import Proofs.WittSubspace.VAbelianHeights608
public import Proofs.PolynomialRings.MatrixLinearNs2526DefsPolynomialRingsMem

@[expose] public section

namespace Arithmetic2.V.MatrixLinearNs2526

theorem matrix_linear_eq_lem_8170 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] (d : ι → Derivation ℚ K K)
    (u : ι → K) : abelianHeightsDef_608 d u = matrixDetDef_90 d u :=
  (Matrix.det_transpose _).symm

theorem matrix_linear_eq_lem_10 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) (x : z.A) : z.val x = z.φ x :=
  dite_eq_left x.2

theorem matrix_linear_eq_lem_4364 (h : PolynomialRingsStruct130) : AbelianHeightsStruct214 := fun K _ _ κ s T hT => h K κ (Fin s) T hT

theorem matrix_linear_eq_lem_4834 (h : PolynomialRingsStruct414) : Arithmetic2.V.CoreArithmeticNs220 := by
  classical
  intro X K₀ _ _ h_step_hyp_50974 ι n deriv_sum_eq_of_coeff_lem T₀ hT B _ u _ matrix_eq_zero_lem_168
  obtain ⟨ψ, S, G, N, hψ, hS, h_step_hyp_57512, H⟩ := h X.K X.κ K₀ h_step_hyp_50974 X.val_fld_5326 X.fg ι n X.s deriv_sum_eq_of_coeff_lem T₀ X.D (hT ▸ X.basis)
    (hT ▸ ⟨X.vertical, X.dual⟩) B u
  refine ⟨ψ, S, insert ψ (insert ψ⁻¹ (G ∪ Finset.univ.image fun a => ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u a)))), N, hS,
    fun c hc => by simp [h_step_hyp_57512 hc], by simp, fun F _ z hG => ?_⟩
  have m₁ : ψ ∈ z.A := hG _ (by simp)
  have m₂ : ψ⁻¹ ∈ z.A := hG _ (by simp)
  have m₃ : ∀ a, ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u a)) ∈ z.A := fun a => hG _ (by simp)
  refine ⟨?_, fun w μ hμ hw a => ?_⟩
  · have one : (⟨ψ, m₁⟩ : z.A) * ⟨ψ⁻¹, m₂⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hψ)
    rw [matrix_linear_eq_lem_10 z ⟨ψ, m₁⟩]
    exact left_ne_zero_of_mul_eq_one (by rw [← map_mul, one, map_one])
  · obtain ⟨e, x, y, hx, hy, ne, le₁, le₂⟩ := H z.A (fun g hg => hG g (by simp [hg])) F z.φ w μ hμ
      (fun c hc => matrix_linear_eq_lem_10 z c ▸ hw c hc) a (matrix_linear_eq_lem_8170 deriv_sum_eq_of_coeff_lem (u a) ▸ matrix_eq_zero_lem_168 a)
    have ex : z.val ψ * z.val (ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u a))) = z.φ x := by
      rw [matrix_linear_eq_lem_10 z ⟨ψ, m₁⟩, matrix_linear_eq_lem_10 z ⟨_, m₃ a⟩, ← map_mul]
      exact congrArg z.φ (Subtype.ext (by rw [hx, ← matrix_linear_eq_lem_8170]; rfl))
    have mvpolyPolyMvpolyDef_202 : z.val (abelianHeightsDef_608 X.D (ι ∘ u a ∘ e)) = z.φ y := by rw [matrix_linear_eq_lem_8170, ← hy, matrix_linear_eq_lem_10]
    exact ⟨e, mvpolyPolyMvpolyDef_202 ▸ ne, by rw [ex, mvpolyPolyMvpolyDef_202]; exact le₁, by rw [ex, mvpolyPolyMvpolyDef_202]; exact le₂⟩

end Arithmetic2.V.MatrixLinearNs2526
