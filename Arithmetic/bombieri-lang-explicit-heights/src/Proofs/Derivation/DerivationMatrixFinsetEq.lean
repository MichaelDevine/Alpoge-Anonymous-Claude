module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace14
public import Proofs.IntermediateField.IntermediateFieldValuationDerivation21

@[expose] public section

namespace aux_sym_5167.V.AuxNs5957

theorem eq_of_derivation_lem_439 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] (d : ι → Derivation ℚ K K)
    (u : ι → K) : aux_sym_7846 d u = aux_sym_10671 d u :=
  (Matrix.det_transpose _).symm

theorem aux_sym_12 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) (x : z.A) : z.val x = z.φ x :=
  dite_eq_left x.2

theorem aux_lem_10388 (h : intermediateFieldDerivationDef_9) : auxDef_12438 := fun K _ _ κ s T hT => h K κ (Fin s) T hT

theorem aux_lem_11549 (h : intermediateFieldDerivationRingHomDef_8) : aux_sym_5167.V.AuxNs432 := by
  classical
  intro X K₀ _ _ h_step_45138 ι n aux_sym_1508 T₀ hT B _ u _ aux_sym_5952
  obtain ⟨ψ, S, G, N, hψ, hS, h_step_50900, H⟩ := h X.K X.κ K₀ h_step_45138 X.fld_2344 X.fg ι n X.s aux_sym_1508 T₀ X.D (hT ▸ X.basis)
    (hT ▸ ⟨X.vertical, X.dual⟩) B u
  refine ⟨ψ, S, insert ψ (insert ψ⁻¹ (G ∪ Finset.univ.image fun a => ι (aux_sym_7846 aux_sym_1508 (u a)))), N, hS,
    fun c hc => by simp [h_step_50900 hc], by simp, fun F _ z hG => ?_⟩
  have m₁ : ψ ∈ z.A := hG _ (by simp)
  have m₂ : ψ⁻¹ ∈ z.A := hG _ (by simp)
  have m₃ : ∀ a, ι (aux_sym_7846 aux_sym_1508 (u a)) ∈ z.A := fun a => hG _ (by simp)
  refine ⟨?_, fun w μ hμ hw a => ?_⟩
  · have one : (⟨ψ, m₁⟩ : z.A) * ⟨ψ⁻¹, m₂⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hψ)
    rw [aux_sym_12 z ⟨ψ, m₁⟩]
    exact left_ne_zero_of_mul_eq_one (by rw [← map_mul, one, map_one])
  · obtain ⟨e, x, y, hx, hy, ne, le₁, le₂⟩ := H z.A (fun g hg => hG g (by simp [hg])) F z.φ w μ hμ
      (fun c hc => aux_sym_12 z c ▸ hw c hc) a (eq_of_derivation_lem_439 aux_sym_1508 (u a) ▸ aux_sym_5952 a)
    have ex : z.val ψ * z.val (ι (aux_sym_7846 aux_sym_1508 (u a))) = z.φ x := by
      rw [aux_sym_12 z ⟨ψ, m₁⟩, aux_sym_12 z ⟨_, m₃ a⟩, ← map_mul]
      exact congrArg z.φ (Subtype.ext (by rw [hx, ← eq_of_derivation_lem_439]; rfl))
    have aux_sym_5223 : z.val (aux_sym_7846 X.D (ι ∘ u a ∘ e)) = z.φ y := by rw [eq_of_derivation_lem_439, ← hy, aux_sym_12]
    exact ⟨e, aux_sym_5223 ▸ ne, by rw [ex, aux_sym_5223]; exact le₁, by rw [ex, aux_sym_5223]; exact le₂⟩

end aux_sym_5167.V.AuxNs5957
