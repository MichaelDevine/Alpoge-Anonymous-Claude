module
public import Proofs.NumberField.NumberFieldValuationDerivation2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs6660
open aux_sym_5167.AuxNs416 aux_sym_5167.V.aux_sym_956

theorem eq_of_number_field_derivation_lem_2 (hFE : numberFieldDerivationLinearMapDef) {k K : Type} [Field k]
    [NumberField k] [Field K] [Algebra k K] [CharZero K] {n : ℕ} (hrank : Module.rank K Ω[K⁄k] = n)
    (aux_sym_1508 : Module.Basis (Fin n) K (Derivation ℚ K K)) {τ y : Fin n → K}
    (aux_sym_2511 : ∀ a b, aux_sym_1508 b (τ a) = if a = b then 1 else 0) {a φ c : K}
    (h : a • φ • exteriorPower.ιMulti K n (fun i => KaehlerDifferential.D k K (τ i)) =
      c • exteriorPower.ιMulti K n (fun i => KaehlerDifferential.D k K (y i))) :
    a * φ = c * aux_sym_211 (fun j => aux_sym_1508 j) y := by
  obtain ⟨E, hE, -⟩ := hFE k K n hrank aux_sym_1508
  have hτ : (Matrix.of fun i j => aux_sym_1508 j (τ i)).det = 1 := by
    have aux_sym_3753 : (Matrix.of fun i j => aux_sym_1508 j (τ i)) = 1 := by
      ext i j
      simp [aux_sym_2511, Matrix.one_apply]
    rw [aux_sym_3753, Matrix.det_one]
  have h_step_42058 := congrArg E h
  simp only [map_smul, smul_eq_mul] at h_step_42058
  rw [hE τ, hE y, hτ, mul_one] at h_step_42058
  simpa [aux_sym_211, mul_assoc] using h_step_42058

end aux_sym_5167.AuxNs416.AuxNs6660
