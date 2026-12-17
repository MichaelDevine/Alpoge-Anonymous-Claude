import Proofs.NumberField.NumberFieldPlaceMvpoly33
import Proofs.NumberField.NumberFieldMvpolyPoly46

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs395.AuxNs4486
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391 aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs5910.AuxNs35
open Fintype (card)

theorem aux_lem_16255 : cardDef_40 := by
  intro K γ σ τ _ _ _ _ _ s r 𝒮 c t ϑ z l w g₀ φ hφ ζ hζ i hW hB hA aux_sym_4395 hreg
  have hz : ∀ k, AuxNs6360 1 w (Sum.elim z (0 : Fin s → K) k) := by
    rintro (k | k)
    · simpa [← congrFun hζ k] using aux_lem_26158 (w := w) (ζ k)
    · exact aux_lem_1836 1
  have h_step_40667 := hreg.2.2 l
  unfold AuxNs1544.aux_sym_271 at h_step_40667
  have h_step_37854 : aux_sym_5167.V.mvpolyPolyEvalDef_14 c t ϑ (𝒮.A l) ≠ 0 := by
    intro h; rw [h, zero_div] at h_step_40667; exact h_step_40667 rfl
  have hB0 : aux_sym_5167.V.mvpolyPolyEvalDef_14 c t ϑ 𝒮.B ≠ 0 := by
    intro h; rw [h, div_zero] at h_step_40667; exact h_step_40667 rfl
  have h_step_7257 := aux_sym_3880 (Nat.pow_le_pow_left (by omega : g₀ + 1 ≤ 2 * g₀ + 1) 3)
    (of_mvpoly_poly_lem_33 c t φ hφ aux_sym_4395 hA)
  have h_step_21099 := aux_sym_3880 (Nat.pow_le_pow_left (by omega : g₀ + 1 ≤ 2 * g₀ + 1) 3)
    (of_mvpoly_poly_lem_33 c t φ hφ aux_sym_4395 hB)
  have hsA := card_of_mvpoly_poly_lem_2 𝒮 c t ϑ _ φ hφ hz aux_sym_4395 hA hW hreg.2.1
  have hsB := card_of_mvpoly_poly_lem_2 𝒮 c t ϑ _ φ hφ hz aux_sym_4395 hB hW hreg.2.1
  have key := aux_lem_33085 (aux_lem_26158 (w := w) i)
    (aux_lem_9051 (aux_lem_26012 hsA h_step_7257 h_step_37854) (aux_lem_26012 hsB h_step_21099 hB0))
  refine aux_sym_3880 ?_ key
  have h1 : (2 * g₀ + 1) ^ 3 ≤ (2 * g₀ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 8 ≤ (2 * g₀ + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (2 * g₀ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  nlinarith

end aux_sym_5167.AuxNs105.AuxNs395.AuxNs4486
