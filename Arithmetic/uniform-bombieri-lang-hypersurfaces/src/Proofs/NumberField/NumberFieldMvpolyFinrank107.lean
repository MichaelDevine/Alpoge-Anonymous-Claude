import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs11

namespace aux_sym_5167.AuxNs4873

open MvPolynomial NumberField Module Height V.aux_sym_956 V.aux_sym_7037 AuxNs228

def numberFieldFinrankRingHomDef_4 (G : ℕ → ℕ) : Prop := ∀ (g t M N : ℕ) (π : Fin (N + 1) → Fin (M + 1)) (L : Type) [Field L] [CharZero L]
  (Y : Fin (M + 1) → L) (F : Type) [Field F] [NumberField F] (j : F →+* L) (y : Fin (N + 1) → F), M ≤ g → N ≤ g →
  t ≤ g → π 0 = 0 → Y 0 = 1 → j ∘ y = Y ∘ π →
  (∀ (K : Type) [Field K] [CharZero K] (Z : Fin (M + 1) → K), AuxNs3351 Z Y →
    (∀ P, aux_sym_388 g P → aeval Y P = 0 → aeval Z P = 0) → ∀ (X : AuxNs2966 N) (ι : X.K →+* K), ι ∘ X.x = Z ∘ π → t ≤ X.n →
      IsGeneralTypeInternal ℚ X.K X.n) →
  (∀ c : Fin t → Fin (N + 1), aux_sym_6190 (G g) (y ∘ c)) ∨
    logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def AuxNs309 : Prop := numberFieldFinrankRingHomDef_4 fun g => ack 21 (g + 5)

end aux_sym_5167.AuxNs4873
