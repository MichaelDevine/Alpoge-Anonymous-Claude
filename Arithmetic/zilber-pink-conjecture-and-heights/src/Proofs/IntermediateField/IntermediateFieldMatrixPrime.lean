import Proofs.IntermediateField.IntermediateFieldMatrixDet17
import Proofs.Matrix.MatrixRingHomPrime4
import Proofs.Galois.GaloisIntermediateFieldNumberField55

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs6498
open Matrix

def aux_sym_4776 {p : ℕ} (v : aux_sym_360 p) : Prop := ∃ u : aux_sym_7836.AuxNs5604 p, AuxNs2424.aux_sym_7783 u ∧ ∀ x, x ∈ v.V ↔ u.ν x ≤ 1
def intermediateFieldPrimeComplexDef_2 (S : aux_sym_10109) : Prop := ∀ D c 𝔱, aux_sym_6058 D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : AuxNs38) (l : ℕ) (H : aux_sym_7836.AuxNs4060 s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (K : IntermediateField ℚ ℂ) (𝒢 : Set (DerivationMatrixDetStruct (S.C D) s K N₀)), s.L = H.L ∧ aux_sym_5566.Std H ∧
  (∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧ 0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ AuxNs1678 (S.C D) s 𝒢 ∧
  ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : aux_sym_360 p, (∀ M ∈ auxDef_501 D.n p, AuxNs4222 v (S.C D) M 0) ∧
    ((∀ a ∈ K, a ∈ v.V → v.V.valuation (a ^ p - a) < 1) → ∃ δ, CoprimeStruct2 v (S.C D) r (3 * m) c 𝔱 δ ∧
      (aux_sym_4776 v → ∃ 𝒜 Φ, IntermediateFieldMatrixDetStruct v (S.C D) s H 𝒜 Φ 𝒢 c δ ∧ coprimeSumDef 𝒜 r (3 * m) c 𝔱))

end aux_sym_6671.AuxNs6498
