module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldKaehler3

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_956
open MvPolynomial

def mvpolyAevalDef_48 : Prop := ∀ (K : Type) [Field K] [CharZero K] (a n : ℕ) (ξ : ℕ → K) (W : MvPolynomial ℕ ℤ),
  W ∈ supported ℤ (Set.Iio (a + n + 1)) → aeval ξ W = 0 →
    (∀ f ∈ supported ℤ (Set.Iio (a + n + 1)), aeval ξ f = 0 → W ∣ f) →
    (∀ κ : K, ∃ D p : MvPolynomial ℕ ℤ, D ∈ supported ℤ (Set.Iio (a + n)) ∧ p ∈ supported ℤ (Set.Iio (a + n + 1)) ∧
      aeval ξ D ≠ 0 ∧ aeval ξ D * κ = aeval ξ p) →
    ∀ (J : ℕ) (A : Fin J → AuxNs4495 (fun i : Fin a => ξ i) n), auxDef_10 A →
      ∃ P : AuxNs5049, P.1.val X = W ∧ P.check a (a + n) = true

def auxDef_7372 : Prop := mvpolyCoeffMultisetDef → mvpolyAevalDef_48

def auxDef_8757 : Prop := mvpolyAevalDef_48 → auxDef_8900

end aux_sym_5167.V.aux_sym_956
