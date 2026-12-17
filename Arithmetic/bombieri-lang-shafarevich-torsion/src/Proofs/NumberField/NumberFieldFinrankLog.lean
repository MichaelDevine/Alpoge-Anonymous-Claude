import Proofs.Galois.GaloisIntermediateFieldNumberField17
import Proofs.NumberField.NumberFieldPlaceMvpoly37

noncomputable section

open NumberField Module

namespace aux_sym_4033.aux_sym_7037

def numberFieldFinrankLogDef_117 : Prop := ∀ (b c m p N : ℕ) (ι K : Type) [Fintype ι] [Field K] [NumberField K] (y : ι → K) (τ : Fin p → K)
  (u : Fin c → Fin p → K) (J ξ : Fin c → K) (f : K), c ≤ b → m ≤ b → 0 < N → f ≠ 0 → (∀ a, τ a ≠ 0) →
  (∀ j, ξ j ≠ 0 ∧ J j ≠ 0 ∧ ∀ i, u j i ≠ 0) →
  AuxNs2555 b (fun _ : Unit => (0 : K)) (fun j (i : Option (Fin p)) => J j ^ m / f / i.elim 1 τ) (fun _ _ => 0) →
  AuxNs2555 b y (fun j => aux_sym_7269 ((J j * ξ j) ^ m / f) τ (u j) (ξ j)) (fun j => Sum.elim (fun _ => 0) fun _ => (ξ j)⁻¹) →
  (∀ O : ValuationSubring K, O.valuation (N : K) = 1 → ∀ i, y i ∈ O) → ∃ a a',
    Height.logHeight (aux_sym_62 τ) ≤ m * aux_sym_5167.V.aux_sym_5267 J u a a' + finrank ℚ K * (b + 3) ^ 3 * (1 + Real.log N)

structure AuxStruct82 : Prop where
  AuxNs1639 : cardDef_39 → numberFieldFinrankLogDef_117
  AuxNs6395 : computableDef_20 → mvpolyEventuallyFilterDef_2 → AuxNs1919 → numberFieldFinrankLogDef_117 → aux_sym_5167.AuxNs395.auxDef_12403 → numberFieldFinrankLogDef_19

end aux_sym_4033.aux_sym_7037
