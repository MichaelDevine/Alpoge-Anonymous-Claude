module
public import Proofs.NumberField.NumberFieldPlaceFinrank47

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

def numberFieldDef_213 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n q : ℕ) (L : Fin q → Fin n → K) (x : Fin n → K), 0 ≤ placeFinrankIdealDef L x

def numberFieldDef_86 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n q : ℕ) (L : Fin q → Fin n → K), 1 ≤ n → n ≤ q → linIndepDef_4 L →
    ∀ j, L j ≠ 0

def numberFieldPlaceFinrankDef_56 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n q : ℕ) (L : Fin q → Fin n → K), 1 ≤ n → n < q → linIndepDef_4 L →
    ∀ x : Fin n → K, x ≠ 0 → (∀ j, L j ⬝ᵥ x ≠ 0) →
    ∃ (T : Finset (FinitePlace K)) (h_step_14247 : InfinitePlace K → Fin n → Fin q) (aux_sym_5389 : FinitePlace K → Fin n → Fin q),
      AuxNs100 L T h_step_14247 aux_sym_5389 ∧
      (q : ℝ) * aux_decl_372 x ≤ placeFinrankLogDef_2 L T h_step_14247 aux_sym_5389 x + placeFinrankIdealDef L x -
        (n.choose 2 : ℝ) * (Real.log (placeIdealFinsetDef T) / (Module.finrank ℚ K : ℝ)) + C n q * aux_sym_8602 L

def auxDef_8167 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (n q d t : ℕ) : ℕ :=
  max (A n q d (2 * t + 1)) (2 * (t + 1) * C n q + 1)

end aux_sym_5167.AuxNs191.AuxNs380
