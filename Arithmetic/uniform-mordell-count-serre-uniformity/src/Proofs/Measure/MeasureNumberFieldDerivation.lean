module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace24
public import Proofs.IntermediateField.IntermediateFieldDerivationPoly10

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_6479.AuxNs3730
open NumberField Filter AuxNs289 AuxNs370

def derivationEventuallyLogDef : Prop := ∀ (𝒮 : AuxNs1802) (X : AuxNs1544 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.AuxNs2493 Φ → X.AuxNs670 v → ∃ C : ℝ, ∀ᶠ i in 𝒮.U,
    (∀ w, 0 < X.finsetOptionDef_6 Φ (X.aux_sym_7139 v) i w ∧
      (∃ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.aux_sym_9047 i w (f k)) ∧ aux_sym_7846 v f ≠ 0 ∧
        X.finsetOptionDef_6 Φ (X.aux_sym_7139 v) i w = aux_sym_5179 w (𝒮.𝔸.val i (X.ι (aux_sym_7846 v f)))) ∧
      ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.aux_sym_9047 i w (f k)) →
        aux_sym_5179 w (𝒮.𝔸.val i (X.ι (aux_sym_7846 v f))) ≤ X.finsetOptionDef_6 Φ (X.aux_sym_7139 v) i w) ∧
    (Function.support fun w => Real.log (X.finsetOptionDef_6 Φ (X.aux_sym_7139 v) i w)).Finite ∧
    |∑ᶠ w, Real.log (X.finsetOptionDef_6 Φ (X.aux_sym_7139 v) i w)| ≤ C * 𝒮.J i

def logSumDef_6 : Prop := ∀ x : ℚ, x ≠ 0 → (Function.support fun w => Real.log (aux_sym_5179 w x)).Finite ∧
  ∑ᶠ w, Real.log (aux_sym_5179 w x) = 0 ∧ ∑ᶠ w, |Real.log (aux_sym_5179 w x)| ≤ 2 * aux_sym_4157.ht x

def AuxNs5256 : Prop := ∀ (𝒮 : AuxNs1802) (X : AuxNs1544 𝒮),
  (∀ ξ : Fin X.s → X.K, aux_sym_7846 X.D ξ ≠ 0 → IsTranscendenceBasis X.κ ξ ∧ ∃ E, intermediateFieldDerivationDef_17 X.κ E ξ) ∧
    ∀ (b : ℕ) (t : Fin b → X.K), AlgebraicIndependent X.κ t → ∃ D, AuxNs5957.AuxNs1177 X.κ D t

def derivationDef_134 : Prop := ∀ (𝒮 : AuxNs1802) (X : AuxNs1544 𝒮) (b r : ℕ) (t : Fin b → X.K)
  (D : Fin b → Derivation ℚ X.K X.K) (v : Fin r → Derivation ℚ X.K X.K), b + r = X.s → AuxNs5957.AuxNs1177 X.κ D t →
  X.AuxNs670 v → (∀ a k, v a (t k) = 0) → ∃ Δ : X.K, Δ ≠ 0 ∧ ∀ (ξ : Fin X.s → X.K) (E : Fin X.s → Derivation ℚ X.K X.K),
    intermediateFieldDerivationDef_17 X.κ E ξ → ∀ B : Fin b → Fin X.s, Function.Injective B → ∃ B' : Fin r → Fin X.s, ∀ τ : Fin b → X.K,
      (∀ a, τ a ∈ intermediateFieldDef_48 X.κ t) →
      (aux_sym_7846 D τ * aux_sym_7846 v (ξ ∘ B')) ^ 2 = (Δ * aux_sym_7846 X.D ξ * aux_sym_7846 (E ∘ B) τ) ^ 2

open Classical in
def derivationOptionSumDef : Prop := ∀ (𝒮 : AuxNs1802) (X : AuxNs1544 𝒮) (b : ℕ) (t : Fin b → X.K) (D : Fin b → Derivation ℚ X.K X.K),
  AlgebraicIndependent X.κ t → AuxNs5957.AuxNs1177 X.κ D t → ∀ 𝒯 : Finset (Fin b → X.K),
  (∀ τ ∈ 𝒯, ∀ a, τ a ∈ intermediateFieldDef_48 X.κ t) → ∀ ε > (0 : ℝ), ∀ᶠ i in 𝒮.U, ∀ τ : Option Nat.Primes → Fin b → X.K,
    (∀ w, τ w ∈ 𝒯 ∧ aux_sym_7846 D (τ w) ≠ 0) →
    ∑ᶠ w, (Real.log (aux_sym_5179 w (𝒮.𝔸.val i (X.ι (aux_sym_7846 D (τ w))))) -
      w.elim 0 fun q => if ∃ k, aux_sym_5179 w (𝒮.𝔸.val i (X.ι (τ w k))) ≠ 1 then Real.log (q : ℕ) else 0) ≤ ε * 𝒮.J i

open Classical in
def derivationLogFinsetDef : Prop := ∀ (𝒮 : AuxNs1802) (X : AuxNs1544 𝒮) (Φ : Finset X.K) (b r : ℕ) (t : Fin b → X.K)
  (D : Fin b → Derivation ℚ X.K X.K) (v : Fin r → Derivation ℚ X.K X.K), X.AuxNs2493 Φ → b + r = X.s →
  AlgebraicIndependent X.κ t → AuxNs5957.AuxNs1177 X.κ D t → X.AuxNs670 v → (∀ a k, v a (t k) = 0) →
  ∃ (Δ : X.K) (𝒯 : Finset (Fin b → X.K)) (P : Finset (Option Nat.Primes)) (C : ℝ), Δ ≠ 0 ∧
    (∀ τ ∈ 𝒯, ∀ a, τ a ∈ intermediateFieldDef_48 X.κ t) ∧ ∀ᶠ i in 𝒮.U, ∀ w, ∃ τ ∈ 𝒯, aux_sym_7846 D τ ≠ 0 ∧
      Real.log (X.finsetOptionDef_6 Φ (X.aux_sym_7139 X.D) i w) + Real.log (aux_sym_5179 w (𝒮.𝔸.val i (X.ι Δ))) ≤
        Real.log (X.finsetOptionDef_6 Φ (X.aux_sym_7139 v) i w) + (Real.log (aux_sym_5179 w (𝒮.𝔸.val i (X.ι (aux_sym_7846 D τ)))) -
          w.elim 0 fun q => if ∃ k, aux_sym_5179 w (𝒮.𝔸.val i (X.ι (τ k))) ≠ 1 then Real.log (q : ℕ) else 0) +
        (w.elim 0 fun q => if q ∈ 𝒮.E i then Real.log (q : ℕ) else 0) + if w ∈ P then C else 0

def auxDef_3243 : Prop := AuxNs1781 → intermediateFieldDerivationSumDef_2 → logSumDef_6 → derivationEventuallyLogDef
def auxDef_3350 : Prop := AuxNs5957.intermediateFieldDerivationDef_9 → AuxNs5256
def auxDef_3218 : Prop := intermediateFieldDerivationSumDef_2 → derivationDef_134
def auxDef_8182 : Prop := auxDef_12438 → intermediateFieldDerivationRingHomDef_3 → eventuallyLogOptionDef → derivationOptionSumDef
def auxDef_13023 : Prop :=
  AuxNs1781 → numberFieldRingHomEventuallyDef → derivationEventuallyLogDef → AuxNs5256 → derivationDef_134 → intermediateFieldDerivationFinsetDef_6 → derivationLogFinsetDef
def AuxNs4075 : Prop := AuxNs1781 → derivationEventuallyLogDef → logSumDef_6 → AuxNs5256 → derivationOptionSumDef → derivationLogFinsetDef → AuxNs3730

theorem of_measure_sum_lem (dual : AuxNs5957.intermediateFieldDerivationDef_9) (aux_sym_1516 : auxDef_12438) (values : AuxNs1781) (points : numberFieldRingHomEventuallyDef)
    (expansion : intermediateFieldDerivationSumDef_2) (aux_sym_2581 : intermediateFieldDerivationRingHomDef_3) (aux_sym_2013 : intermediateFieldDerivationFinsetDef_6) (gate : eventuallyLogOptionDef)
    (product : logSumDef_6) (volume : auxDef_3243) (aux_sym_6266 : auxDef_3350) (split : auxDef_3218)
    (sub : auxDef_8182) (loc : auxDef_13023) (sum : AuxNs4075) : AuxNs3730 :=
  sum values (volume values expansion product) product (aux_sym_6266 dual) (sub aux_sym_1516 aux_sym_2581 gate)
    (loc values points (volume values expansion product) (aux_sym_6266 dual) (split expansion) aux_sym_2013)

end aux_sym_5167.V.aux_sym_6479.AuxNs3730
