import Mathlib

section

namespace aux_sym_4781.AuxNs5957

section Defs

variable {K : Type} [Field K] [CharZero K]

def intermediateFieldDerivationDef (κ : IntermediateField ℚ K) (d : Derivation ℚ K K) : Prop := ∀ x ∈ κ, d x ∈ κ

def auxDef_2958 (κ : IntermediateField ℚ K) (d : Derivation ℚ K K) : Prop := ∀ x ∈ κ, d x = 0

noncomputable def aux_sym_10671 {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → Derivation ℚ K K)
    (u : ι → K) : K :=
  (Matrix.of fun i j => d j (u i) / u i).det

def AuxNs1177 (κ : IntermediateField ℚ K) {ι : Type} [DecidableEq ι] (D : ι → Derivation ℚ K K)
    (T : ι → K) : Prop :=
  (∀ i, auxDef_2958 κ (D i)) ∧ ∀ i j, D i (T j) = if i = j then 1 else 0

end Defs

end aux_sym_4781.AuxNs5957

namespace aux_sym_5167.V.AuxNs5957

open aux_sym_4781.AuxNs5957

def intermediateFieldDerivationDef_9 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K)
  (ι : Type) [DecidableEq ι] (T : ι → K), IsTranscendenceBasis κ T →
    ∃ D : ι → Derivation ℚ K K, AuxNs1177 κ D T

def intermediateFieldDerivationDef_13 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K)
  (L : Type) [Field L] [CharZero L] [Algebra K L] (ι : Type) (T : ι → K), IsTranscendenceBasis κ T →
    ∀ d : Derivation ℚ K L, (∀ x ∈ κ, d x = 0) → (∀ i, d (T i) = 0) → d = 0

def intermediateFieldValuationMvpolyDef : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K),
  (⊤ : IntermediateField κ K).FG → ∀ (s : ℕ) (T : Fin s → K), IsTranscendenceBasis κ T →
  ∀ ρ : K, ¬ IsIntegral (Algebra.adjoin κ (Set.range T)) ρ →
  ∃ (q : MvPolynomial (Fin s) κ) (v : Valuation K (WithZero (Multiplicative ℤ)))
    (R B : Subalgebra ℚ K) (e : Finset K),
    Prime q ∧ 1 < v ρ ∧ v (MvPolynomial.aeval T q) < 1 ∧
    (∀ x, x ∈ R ↔ ∃ a b : MvPolynomial (Fin s) κ, ¬ q ∣ b ∧
      x * MvPolynomial.aeval T b = MvPolynomial.aeval T a) ∧
    (∀ x, x ∈ B ↔ IsIntegral R x) ∧ (∀ x, x ∈ B ↔ x ∈ Submodule.span R (e : Set K)) ∧
    (∀ b ∈ B, v b ≤ 1) ∧ ∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a

end aux_sym_5167.V.AuxNs5957

namespace aux_sym_4781.AuxNs5957

def intermediateFieldDerivationSubmoduleDef : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K),
  (⊤ : IntermediateField κ K).FG → ∀ (c s : ℕ) (δ : Fin c → Derivation ℚ K K)
  (D : Fin s → Derivation ℚ K K), (∀ a, intermediateFieldDerivationDef κ (δ a)) →
  (∀ E, auxDef_2958 κ E → E ∈ Submodule.span K (Set.range D)) →
  ∀ (ξ : Fin c ⊕ Fin s → K) (B₀ : Fin s → Fin c ⊕ Fin s), aux_sym_10671 D (ξ ∘ B₀) ≠ 0 →
  IsIntegral (Algebra.adjoin κ (Set.range fun B : Fin s → Fin c ⊕ Fin s =>
      aux_sym_10671 D (ξ ∘ B) / aux_sym_10671 D (ξ ∘ B₀)))
    (aux_sym_10671 (Sum.elim δ D) ξ / aux_sym_10671 D (ξ ∘ B₀))

def derivationDef_89 : Prop := ∀ (K : Type) [Field K] [CharZero K] (c s : ℕ)
  (δ : Fin c → Derivation ℚ K K) (D : Fin s → Derivation ℚ K K) (ξ : Fin c ⊕ Fin s → K),
  aux_sym_10671 (Sum.elim δ D) ξ ≠ 0 → ∃ B₀ : Fin s → Fin c ⊕ Fin s, aux_sym_10671 D (ξ ∘ B₀) ≠ 0

end aux_sym_4781.AuxNs5957

end
