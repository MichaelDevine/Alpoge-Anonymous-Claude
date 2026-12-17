import Proofs.General.Option3
import Proofs.IntermediateField.IntermediateFieldValuationDerivation62
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace97

section

noncomputable section
namespace aux_sym_4781.AuxNs2616.AuxNs370
open NumberField Module aux_sym_4157 Filter MvPolynomial

def aux_decl_646 : Prop := (∀ (F : Type) [Field F] [NumberField F], ht (0 : F) = 0 ∧ ht (1 : F) = 0 ∧
    ∀ x y : F, 0 ≤ ht x ∧ ht (x + y) ≤ ht x + ht y + 1 ∧ ht (x * y) ≤ ht x + ht y ∧ ht (-x) = ht x ∧
    ht x⁻¹ = ht x) ∧
  ∀ q : ℚ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], ht (q : F) ≤ C

def intermediateFieldDerivationSumDef_2 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K)
    (s : ℕ) (T : Fin s → K)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis κ T → aux_sym_4781.AuxNs5957.AuxNs1177 κ D T →
    ∀ E : Derivation ℚ K K, (∀ x ∈ κ, E x = 0) → E = ∑ j, E (T j) • D j

def intermediateFieldDerivationRingHomDef_3 : Prop := ∀ (K₀ K : Type) [Field K₀] [CharZero K₀] [Field K] [CharZero K]
    (j : K₀ →+* K)
  (aux_sym_6518 : IntermediateField ℚ K₀) (κ : IntermediateField ℚ K) (s : ℕ) (T₀ : Fin s → K₀)
  (D₀ : Fin s → Derivation ℚ K₀ K₀)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis aux_sym_6518 T₀ → (∀ x ∈ aux_sym_6518, j x ∈ κ) →
    aux_sym_4781.AuxNs5957.AuxNs1177 aux_sym_6518 D₀ T₀ → aux_sym_4781.AuxNs5957.AuxNs1177 κ D (j ∘ T₀) → ∀ a x, j (D₀ a x) = D a (j x)

def placeIdealDef_3 : Prop := ∃ e : FinitePlace ℚ ≃ Nat.Primes, ∀ w : FinitePlace ℚ,
  Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧ ∀ x : ℚ, w x = aux_sym_5179 (some (e w)) x

open Classical in
def logOptionSumDef : Prop := ∀ (B τ : Type) [Finite B] [Finite τ] (j : B → ℚ) (u : B → τ → ℚ),
  (∀ β k, u β k ≠ 0) → ∀ b : Option Nat.Primes → B, ∃ a b', aux_sym_5167.V.aux_sym_5267 j u a b' = ∑ᶠ w,
    (Real.log (aux_sym_5179 w (j (b w))) - w.elim 0 fun q => if ∃ k,
        aux_sym_5179 w (u (b w) k) ≠ 1 then Real.log (q : ℕ) else 0)

def auxDef_2962 : Prop := aux_sym_5167.V.AuxNs5957.intermediateFieldDerivationDef_13 → intermediateFieldDerivationSumDef_2 ∧ intermediateFieldDerivationRingHomDef_3
def auxDef_5184 : Prop := placeIdealDef_3 → logOptionSumDef

end aux_sym_4781.AuxNs2616.AuxNs370
