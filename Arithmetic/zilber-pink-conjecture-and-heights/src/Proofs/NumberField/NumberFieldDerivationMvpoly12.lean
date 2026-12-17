import Mathlib
import Proofs.NumberField.NumberFieldMvpolyFinrank32
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly52
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation8

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.M

open MvPolynomial aux_sym_8266.E aux_sym_8266.G

noncomputable section

def auxDef_6824 : Prop := ∀ (k : Fin 3) (j : ℕ), (matrixDef_248 j).map (V ℚ k) = 0

def powerSeriesDef_14 : Prop := ∀ b : auxDef_8039 ℚ,
  derivationPowerSeriesCoeffDef (D ℚ) (powerSeriesDef_30 b) = PowerSeries.derivative (R := auxDef_8039 ℚ) (powerSeriesDef_30 b) ∧
    PowerSeries.derivative (R := auxDef_8039 ℚ) (powerSeriesDef_30 b) = powerSeriesDef_30 (D ℚ b)

def derivationMatrixDetDef_16 : Prop :=
  ∀ (aux_sym_10288 K : Type) [Field aux_sym_10288] [Field K] [Algebra aux_sym_10288 K] (aux_sym_4684 : Derivation aux_sym_10288 K K) (l l' : K)
    (n n' : Fin 3 → K), (aux_sym_3295 aux_sym_4684 l n).det ≠ 0 →
    (aux_sym_3295 aux_sym_4684 l n).det • aux_sym_1652 aux_sym_4684 l' (aux_sym_1652 aux_sym_4684 l' (aux_sym_1652 aux_sym_4684 l' n')) =
      (aux_sym_3295 aux_sym_4684 l' n').mulVec ((aux_sym_3295 aux_sym_4684 l n).adjugate.mulVec (aux_sym_1652 aux_sym_4684 l (aux_sym_1652 aux_sym_4684 l (aux_sym_1652 aux_sym_4684 l n)))) →
    (aux_sym_3295 aux_sym_4684 l' n' * (aux_sym_3295 aux_sym_4684 l n)⁻¹).map aux_sym_4684 =
      aux_sym_4684 l' • (aux_sym_10372 l' * (aux_sym_3295 aux_sym_4684 l' n' * (aux_sym_3295 aux_sym_4684 l n)⁻¹)) -
        aux_sym_4684 l • ((aux_sym_3295 aux_sym_4684 l' n' * (aux_sym_3295 aux_sym_4684 l n)⁻¹) * aux_sym_10372 l)

def derivationAevalDef_4 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (d : Derivation ℚ K K) (y : Fin 5 → K),
    aeval y (AuxNs261 ℤ) ≠ 0 → ∃! n : Fin 3 → K, aux_decl_582 d y n

def derivationMvpolyDef_10 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (aux_sym_9700 : Type) [Field aux_sym_9700] [CharZero aux_sym_9700]
    (η : Fin 10 → aux_sym_9700) (d : Derivation ℚ aux_sym_9700 aux_sym_9700) (i : Fin 10),
    1024 ≤ δ → auxDef_13735 x z δ ξ lam mu m → mvpolyAevalDef_89 z δ ξ m η → aux_sym_10153 z lam m η ≠ 0 →
    i.val < z → AuxNs1177 z η d i →
      (∀ n : Fin 3 → aux_sym_9700, aux_decl_582 d (auxDef_2285 lam η) n → ∀ k, n k ∈ aux_sym_2504 z δ lam m η 1) ∧
        ∀ n' : Fin 3 → aux_sym_9700, aux_decl_582 d (mvpolyAevalDef_71 lam η) n' → ∀ k, n' k ∈ aux_sym_2504 z δ lam m η 1

def aux_sym_9823 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), aux_sym_8606 y → aux_sym_8606 q → q 0 - y 0 ≠ 0 →
    ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
    1024 ≤ δ → 1 ≤ z → auxDef_13735 (auxDef_2825 y q) z δ ξ lam mu m →
    ∀ (aux_sym_9700 : Type) [Field aux_sym_9700] [CharZero aux_sym_9700] (η : Fin 10 → aux_sym_9700) (d : Fin 10 → Derivation ℚ aux_sym_9700 aux_sym_9700),
    mvpolyAevalDef_89 z δ ξ m η → aeval (auxDef_2285 lam η) (aux_sym_6612 ℤ) = 0 →
    (∀ i : Fin 10, i.val < z → AuxNs1177 z η (d i) i) →
    ∀ w : Fin 10, w.val + 1 = z → d w (auxDef_2285 lam η 0) ≠ 0 →
    (∀ i : Fin 10, i.val < z → aux_decl_582 (d i) (auxDef_2285 lam η) 0) →
      aux_sym_8266.Core.AuxNs3273 y (δ ^ 14)

def AuxNs693 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), aux_sym_8606 y → aux_sym_8606 q → q 0 - y 0 ≠ 0 →
    ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
    1024 ≤ δ → 1 ≤ z → auxDef_13735 (auxDef_2825 y q) z δ ξ lam mu m →
    ∀ (aux_sym_9700 : Type) [Field aux_sym_9700] [CharZero aux_sym_9700] (η : Fin 10 → aux_sym_9700) (d : Fin 10 → Derivation ℚ aux_sym_9700 aux_sym_9700),
    mvpolyAevalDef_89 z δ ξ m η → aeval (auxDef_2285 lam η) (aux_sym_6612 ℤ) = 0 ∧ aeval (mvpolyAevalDef_71 lam η) (aux_sym_6612 ℤ) = 0 →
    (∀ i : Fin 10, i.val < z → AuxNs1177 z η (d i) i) →
    ∀ w : Fin 10, w.val + 1 = z → d w (auxDef_2285 lam η 0) ≠ 0 →
    ∀ i : Fin 10, i.val < z → ∀ n n' : Fin 3 → aux_sym_9700,
    aux_decl_582 (d i) (auxDef_2285 lam η) n → aux_decl_582 (d i) (mvpolyAevalDef_71 lam η) n' → n ≠ 0 →
    ∀ (nu : AddValuation aux_sym_9700 (WithTop ℤ)) (π : aux_sym_9700), algHomDef_258 (κ := intermediateFieldDef_78 z η) (η w) nu π →
    0 < nu (mvpolyDef_114 lam η) →
      ∃ i' ∈ ({2, 3, 4} : Finset (Fin 5)),
        nu (aeval η (bind₁ lam (mvpolySumDef_5 (auxDef_7947 δ) i')) / ((auxDef_7947 δ).factorial : aux_sym_9700)) ≤
          (((auxDef_7947 δ : ℕ) : ℤ) : WithTop ℤ)

end

end aux_sym_8266.M
