module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation24
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation15

@[expose] public section

namespace AuxNs3019.AuxNs1621

open aux_sym_4157 MvPolynomial Module

def derivationMvpolyAlgHomDef_2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (ψ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] K),
    mvpolyIdealRingHomDef_39 ⊥ ψ → ∃ aux_sym_1508 : Basis (Fin 2) K (Derivation ℚ K K),
      ∀ a b, aux_sym_1508 a (ψ (X b)) = if a = b then 1 else 0

def auxDef_9648 : Prop :=
  derivationAlgHomDef_10 → intermediateFieldDerivationDef_5 → intermediateFieldMvpolyIdealDef_4 →
    derivationMvpolyAlgHomDef_2

def sumProdDef_13 : Prop :=
  ∀ (Q : Pair) (q : ℕ) (l : Fin q → Fin (Q.M + 1) → ℤ),
    (∀ j, Q.g j = ∏ i, ∑ k, C (l i k) * X k) → (∀ i, ∑ k, (l i k : Q.K) * Q.x k ≠ 0) →
    ∀ u : Fin Q.n → Fin q × Fin q, Q.prodDef_20 1 0 (Q.aux_sym_10671 fun a =>
      (∑ k, (l (u a).1 k : Q.K) * Q.x k) / ∑ k, (l (u a).2 k : Q.K) * Q.x k)

def auxDef_1700 : Prop :=
  ∀ (Q : Pair) (q : ℕ) (l : Fin q → Fin (Q.M + 1) → ℤ) (y : Fin (Q.M + 1) → ℤ),
    (∀ j, Q.g j = ∏ i, ∑ k, C (l i k) * X k) → Nonempty (Fin Q.r) → y 0 ≠ 0 →
    Finset.univ.gcd y = 1 → (∀ i, ∑ k, l i k * y k ≠ 0) →
    Q.logSumDef_13 (fun k => (y k : ℚ) / y 0) ≤ Real.log (aux_sym_9553 (∏ i, ∑ k, l i k * y k).natAbs)

def derivationMatrixDetDef_21 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (s t : K) (aux_sym_1508 : Basis (Fin 2) K (Derivation ℚ K K)),
    (∀ a, aux_sym_1508 a s = if a = 0 then 1 else 0) → (∀ a, aux_sym_1508 a t = if a = 1 then 1 else 0) →
    ∀ a b c : Fin 3 → ℤ, (a 0 + a 1 * s + a 2 * t : K) ≠ 0 → (b 0 + b 1 * s + b 2 * t : K) ≠ 0 →
      (c 0 + c 1 * s + c 2 * t : K) ≠ 0 →
      matrixDef_211 aux_sym_1508 ![(b 0 + b 1 * s + b 2 * t : K) / (a 0 + a 1 * s + a 2 * t),
          (c 0 + c 1 * s + c 2 * t : K) / (a 0 + a 1 * s + a 2 * t)] id =
        ((Matrix.of ![a, b, c]).det : K) /
          ((a 0 + a 1 * s + a 2 * t) * (b 0 + b 1 * s + b 2 * t) * (c 0 + c 1 * s + c 2 * t))

def mvpolyEvalDef : Prop :=
  ∀ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 → ∃ (H : MvPolynomial (Fin 3) ℤ) (e : ℕ), H ≠ 0 ∧
    H.IsHomogeneous e ∧ ∀ x : Fin 3 → ℤ, x 0 ≠ 0 → eval x H ≠ 0 →
      eval ![(x 1 : ℚ) / x 0, (x 2 : ℚ) / x 0] G ≠ 0

def auxDef_6178 : Prop :=
  mvpolyIdealAlgHomDef_5 → intermediateFieldMvpolyIdealDef_4 → mvpolyIdealAlgHomDef_17 → derivationMvpolyAlgHomDef_2 →
    sumProdDef_13 → auxDef_1700 → derivationMatrixDetDef_21 → mvpolyEvalDef →
    AuxNs4048.logFinsetDef_5 → AuxNs4048.auxDef_11787

end AuxNs3019.AuxNs1621
