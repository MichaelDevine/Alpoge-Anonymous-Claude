module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs10

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs3151.AuxNs4317

open aux_sym_4157 MvPolynomial Module

def mvpolyIdealAevalDef_4 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (R : ℕ) (T : Set (Fin (R + 1) → F)), T.Infinite →
    ∃ I : Ideal (MvPolynomial (Fin (R + 1)) ℚ), I.IsPrime ∧ {v ∈ T | ∀ G ∈ I, aeval v G = 0}.Infinite ∧
      ∀ G ∉ I, {v ∈ T | (∀ G' ∈ I, aeval v G' = 0) ∧ aeval v G = 0}.Finite

def mvpolyIdealAevalDef_13 : Prop :=
  ∀ (R : ℕ) (I : Ideal (MvPolynomial (Fin (R + 1)) ℚ)), I.IsPrime → X 0 - 1 ∈ I → (∀ i, X i ∉ I) →
    ∃ Q : AuxNs6245 R, ∀ G : MvPolynomial (Fin (R + 1)) ℚ, aeval Q.x G = 0 ↔ G ∈ I

def mvpolyAevalDef_9 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (R : ℕ) (T : Set (Fin (R + 1) → F)) (Q : AuxNs6245 R),
    (∀ G : MvPolynomial (Fin (R + 1)) ℚ, aeval Q.x G = 0 → ∀ v ∈ T, aeval v G = 0) →
    (∀ G : MvPolynomial (Fin (R + 1)) ℚ, aeval Q.x G ≠ 0 → {v ∈ T | aeval v G = 0}.Finite) →
      Q.AuxNs235 T

def auxDef_4590 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (R : ℕ) (T : Set (Fin (R + 1) → F)), T.Infinite →
    (∀ v ∈ T, v 0 = 1 ∧ ∀ i, v i ≠ 0) → ∃ T' ⊆ T, T'.Infinite ∧ ∃ Q : AuxNs6245 R, Q.AuxNs5088 T' ∧ Q.AuxNs235 T'

def auxDef_13460 : Prop := mvpolyIdealAevalDef_4 → mvpolyIdealAevalDef_13 → mvpolyAevalDef_9 → auxDef_4590

def AuxNs3759 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K], (⊤ : IntermediateField ℚ K).FG →
    ∃ (n : ℕ) (_ : Basis (Fin n) K (Derivation ℚ K K)), n = 0 → Algebra.IsAlgebraic ℚ K

def auxDef_9102 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (R : ℕ) (T : Set (Fin (R + 1) → F)) (Q : AuxNs6245 R), T.Infinite →
    Q.AuxNs235 T → ¬ Algebra.IsAlgebraic ℚ Q.K

def intermediateFieldDerivationDef_18 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (R n k : ℕ) (x : Fin (R + 1) → K) (aux_sym_1508 : Basis (Fin n) K (Derivation ℚ K K))
    (e : Fin k → Fin (R + 1)) (b : Fin k), IntermediateField.adjoin ℚ (Set.range x) = ⊤ → x (e b) = 1 →
    (∀ i, i ∉ Set.range e → IsAlgebraic ℚ (x i)) → ∃ I, aux_sym_3533 x aux_sym_1508 e I ≠ 0

def derivationMvpolyAevalDef_4 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (R : ℕ) (x : Fin (R + 1) → K) (d : Derivation ℚ K K)
    (G : MvPolynomial (Fin (R + 1)) ℚ), d (aeval x G) = ∑ i, d (x i) * aeval x (pderiv i G)

def derivationDef_103 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (d : Derivation ℚ K K) (a : K), IsAlgebraic ℚ a → d a = 0

def mvpolyAevalEvalDef_5 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (θ : F), Algebra.adjoin ℚ {θ} = ⊤ → ∀ (k : ℕ) (G : MvPolynomial (Fin k) F),
    ∃ G' : MvPolynomial (Fin (k + 2)) ℚ, ∀ z : Fin k → F,
      aeval (aux_sym_268 z θ) G' = eval z G ∧ ∀ l, aeval (aux_sym_268 z θ) (pderiv (auxDef_437 l) G') = eval z (pderiv l G)

end aux_sym_5167.AuxNs3151.AuxNs4317
