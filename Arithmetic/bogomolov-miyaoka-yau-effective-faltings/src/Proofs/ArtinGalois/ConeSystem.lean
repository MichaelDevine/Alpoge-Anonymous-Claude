import Proofs.ArtinGalois.MatrixLinearNs110ProdEqPred16
import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758

noncomputable section

open MvPolynomial NumberField Module Arithmetic2.V.EffectiveForm

namespace Arithmetic2.MilnorWood.Cone

structure System where
  N : ℕ
  A : ℕ
  r : ℕ
  q : ℕ
  wt : Fin N → ℤ
  W : ℕ
  E : ℕ
  matrix_linear_eq_lem_10600 : Finset (Fin N)
  base : Fin r
  eqn : Fin q → MvPolynomial (Fin N) ℤ
  IsSubmoduleMatrixMatrixIffPred : Fin r → Fin q → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin A) ℤ
  δ : Fin r → Fin q → MvPolynomial (Fin N) ℤ

namespace System
variable (Q : System) {L : Type} [Field L]

def PolynomialRingsNs10 (s : ℕ) : Prop := 2 * Q.N + Q.A + Q.r + Q.q + Q.W + Q.E ≤ s ∧
  ∀ i, Bounded2 s (Q.eqn i) ∧ ∀ S, Bounded2 s (Q.IsSubmoduleMatrixMatrixIffPred S i) ∧ Bounded2 s (Q.δ S i)

def tensorLiouvilleDef_6 (μ : L) (x : Fin Q.N → L) (p : Fin Q.N) : L := μ ^ Q.wt p * x p

def pow (x : Fin Q.N → L) (p : Fin Q.N) : L := if 0 < Q.wt p then x p ^ (Q.W / (Q.wt p).toNat) else 0

def IsWittSubspacePropPred52 (x : Fin Q.N → L) : Prop := (∀ i, aeval x (Q.eqn i) = 0) ∧ ∃ l, aeval x (Q.δ Q.base l) ≠ 0

def CoreArithmeticNs3540 (x : Fin Q.N → L) (S : Fin Q.r) (b : Fin Q.N ⊕ Fin Q.A → L) : Prop := ∀ i, aeval (Sum.elim x b) (Q.IsSubmoduleMatrixMatrixIffPred S i) = 0

def forms (x : Fin Q.N → L) : Set (Fin Q.r × (Fin Q.N → L)) := {z | ∃ b, Q.CoreArithmeticNs3540 x z.1 (Sum.elim z.2 b)}

def CombinatoricsGraphNs2 (x : Fin Q.N → L) : Prop := ∀ (L' : Type) [Field L'] (ρ : L →+* L'), ∀ z ∈ Q.forms (ρ ∘ x),
  ∃ z' ∈ Q.forms x, z = (z'.1, ρ ∘ z'.2)

def CoreArithmeticNs3170 (x : Fin Q.N → L) (O : ValuationSubring L) : Prop :=
  ∃ z ∈ Q.forms x, (∀ p, z.2 p ∈ O) ∧ ∃ l, O.valuation (aeval z.2 (Q.δ z.1 l)) = 1

def Below (x : Fin Q.N → L) (O : ValuationSubring L) (a : L) : Prop :=
  ∀ z ∈ Q.forms x, ∃ p ∈ Q.matrix_linear_eq_lem_10600, O.valuation (a ^ Q.wt p) ≤ O.valuation (z.2 p)

def WittSubspaceWeightNs2 (x : Fin Q.N → L) (v : AbsoluteValue L ℝ) (a : L) : Prop :=
  a ≠ 0 ∧ ∃ z ∈ Q.forms x, ∀ p ∈ Q.matrix_linear_eq_lem_10600, v (z.2 p) ≤ v (a ^ Q.wt p)

structure CoreArithmeticNs134 : Prop where
  weights : 0 < Q.W ∧ (∀ p, Q.wt p ≠ 0 → Q.wt p ∣ Q.W) ∧ ∀ p ∈ Q.matrix_linear_eq_lem_10600, 0 < Q.wt p
  point : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L), Q.IsWittSubspacePropPred52 x → (Q.base, x) ∈ Q.forms x ∧
    (∀ p, Q.wt p ≤ 0 → x p = 0 ∨ Q.wt p = 0 ∧ x p = 1) ∧ (∀ z ∈ Q.forms x, ∃ p ∈ Q.matrix_linear_eq_lem_10600, z.2 p ≠ 0) ∧
      ∀ μ ≠ (0 : L), Q.IsWittSubspacePropPred52 (Q.tensorLiouvilleDef_6 μ x) ∧ ∀ z ∈ Q.forms x, (z.1, Q.tensorLiouvilleDef_6 μ z.2) ∈ Q.forms (Q.tensorLiouvilleDef_6 μ x)
  core_arithmetic_eq_lem_5498 : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L) S b, Q.IsWittSubspacePropPred52 x → Q.CoreArithmeticNs3540 x S b →
    ∀ v : Fin Q.N ⊕ Fin Q.A → L, (∀ i, ∑ l, v l * aeval (Sum.elim x b) (pderiv (Sum.inr l) (Q.IsSubmoduleMatrixMatrixIffPred S i)) = 0) → v = 0
  unit : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L) (O : ValuationSubring L), Q.IsWittSubspacePropPred52 x →
    O.valuation (Q.W : L) = 1 → ∀ z ∈ Q.forms x, (∀ p, z.2 p ∈ O) → (∃ l, O.valuation (aeval z.2 (Q.δ z.1 l)) = 1) →
      (∃ p ∈ Q.matrix_linear_eq_lem_10600, O.valuation (z.2 p) = 1) ∧
        ∀ η : L, O.valuation η = 1 → ∃ l, O.valuation (aeval (Q.tensorLiouvilleDef_6 η z.2) (Q.δ z.1 l)) = 1
  below : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L) (O : ValuationSubring L), Q.IsWittSubspacePropPred52 x →
    (∀ c : ℚ, (c : L) ∈ O) → Q.CoreArithmeticNs3170 x O → Q.Below x O 1

def artinGaloisDef_40 (c : ℕ) : ℕ := Q.W * ((Q.N + 1) ^ (c + 1) * (c + 1)).factorial

def WittSubspaceWeightsNs4 : Prop := ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (n c j k : ℕ) (x : Fin Q.N → K)
  (D : Basis (Fin n) K (Derivation ℚ K K)), 0 < n → Q.IsWittSubspacePropPred52 x → gen x = ⊤ → Q.CombinatoricsGraphNs2 (algebraMap K L ∘ x) →
  (Q.forms (algebraMap K L ∘ x)).encard ≤ c → ∃ f ≠ (0 : K), ∀ O : ValuationSubring L, (∀ a : ℚ, (a : L) ∈ O) →
    ∃ u : Fin n → K, (Q.CoreArithmeticNs3170 (algebraMap K L ∘ x) O → ∀ i, O.valuation (algebraMap K L (u i)) = 1) ∧
      ∀ a, Q.Below (algebraMap K L ∘ x) O a → ∀ B, 1 ≤ B → (∀ p, O.valuation (algebraMap K L (Q.pow x p)) ≤ B) → ∀ p,
        O.valuation (a ^ (j * Q.artinGaloisDef_40 c) * algebraMap K L (Q.pow x p ^ k * f)) ≤
          B ^ (n + 2) * O.valuation (algebraMap K L (matrixLinearDef_1496 D u)) ^ (j * Q.artinGaloisDef_40 c + k * Q.E + 1)

def AbsStruct18 {F : Type} [Field F] [NumberField F] (x : Fin Q.N → F) (S : Set (FinitePlace F)) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] [IsGalois F E], Q.CombinatoricsGraphNs2 (algebraMap F E ∘ x) →
    ∀ v ∉ MatrixLinearNs110.InjSurjStruct E S, v (Q.W : E) = 1 → ∃ μ ≠ (0 : F), ∃ z ∈ Q.forms (algebraMap F E ∘ Q.tensorLiouvilleDef_6 μ x),
      (∀ p, v (z.2 p) ≤ 1) ∧ (∃ l, v (aeval z.2 (Q.δ z.1 l)) = 1) ∧
        ∀ a ∈ IntermediateField.adjoin F (Set.range z.2), ∃ b : F, v a = v (algebraMap F E b)

def IsSchemesCurvesPropPred96 (r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r →
  ∀ (x : Fin Q.N → F) (S : Set (FinitePlace F)), Q.IsWittSubspacePropPred52 x → S.Finite → Q.AbsStruct18 x S →
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (a : InfinitePlace E → E) (b : FinitePlace E → E),
      (∀ v, Q.WittSubspaceWeightNs2 (algebraMap F E ∘ x) v.1 (a v)) ∧ (∀ v, Q.WittSubspaceWeightNs2 (algebraMap F E ∘ x) v.1 (b v)) ∧
      {v : FinitePlace E | v (b v) ≠ 1}.Finite ∧
      ∑ v : InfinitePlace E, v.mult * Real.log (v (a v)) + ∑ᶠ v : FinitePlace E, Real.log (v (b v)) ≤
        finrank F E * ((1 + ε) * (primeSum S + Real.log |(discr F : ℝ)|) + B)

end System

def IsArtinGaloisEqPred2244 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (Q : System), Q.PolynomialRingsNs10 g → Q.CoreArithmeticNs134 → Q.WittSubspaceWeightsNs4 → Q.IsSchemesCurvesPropPred96 g (1 / (g + 1)) (G g)

end Arithmetic2.MilnorWood.Cone
