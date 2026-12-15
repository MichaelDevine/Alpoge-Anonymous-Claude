import Proofs.ArtinGalois.ConeSystem
import Proofs.PolynomialRings.ConeCoreArithmeticNs2252

noncomputable section

namespace Arithmetic2.MilnorWood.Cone
open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs966

structure ConvexMeasureNs108 {n : ℕ} (X : CoreArithmeticNs2252 n) : Type 1 where
  Ω : Type
  [field : Field Ω]
  [charZero : CharZero Ω]
  [algebra : Algebra X.K Ω]
  u : Ω
  D : Fin (n + 1) → Derivation ℚ Ω Ω
  free : Transcendental X.K u
  top : IntermediateField.adjoin X.K {u} = ⊤
  euler : D 0 u = u ∧ ∀ a, D 0 (algebraMap X.K Ω a) = 0
  extend : ∀ j : Fin n, D j.succ u = 0 ∧ ∀ a, D j.succ (algebraMap X.K Ω a) = algebraMap X.K Ω (X.D j a)

attribute [instance] ConvexMeasureNs108.field ConvexMeasureNs108.charZero ConvexMeasureNs108.algebra

def ArtinGaloisNs1820 (K : Type) {Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (O : ValuationSubring Ω) (w : Ω) : Prop :=
  O.valuation w = 1 ∧ ∀ (P : Polynomial K) (i : ℕ),
    O.valuation (algebraMap K Ω (P.coeff i)) ≤ O.valuation (Polynomial.aeval w P)

def System.IsMvpolyPolyPropPred (Q : System) {n : ℕ} (X : CoreArithmeticNs2252 n) (c : ℕ) (x : Fin Q.N → X.K) : Prop := Q.IsWittSubspacePropPred52 x ∧ Q.CombinatoricsGraphNs2 x ∧
  (Q.forms x).encard ≤ c ∧ (∃ p₀, 0 < Q.wt p₀ ∧ x p₀ = 1) ∧ ∀ l, ∃ p, Q.pow x p = X.τ l

def System.cone_2 (Q : System) {n : ℕ} {X : CoreArithmeticNs2252 n} (R : ConvexMeasureNs108 X) (x : Fin Q.N → X.K) : Fin Q.N → R.Ω :=
  Q.tensorLiouvilleDef_6 R.u (algebraMap X.K R.Ω ∘ x)

def IsArtinGaloisEqPred1980 : Prop := ∀ (n : ℕ) (X : CoreArithmeticNs2252 n), Nonempty (ConvexMeasureNs108 X)

def ArtinGaloisNs2006 : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (w : Ω) (O : ValuationSubring K),
  Transcendental K w → ∃ O' : ValuationSubring Ω, O'.comap (algebraMap K Ω) = O ∧ ArtinGaloisNs1820 K O' w

def ArtinGaloisNs3092 : Prop := ∀ (n : ℕ) (X : CoreArithmeticNs2252 n) (O : ValuationSubring X.K), IsDivisorial n O →
  ∃ π ≠ (0 : X.K), O.valuation π < 1 ∧ ∀ x, O.valuation x < 1 → x / π ∈ O

def IsValExistsPred88 : Prop := ∀ (n : ℕ) (X : CoreArithmeticNs2252 n) (O : ValuationSubring X.K), IsDivisorial n O →
  (∃ (E : Fin n → Derivation ℚ X.K X.K) (u : Fin n → X.K), matrixLinearDef_1496 E u = 1 ∧ ∀ j x, E j x / x ∈ O) ∧
  ∃ (E : Fin n → Derivation ℚ X.K X.K) (u : Fin n → X.K), matrixLinearDef_1496 E u = 1 ∧ (∀ i, O.valuation (u i) = 1) ∧
    ∀ j, ∀ x ∈ O, E j x ∈ O

def IsWittSubspacePropPred8 : Prop := ∀ (n : ℕ) (X Y : CoreArithmeticNs2252 n) (ι : Y.K →+* X.K) (R : ConvexMeasureNs108 X) (a : X.K) (O : ValuationSubring R.Ω),
  ι ∘ Y.τ = X.τ → a ≠ 0 → ArtinGaloisNs1820 X.K O (R.u * algebraMap X.K R.Ω a) →
  IsDivisorial n (O.comap ((algebraMap X.K R.Ω).comp ι)) → ∃ u u' : Fin n → Y.K,
    (∀ i, O.valuation (algebraMap X.K R.Ω (ι (u' i))) = 1) ∧ ∀ ξ : Fin (n + 1) → R.Ω,
      (∀ i, ξ i ∈ Subfield.closure (insert (R.u * algebraMap X.K R.Ω a) (Set.range (algebraMap X.K R.Ω ∘ ι)))) →
      O.valuation (matrixLinearDef_1496 R.D ξ) ≤ O.valuation (algebraMap X.K R.Ω (ι (matrixLinearDef_1496 Y.D u))) ∧
        ((∀ i, O.valuation (ξ i) = 1) →
          O.valuation (matrixLinearDef_1496 R.D ξ) ≤ O.valuation (algebraMap X.K R.Ω (ι (matrixLinearDef_1496 Y.D u'))))

def IsValMemPred : Prop := ∀ (n : ℕ) (X : CoreArithmeticNs2252 n) (R : ConvexMeasureNs108 X) (O : ValuationSubring R.Ω) (ξ : Fin (n + 1) → R.Ω),
  (∀ a, algebraMap X.K R.Ω a ∈ O) → (O.valuation R.u = 1 → ∀ i, O.valuation (ξ i) = 1) → matrixLinearDef_1496 R.D ξ ∈ O

def PolyCoeffNatDegStruct : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (u : Ω), Transcendental K u →
  (∀ (K₀ : Subfield K) (P : Polynomial K), Polynomial.aeval u P ∈ Subfield.closure (insert u (algebraMap K Ω '' K₀)) →
    ∀ i, P.coeff i ∈ K₀) ∧
  (IntermediateField.adjoin K {u} = ⊤ → ∀ (f : Ω) (e : ℕ), (∀ O : ValuationSubring Ω, (∀ a, algebraMap K Ω a ∈ O) →
    (u ∈ O → f ∈ O) ∧ (u ∉ O → f / u ^ e ∈ O)) → ∃ P : Polynomial K, P.natDegree ≤ e ∧ Polynomial.aeval u P = f)

def PolynomialRingsStruct76 : Prop := ∀ (Q : System) (K L : Type) [Field K] [CharZero K] [Field L] (ρ : K →+* L) (x : Fin Q.N → K)
  (μ : L), Q.CoreArithmeticNs134 → Q.IsWittSubspacePropPred52 x → μ ≠ 0 → Q.IsWittSubspacePropPred52 (Q.tensorLiouvilleDef_6 μ (ρ ∘ x)) ∧
    (∀ p, Q.pow (Q.tensorLiouvilleDef_6 μ (ρ ∘ x)) p = μ ^ Q.W * ρ (Q.pow x p)) ∧ (Q.CombinatoricsGraphNs2 x → Q.CombinatoricsGraphNs2 (Q.tensorLiouvilleDef_6 μ (ρ ∘ x)) ∧
      Q.forms (Q.tensorLiouvilleDef_6 μ (ρ ∘ x)) = (fun z => (z.1, Q.tensorLiouvilleDef_6 μ (ρ ∘ z.2))) '' Q.forms x ∧
      ∀ (O : ValuationSubring L) (a : K), Q.Below x (O.comap ρ) a → Q.Below (Q.tensorLiouvilleDef_6 μ (ρ ∘ x)) O (μ * ρ a))

def IsValExistsPred96 : Prop := ∀ (Q : System) (n c j k : ℕ) (X : CoreArithmeticNs2252 n) (R : ConvexMeasureNs108 X) (x : Fin Q.N → X.K), Q.CoreArithmeticNs134 → Q.WittSubspaceWeightsNs4 →
  Q.IsMvpolyPolyPropPred X c x → ∃ f ∈ gen (Q.cone_2 R x), f ≠ 0 ∧ ∀ O : ValuationSubring R.Ω, (∀ a : ℚ, (a : R.Ω) ∈ O) →
    ∃ ξ : Fin (n + 1) → R.Ω, (∀ i, ξ i ∈ gen (Q.cone_2 R x)) ∧ (Q.CoreArithmeticNs3170 (Q.cone_2 R x) O → ∀ i, O.valuation (ξ i) = 1) ∧
      ∀ a, Q.Below (Q.cone_2 R x) O a → ∀ B, 1 ≤ B → (∀ p, O.valuation (Q.pow (Q.cone_2 R x) p) ≤ B) → ∀ p,
        O.valuation (a ^ (j * Q.artinGaloisDef_40 c) * (Q.pow (Q.cone_2 R x) p ^ k * f)) ≤
          B ^ (n + 3) * O.valuation (matrixLinearDef_1496 R.D ξ) ^ (j * Q.artinGaloisDef_40 c + k * Q.E + 1)

def System.IsArtinGaloisPropPred8 (Q : System) {n : ℕ} {X Y : CoreArithmeticNs2252 n} (ι : Y.K →+* X.K) (x : Fin Q.N → X.K) (a : X.K)
    (z : Fin Q.r × (Fin Q.N → X.K)) (l : Fin Q.q) (x' z' : Fin Q.N → Y.K) : Prop := ι ∘ Y.τ = X.τ ∧ a ≠ 0 ∧
  z ∈ Q.forms x ∧ ι ∘ x' = Q.tensorLiouvilleDef_6 a⁻¹ x ∧ ι ∘ z' = Q.tensorLiouvilleDef_6 a⁻¹ z.2 ∧ aeval z' (Q.δ z.1 l) ≠ 0

def IsArtinGaloisExistsPred208 : Prop := ∀ (Q : System) (n c j : ℕ) (X : CoreArithmeticNs2252 n) (x : Fin Q.N → X.K), Q.CoreArithmeticNs134 → Q.WittSubspaceWeightsNs4 → Q.IsMvpolyPolyPropPred X c x →
  ∃ (i : ℕ) (F : X.K), i ≤ (n + 3) * Q.W ∧ F ≠ 0 ∧ (∀ a ≠ (0 : X.K), F ∈ gen (Q.tensorLiouvilleDef_6 a⁻¹ x)) ∧ ∀ p p',
    (∀ O, ∀ a ≠ (0 : X.K), IsDivisorial n O → Q.Below x O a → ∃ u, X.Le O ((j * Q.artinGaloisDef_40 c + (n + 5) * Q.E + 1) * Q.W)
      (Q.pow x p * Q.pow x p' * a ^ ((j * Q.artinGaloisDef_40 c + i) * Q.W) * F) u) ∧
    ∀ (Y : CoreArithmeticNs2252 n) (ι : Y.K →+* X.K) a z l x' z' b, Q.IsArtinGaloisPropPred8 ι x a z l x' z' →
      ι b = Q.pow x p * Q.pow x p' * a ^ ((j * Q.artinGaloisDef_40 c + i) * Q.W) * F →
        Y.IsValExistsPred52 (Fin.cons (aeval z' (Q.δ z.1 l))⁻¹ z') ((j * Q.artinGaloisDef_40 c + (n + 5) * Q.E + 1) * Q.W) b

def IsArtinGaloisEqPred826 : Prop := MatrixLinearNs2526.PolynomialRingsStruct130 → MatrixLinearNs2526.PolynomialRingsStruct226 → IsArtinGaloisEqPred1980
def IsArtinGaloisEqPred396 : Prop := PolynomialRingsStruct372 → MatrixLinearNs2526.PolynomialRingsStruct130 → ArtinGaloisNs3092 → IsValExistsPred88
def IsArtinGaloisEqPred1472 : Prop := IsPolynomialRingsIffPred32 → IsValExistsPred88 → IsWittSubspacePropPred8
def IsArtinGaloisEqPred378 : Prop := MatrixLinearNs2526.PolynomialRingsStruct130 → MatrixLinearNs2526.PolynomialRingsStruct226 → PolynomialRingsStruct76 → IsValExistsPred96
def IsArtinGaloisEqPred918 : Prop := IsPolynomialRingsIffPred32 → IsArtinGaloisEqPred1980 → ArtinGaloisNs2006 → IsWittSubspacePropPred8 → IsValMemPred → PolyCoeffNatDegStruct → PolynomialRingsStruct76 → IsValExistsPred96 →
  IsArtinGaloisExistsPred208

end Arithmetic2.MilnorWood.Cone
