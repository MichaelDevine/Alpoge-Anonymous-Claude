import Proofs.CoreArithmetic.GModWittSubspaceNs122Part3
import Proofs.MatrixLinear.ConstantTupleAbs420Part2
import Proofs.PolynomialRings.Arithmetic2MvpolyPolyCard

namespace Arithmetic2.E
open WittSubspaceNs70
def constantM (D P : ℕ → ℕ) (k : ℕ) : ℕ := P (2 * k * D (20 * k ^ 4))

def constantH (F : ℕ → ℕ) (k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (1000 * k ^ 8) + 1)) ^ 2
end Arithmetic2.E

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E
open PlacedTensorLiouville PlacedTensorLiouville.Heights MvPolynomial WittSubspaceNs70
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs CoreArithmeticNs3364)

structure CoprimeLogStruct (T : WittSubspaceNs848) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ) : Prop where
  zero : y T.o = 0
  adm : ∀ v l, e v l * Real.log q ≤ (T.τ l - 1 / T.k) * J ∧ Q * (artinGaloisDef (y v l) - e v l * Real.log q) ≤ J
  small : ∀ v ∈ T.small, e v = 0
  wt : ∀ r ∈ T.rules, ∀ l, r.ω l = T.τ l ∨ r.ω l = 0 ∧ y r.z l = 0
  norm_lt_of_prime_lem : ∀ r ∈ T.rules, (∀ f ∈ r.pl, 0 < y r.z f.ϖ ∧ ¬ (q : ℤ) ∣ y r.z f.ϖ ∧
          2 * artinGaloisDef (y r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) * J) ∧
    r.pl.Pairwise fun f f' => IsCoprime (y r.z f.ϖ) (y r.z f'.ϖ)
def IsPolynomialRingsEqPred136 {α : Type} (q : ℕ) (m : ℤ) (y : α → ℤ) (e : α → ℕ) (y' : α → ℤ) : Prop :=
  ∀ l, (q : ℤ) ^ e l * y' l ≡ y l [ZMOD m]

def PrimeCardZmodStruct (F : ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ k → n ≤ k → ∃ s : CoreArithmeticNs3364, s.A ≤ F k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ F k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (ζ : SchemesCurvesNs758 W n) (σ : ℝ)
      (E : G.MatrixLinearNs1586 dep → MatrixLinearNs370.towerBound → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
      MatrixLinearNs1650.PolynomialRingsNs34 ζ (σ ^ 2) → MatrixLinearNs370.MatrixLinearNs1134 (fun ω α => E α ω) → F k ≤ σ → σ ^ 3 ≤ p →
      1 ≤ F k * G.zmodDef_352 s ζ E σ ∧ ∀ x x' : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V), x.CoreArithmeticNs186 (CoreArithmeticNs2806.ConvexMeasureSitesNs2 k) → x'.CoreArithmeticNs186 (CoreArithmeticNs2806.ConvexMeasureSitesNs2 k) →
        MatrixLinearNs1650.ConvexMeasureNs1770.absDef_456 x + MatrixLinearNs1650.ConvexMeasureNs1770.absDef_456 x' ≤ k →
        |ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y x) (G.zmodDef_250 s ζ E σ y x') - G.zmodDef_352 s ζ E σ * IsConvexMeasureLePred102 p dep (s.N * σ) y x x'| ≤
          1 / k * G.zmodDef_352 s ζ E σ
def IsComputableMonoExistsPred2 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ Monotone F ∧ PrimeCardZmodStruct F
def IsPolynomialRingsLePred6 (T : WittSubspaceNs848) (len : ArtinGaloisJoinNs (CoreArithmeticNs2806 T.ι T.V) → ArtinGaloisJoinNs (CoreArithmeticNs2806 T.ι T.V) → ℝ) (dp : T.V → T.ι → ℝ) (e : ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g * (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + e

def IsPrimeCoprimeSumExistsPred (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ artinGaloisDef (w j f) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f')) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (artinGaloisDef (w j f) / J)) →
    M ≠ 0 → artinGaloisDef M ≤ k * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ),
      (∀ l, e l * Real.log q ≤ τ l * J ∧ Q * (artinGaloisDef (y l) - e l * Real.log q) ≤ J) →
      (∀ i, ArtinGaloisNs60 k Q J (ρ i) ∧ aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) (ρ i) = 0) →
      (∀ j < s, ∀ f, y (pl j f) = w j f) →
      ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ q * M ∧ k < p ∧
        ∀ z, IsPolynomialRingsEqPred136 q ((p : ℤ) ^ n) y e z → ConstantTuple.IsMvpolyPolyPropPred30 n s k p z ρ (fun j f => X (pl j f)) g τ γ

end Arithmetic2.E
