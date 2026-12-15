import Proofs.CoreArithmetic.GModWittSubspaceNs122
import Proofs.MatrixLinear.ConstantTupleConstantSizeC
import Proofs.PolynomialRings.Arithmetic2PolynomialRings1122

namespace Arithmetic2.E
open WittSubspaceNs70
def auxiliaryConstant (m : ℕ) : ℕ := 2 ^ 2 ^ (100000 * m + 100000)
def constantM (D P : ℕ → ℕ) (k : ℕ) : ℕ := P (2 * k * D (20 * k ^ 4))
def constantC (F : ℕ → ℕ) (k : ℕ) : ℕ := (F (ConstantTuple.constantSizeC k) + 1) * ConstantTuple.constantSizeC k
def constantH (F : ℕ → ℕ) (k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (1000 * k ^ 8) + 1)) ^ 2
def derivativeConstant (D P : ℕ → ℕ) : ℕ → ℕ := constantH (constantC (constantM D P))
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

def IsPrimeExistsPred126 (T : WittSubspaceNs848) (J₀ Q : ℕ) : Prop :=
  ∀ J : ℝ, J₀ ≤ J → ∀ M : ℤ, M ≠ 0 → artinGaloisDef M ≤ T.k * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, CoprimeLogStruct T Q J q y e → ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ q * M ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
      ∀ y', (∀ v, IsPolynomialRingsEqPred136 q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) → T.IsPrimeLePred104 p N y' fun v l => artinGaloisDef (y v l) / J
def IsPolynomialRingsLePred104 (F : ℕ → ℕ) : Prop := ∀ T : WittSubspaceNs848, T.MatrixLinearNs126 → (∀ l, T.τ l ≤ 1) → IsPrimeExistsPred126 T (F T.k) (F T.k)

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

def IsPrimeZmodExistsPred6 (T : WittSubspaceNs848) (s : CoreArithmeticNs3364) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → artinGaloisDef M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, CoprimeLogStruct T Q J q y e → ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : MatrixLinearNs370.primeZmodDef_40 p) (ζ : SchemesCurvesNs758 W T.n) (σ : ℝ)
      (E : G.MatrixLinearNs1586 T.dep → MatrixLinearNs370.towerBound → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ MatrixLinearNs1650.PolynomialRingsNs34 ζ (σ ^ 2) ∧
      MatrixLinearNs370.MatrixLinearNs1134 (fun ω α => E α ω) ∧ m ≤ σ ∧ σ ^ 3 ≤ p ∧
      ∀ y', (∀ v, IsPolynomialRingsEqPred136 q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
        IsPolynomialRingsLePred6 T (fun x x' => ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y' x) (G.zmodDef_250 s ζ E σ y' x')) (fun v l => artinGaloisDef (y v l) / J) (1 / m)
def IsPolynomialRingsLePred122 (F : ℕ → ℕ) : Prop := ∀ (T : WittSubspaceNs848) (s : CoreArithmeticNs3364) (m : ℕ), T.MatrixLinearNs126 →
  (∀ l, T.τ l ≤ 1) → T.k ≤ m →
  s.A ≤ m → s.ε ≤ 1 → s.N ≤ 1 → 1 ≤ m * s.N → ∀ J : ℝ, F m ≤ J → IsPrimeZmodExistsPred6 T s m (F m) J
def IsPolynomialRingsEqPred398 : Prop := ∀ D P : ℕ → ℕ, PrimeCardZmodStruct D → IsPolynomialRingsLePred122 P → IsPolynomialRingsLePred104 (constantM D P)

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
def IsCardLePred8 (F : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → IsPrimeCoprimeSumExistsPred ι κ φ n s k (F k) (F k)
def IsComputableExistsPred150 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ IsCardLePred14 F
def IsPolynomialRingsEqPred498 : Prop := ∀ F : ℕ → ℕ, IsPolynomialRingsLePred104 F → IsCardLePred8 (constantC F)
def WittSubspaceNs908 : Prop := ∀ F : ℕ → ℕ, IsCardLePred8 F → IsCardLePred14 (constantH F)
def IsCoreArithmeticLePred302 : Prop := ∀ n A : ℕ, AbcStatement.ArtinGaloisNs1958 1 (1 / (n + 1)) A → AbcStatement.NaturalInequalityAt (1 / (n + 1)) (3 ^ A : ℕ)

theorem polynomial_rings_prop_lem_572 {D P : ℕ → ℕ} (hD : PrimeCardZmodStruct D) (hP : IsPolynomialRingsLePred122 P) (h₁ : IsPolynomialRingsEqPred398) (h₂ : IsPolynomialRingsEqPred498) (h₃ : WittSubspaceNs908) :
    IsCardLePred14 (derivativeConstant D P) := h₃ _ (h₂ _ (h₁ D P hD hP))

def IsComputableEqPred40 : Prop := ∀ (blockSize : ℕ → ℕ) (cF : ℕ → ℕ → ℕ), Computable blockSize → Computable₂ cF → IsCardLePred122 blockSize → IsFinrankLePred54 cF →
  MvpolyPolyPrimeStruct16 → ArtinGaloisNs760 → IsComputableExistsPred222 → IsComputableExistsPred150 → AbcStatement.IsComputableExistsPred148
def IsPolynomialRingsEqPred642 : Prop := AbcStatement.IsComputableExistsPred148 → AbcStatement.IsComputableExistsPred136
def IsComputableEqPred52 : Prop := Computable auxiliaryConstant ∧ ∀ D P : ℕ → ℕ, Computable D → Computable P → Computable (derivativeConstant D P)
theorem polynomial_rings_eq_lem_1182 (h : AbcStatement.IsComputableExistsPred148) : AbcStatement.IsComputableExistsPred154 :=
  let ⟨A, hA, h⟩ := h
  ⟨_, fun d => A d 0, hA.comp Computable.id (Computable.const 0), fun d => h d 0⟩

end Arithmetic2.E
