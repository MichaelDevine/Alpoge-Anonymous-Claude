import Proofs.CoreArithmetic.CoreArithmeticNs3914PrimeCoreArithmetic50
import Proofs.CoreArithmetic.CoreArithmeticNs2322ArtinGaloisNs1088
import Proofs.CoreArithmetic.CoreArithmeticNs3278MatrixLinearEq
import Proofs.WittSubspace.AllDegreesFormMatrixZmodStruct10

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville PlacedTensorLiouville.Heights NumberField Arithmetic2.E Arithmetic2.E.CoreArithmeticNs2322
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs CoreArithmeticNs3364)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

section Values
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} (ξ : MatrixZmodStruct10 W n) (Z : A → towerBound → ZMod (p ^ n)) (w : G.MatrixLinearNs1586 dep → A → WittSubspaceNs46 p) (σ : ℝ)
def matrixDef_172 (x : G.CoreArithmeticModNs dep (ι → WittSubspaceNs46 p)) : W.M.Sub Unit :=
  (ξ Z (Matrix.of (G.matrix_linear_exists_lem dep x.y w)) (G.wt dep x.s x.t)).step (x.β * σ)
def wittSubspaceDef_966 (s : CoreArithmeticNs3364) {V : Type} (y : V → ι → WittSubspaceNs46 p) (x : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) : W.M.Sub Unit :=
  (x.polynomial_rings_eq_lem_4 fun a => G.CoreArithmeticNs3364.S dep s (G.absDef_576 y a)).eval (matrixDef_172 ξ Z w σ)
def wittSubspaceDef_712 (s : CoreArithmeticNs3364) : ℝ :=
  ConvexMeasureNs2062.rel ((G.CoreArithmeticNs3364.M dep s (V := ι → WittSubspaceNs46 p)).eval (matrixDef_172 ξ Z w σ))
    ((G.CoreArithmeticNs3364.CoreArithmeticNs16 dep s (V := ι → WittSubspaceNs46 p)).eval (matrixDef_172 ξ Z w σ))
end Values

def PrimeCardZmodStruct2 (D : ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ k → n ≤ k → ∃ s : CoreArithmeticNs3364, s.A ≤ D k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ D k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (ζ : SchemesCurvesNs758 W n) (ξ : MatrixZmodStruct10 W n) (σ : ℝ) (l : ℝ≥0)
      {A : Type} [Fintype A] [DecidableEq A] (Z : A → towerBound → ZMod (p ^ n)) (w : G.MatrixLinearNs1586 dep → A → WittSubspaceNs46 p) {V : Type}
      (y : V → ι → WittSubspaceNs46 p), WittSubspaceNs702 ζ ξ (σ ^ 2) l → MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame (Matrix.of w) → D k ≤ σ →
      σ ^ 3 ≤ p → 1 ≤ D k * wittSubspaceDef_712 ξ Z w σ s ∧ ∀ x x' : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V), x.CoreArithmeticNs186 (CoreArithmeticNs2806.ConvexMeasureSitesNs2 k) → x'.CoreArithmeticNs186 (CoreArithmeticNs2806.ConvexMeasureSitesNs2 k) →
        absDef_456 x + absDef_456 x' ≤ k →
        |ConvexMeasureNs2062.rel (wittSubspaceDef_966 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
            (wittSubspaceDef_966 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
          wittSubspaceDef_712 ξ Z w σ s * finrankDef_26 p dep (s.N * σ) y x x'| ≤ 1 / k * wittSubspaceDef_712 ξ Z w σ s

def IsPrimeExistsPred130 (F : Type) [Field F] [NumberField F] (T : WittSubspaceNs848) (s : CoreArithmeticNs3364) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : 𝓞 F, M ≠ 0 → logNorm M ≤ m * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, LogStruct30 T Q J q M y e →
    ∃ L : CoreArithmeticNs940 T s m (fun v l => logNorm (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
      ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : MatrixLinearNs370.primeZmodDef_40 p) (ζ : SchemesCurvesNs758 W T.n) (ξ : MatrixZmodStruct10 W T.n) (σ : ℝ)
        (l : ℝ≥0) (τ : 𝓞 F →+* WittSubspaceNs46 p) (A : Type) (_ : Fintype A) (_ : DecidableEq A) (Z : A → towerBound → ZMod (p ^ T.n))
        (w : G.MatrixLinearNs1586 T.dep → A → WittSubspaceNs46 p), p ≠ q ∧ IsUnit (τ M) ∧ WittSubspaceNs702 ζ ξ (σ ^ 2) l ∧ MatrixLinearNs1134 (fun ω α => Z α ω) ∧
        IsFrame (Matrix.of w) ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
        ∀ y' : T.V → T.ι → WittSubspaceNs46 p, (∀ v l, (q : WittSubspaceNs46 p) ^ e v l * y' v l = τ (y v l)) →
          ∀ x ∈ IsCombinatoricsGraphIffPred16 T s, |ConvexMeasureNs2062.val (x.eval L.val) -
            ConvexMeasureNs2062.val ((x.map (G.CoreArithmeticModNs.map fun v : ArtinGaloisNs1088 T => y' v.1)).eval (matrixDef_172 ξ Z w σ))| ≤
              absDef_456 x * (1 / (1200 * (m : ℝ) ^ 6))

def WittSubspaceStruct92 (P : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : WittSubspaceNs848) (s : CoreArithmeticNs3364) (m : ℕ) (J : ℝ), MatrixLinearNs104 T s m → IsWittSubspaceLePred48 T →
    artinGaloisDef_10 (P m) F ≤ J → IsPrimeExistsPred130 F T s m (P m) J

def IsCoreArithmeticEqPred2650 : Prop := ∀ D P : ℕ → ℕ, PrimeCardZmodStruct2 D → WittSubspaceStruct92 P → WittSubspaceStruct128 (constantM D P)

open Classical in
def IsPrimeExistsPred208 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), 0 < n → 0 < η → η < 1 / 4 →
    (∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) → (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → MatrixLinearNs370.polynomial_rings_prop_lem_12 η l ≤ MatrixLinearNs370.lo η l') → 7 ≤ p →
    ∃ 𝒥 : MatrixLinearNs370.ConvexMeasureNs280 W n η Λ, (𝒥.IsCardZmodLePred ∧ IsZmodExistsPred12 𝒥) ∧ ∀ l : Λ, ∃ S : MatrixLinearNs370.ConvexMeasureIncNs W n l η,
      E.CoreArithmeticNs4020.IsCoreArithmeticExistsPred474 S ∧ ∀ (j : Fin n) E, MatrixLinearNs1134 E →
        𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.convexMeasureDef_4 (S.T.G (j + 1) E)

def IsLogCardExistsPred12 : Prop :=
  ∀ {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n → 10 ^ 6 * ((coreArithmeticDef_1512 2000 n : ℝ) + 1) ^ 3 ≤ t →
    t ^ (E.CoreArithmeticNs3914.coreArithmeticDef_50 n * 530) ≤ J → 5 * (2 * Real.log J + 4) ^ n ≤ √t →
    (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) → 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 →
    ∃ S : ConvexMeasureNs412 d n, CombinatoricsGraphNs S (E.CoreArithmeticNs3914.coreArithmeticDef_50 n) J t ∧ ContainsSpecialLinear n (E.CoreArithmeticNs3914.coreArithmeticDef_50 n) (E.CoreArithmeticNs3914.coreArithmeticDef_50 n * 530) S.c₀ J t ∧
      S.sizes = 𝔖 ∧ S.c₀ = 2000 ∧
      ∃ ξ : ∀ P : Nat.Primes, MatrixZmodStruct10 (p := P) (A.res P) n, ∀ P ∈ S.W, WittSubspaceNs702 (S.ζ' P) (ξ P) S.κ' S.lam

def IsWittSubspaceEqPred34 : Prop := IsPrimeExistsPred208 → IsLogCardExistsPred12

end Arithmetic2.AllDegreesForm
