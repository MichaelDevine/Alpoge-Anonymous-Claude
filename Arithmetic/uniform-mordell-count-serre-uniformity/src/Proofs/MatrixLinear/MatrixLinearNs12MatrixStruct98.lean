module
public import Proofs.WittSubspace.MatrixLinearNs768MatrixLinearNs82

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs12
open AbcStatement Module Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58
open Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12 (norm_iff_lem WittSubspaceNs188)
open Fintype (card)
variable (G : ℕ → ℕ)

def MatrixStruct98 : Prop := ∀ (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
  (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F), 0 < combinatorics_graph_le_lem_16 w A →
    ∃ (P : Matrix κ κ F) (Q : Matrix κ μ F) (R : Matrix μ μ F) (c : Matrix μ ι F),
      (∀ α a, w ((Matrix.of A * Matrix.fromBlocks P Q 0 R) α a) ≤ 1) ∧
      (∀ b α, w (c b α) ≤ matrixLinearDef_886 w (G (card ι + card κ + card μ))) ∧
      c * (Matrix.of A * Matrix.fromBlocks P Q 0 R) = Matrix.fromCols 0 1 ∧
      1 ≤ combinatorics_graph_le_lem_16 w (fun α => A α ∘ .inl) * w P.det ∧ 1 ≤ combinatorics_graph_le_lem_16 w A * (w P.det * w R.det)

def IsMatrixDetSumEqZeroPred : Prop := ∀ (ι κ μ τ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype τ] [DecidableEq κ]
  [DecidableEq μ] (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F) (c : μ → τ → F)
    (l : τ → ι), 0 < combinatorics_graph_le_lem_16 w A → (∀ b t, w (c b t) ≤ 1) → (∀ b a, ∑ t, c b t * A (l t) (.inl a) = 0) →
    w (Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a)).det * combinatorics_graph_le_lem_16 w (fun α => A α ∘ .inl) ≤
      matrixLinearDef_886 w (G (card ι + card κ + card μ + card τ)) * combinatorics_graph_le_lem_16 w A

def IsMatrixDetSumEqZeroPred2 : Prop := ∀ (ι κ μ τ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype τ] [DecidableEq κ]
  [DecidableEq μ] (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F) (c : τ → F)
    (l r : τ → ι), 0 < combinatorics_graph_le_lem_16 w A → (∀ t, w (c t) ≤ 1) →
    (∀ a x, ∑ t, c t * A (l t) (.inl a) * A (r t) x = 0 ∧ ∑ t, c t * A (l t) x * A (r t) (.inl a) = 0) →
    w (Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b)).det * combinatorics_graph_le_lem_16 w (fun α => A α ∘ .inl) ^ 2 ≤
      matrixLinearDef_886 w (G (card ι + card κ + card μ + card τ)) * combinatorics_graph_le_lem_16 w A ^ 2

def IsSumLePred44 : Prop := ∀ (ι ι' κ κ' μ : Type) [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]
  [DecidableEq κ] [DecidableEq κ'] [DecidableEq μ] (F : Type) [Field F] (w : AbsoluteValue F ℝ)
    (A : ι → κ ⊕ μ → F) (A' : ι' → κ' ⊕ μ → F) (j : ι → ι') (m : κ → κ' → F), 0 < combinatorics_graph_le_lem_16 w A → 0 < combinatorics_graph_le_lem_16 w A' →
    (∀ α a', A' (j α) (.inl a') = ∑ a, A α (.inl a) * m a a') → (∀ α b, A' (j α) (.inr b) = A α (.inr b)) →
    combinatorics_graph_le_lem_16 w A * combinatorics_graph_le_lem_16 w (fun α => A' α ∘ .inl) ≤
      matrixLinearDef_886 w (G (card ι + card ι' + card κ + card κ' + card μ)) * (combinatorics_graph_le_lem_16 w A' * combinatorics_graph_le_lem_16 w fun α => A α ∘ .inl)

def CoreArithmeticNs2636 : Prop := ∀ (a a' : Option Nat.Primes → ℝ) (Λ N : ℝ) (n : ℕ) (y : ℚ), y ≠ 0 →
  (Function.support fun w => Real.log (a w)).Finite → (Function.support fun w => Real.log (a' w)).Finite →
  (∀ w, 0 < a w ∧ 0 < a' w ∧ padicNormAbsPrimeDef w y * a w ≤ matrixLinearDef_886 (norm_iff_lem w) N * bound Λ w ^ n * a' w) →
    ∑ᶠ w, Real.log (a w) ≤ ∑ᶠ w, Real.log (a' w) + n * Λ + N

def IsSumExistsPred128 : Prop := ∀ (X : ComplexAnalyticNs64) (g : ℕ) (κ : Type) [Fintype κ] (v : κ → Derivation ℚ X.K X.K), X.PolynomialRingsNs10 g →
  X.MatrixLinearNs220 g v → card κ ≤ X.s ∧ (∀ a f, AlgOfSize g X.y f → AlgOfSize (G g) X.y (v a f)) ∧
    (∀ c : κ → X.K, (∀ i, AlgOfSize g X.y ((∑ a, c a • v a) (X.T i))) → ∀ a, AlgOfSize (G g) X.y (c a)) ∧
    ∀ (μ : Type) (A : μ → Fin X.s → X.K), (∀ m i, AlgOfSize g X.y (A m i)) → (∀ m a, ∑ i, A m i * v a (X.T i) = 0) →
      ∃ (n : ℕ) (u : Fin n → Derivation ℚ X.K X.K), X.MatrixLinearNs220 (G g) (Sum.elim v u) ∧ ∀ d : Derivation ℚ X.K X.K,
        d ∈ Submodule.span X.K (Set.range (Sum.elim v u)) ↔ (∀ x ∈ X.κ, d x = 0) ∧ ∀ m, ∑ i, A m i * d (X.T i) = 0

def IsPrimeExistsPred50 : Prop := ∀ (X : ComplexAnalyticNs64) (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) (κ : Type) [Fintype κ]
  [DecidableEq κ] (v : κ → Derivation ℚ X.K X.K) (J : ℝ), X.SchemesCurvesNs180 g (G g) J → X.CombinatoricsGraphNs372 g Φ → X.MatrixLinearNs220 g v →
    (∀ w, 0 < X.IsMatrixDetPrimeMemPred E Φ v w ∧ (∃ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.MatrixLinearNs2364 E w (f k)) ∧ abelianHeightsDef_608 v f ≠ 0 ∧
        X.IsMatrixDetPrimeMemPred E Φ v w = padicNormAbsPrimeDef w (X.z.val (abelianHeightsDef_608 v f))) ∧
      ∀ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.MatrixLinearNs2364 E w (f k)) → padicNormAbsPrimeDef w (X.z.val (abelianHeightsDef_608 v f)) ≤ X.IsMatrixDetPrimeMemPred E Φ v w) ∧
    (Function.support fun w => Real.log (X.IsMatrixDetPrimeMemPred E Φ v w)).Finite ∧ |X.convex_measure_eq_lem_7024 E Φ v| ≤ G g * J ∧
    ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (v' : κ' → Derivation ℚ X.K X.K), X.MatrixLinearNs220 g v' →
      Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) → X.convex_measure_eq_lem_7024 E Φ v' = X.convex_measure_eq_lem_7024 E Φ v

def IsMatrixLinearPropPred90 {X X' : ComplexAnalyticNs64} (ε : ComplexAnalyticNs64.ArtinGaloisDefsNs X X') {r r' : ℕ} (v : Fin r → Derivation ℚ X.K X.K)
    (v' : Fin r' → Derivation ℚ X'.K X'.K) : Prop := ∀ u, u ∈ Submodule.span X'.K (Set.range v') ↔
  (∀ x ∈ X'.κ, u x = 0) ∧ ∃ c : Fin r → X'.K, ∀ x, u (ε.j x) = ∑ a, c a * ε.j (v a x)

def ArtinGaloisNs430 : Prop := ∀ (X X' : ComplexAnalyticNs64) (ε : ComplexAnalyticNs64.ArtinGaloisDefsNs X X') (r g : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.MatrixLinearNs220 g v → ∃ (r' : ℕ) (v' : Fin r' → Derivation ℚ X'.K X'.K), X'.MatrixLinearNs220 (g + 1) v' ∧ IsMatrixLinearPropPred90 ε v v' ∧
    (∀ c : Fin r → X'.K, ∃ u ∈ Submodule.span X'.K (Set.range v'), ∀ x, u (ε.j x) = ∑ a, c a * ε.j (v a x)) ∧
    (X.IsSubmoduleMemPred18 g v → IsSubmoduleMemPred (Submodule.span X'.K (Set.range v')))

def IsPrimeLePred118 : Prop := ∀ (X X' : ComplexAnalyticNs64) (ε : ComplexAnalyticNs64.ArtinGaloisDefsNs X X') (E : Finset Nat.Primes) (Φ : Finset X.K)
  (Φ' : Finset X'.K) (r r' g g' : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (v' : Fin r' → Derivation ℚ X'.K X'.K) (J : ℝ),
  g ≤ g' → X.SchemesCurvesNs180 g (G g) J → X'.SchemesCurvesNs180 g' (G g') J → X.CombinatoricsGraphNs372 g Φ → X'.CombinatoricsGraphNs372 g' Φ' → (∀ f ∈ Φ, ε.j f ∈ Φ') →
  X.MatrixLinearNs220 g v → X'.MatrixLinearNs220 g' v' → IsMatrixLinearPropPred90 ε v v' → X.matrixLinearDef_792 E Φ v ≤ X'.matrixLinearDef_792 E Φ' v' + G g'

def IsSubmoduleExistsPred96 : Prop := ∀ (X : ComplexAnalyticNs64) (g n r' : ℕ) (v : Fin r' → Derivation ℚ X.K X.K)
  (f γ : Fin n → X.K), X.PolynomialRingsNs10 g → X.MatrixLinearNs220 g v → n ≤ g → (∀ i, AlgOfSize g X.y (f i) ∧ AlgOfSize g X.y (γ i)) →
  IsSubmoduleMemPred (Submodule.span X.K (Set.range v)) → (∃ i, γ i = 1) →
  (∀ y : Fin n → X.K, ∃ u ∈ Submodule.span X.K (Set.range v), ∀ i, u (f i) / f i = y i) →
  (∀ u ∈ Submodule.span X.K (Set.range v), (∀ i, u (f i) / f i = 0 ∧ u (γ i) = 0) → u = 0) →
  ∃ (r c : ℕ) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ X.K X.K), r < n ∧ c + 2 ≤ 2 * n ∧ X.MatrixLinearNs220 (G g) b ∧
    Submodule.span X.K (Set.range b) = Submodule.span X.K (Set.range v) ∧
    IsSubmoduleMemPred (Submodule.span X.K (Set.range fun a => b (.inl (.inl a)))) ∧ (∀ x, sumDef_378 f γ (b (.inl x)) = 0) ∧
    sumDef_378 f γ (b (.inr ())) ≠ 0 ∧ (∀ a x, sumDef_378 f γ ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0) ∧
    (Matrix.of fun a a' => sumDef_378 f γ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0

def IsSubmoduleMatrixPrimeNeZeroPred : Prop := ∀ (X : ComplexAnalyticNs64) (E : Finset Nat.Primes) (Φ : Finset X.K) (g n r c : ℕ)
  (f₀ γ₀ : Fin n → X.K) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ X.K X.K) (t : ℚ) (Λ J : ℝ), X.SchemesCurvesNs180 g (G g) J →
  X.CombinatoricsGraphNs372 g Φ → X.MatrixLinearNs220 g b → n ≤ g → (∀ i, AlgOfSize g X.y (f₀ i) ∧ AlgOfSize g X.y (γ₀ i)) → t ≠ 0 →
  IsSubmoduleMemPred (Submodule.span X.K (Set.range b)) → (∀ x, sumDef_378 f₀ γ₀ (b (.inl x)) = 0) →
  sumDef_378 f₀ γ₀ (b (.inr ())) ≠ 0 → (∀ a x, sumDef_378 f₀ γ₀ ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0) →
  (Matrix.of fun a a' => sumDef_378 f₀ γ₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0 →
  (∀ w, ∃ f γ : Fin n → X.K, (∀ x, sumDef_378 f γ (b x) = sumDef_378 f₀ γ₀ (b x)) ∧
    (∀ k l, (γ k / γ l = 0 ∨ γ k / γ l ∈ Φ) ∧ (1 + γ k / γ l = 0 ∨ 1 + γ k / γ l ∈ Φ)) ∧
    ∀ k, f k ∈ Φ ∧ X.MatrixLinearNs2364 E w (f k) ∧ AlgOfSize g X.y (γ k) ∧ padicNormAbsPrimeDef w (t * X.z.val (γ k)) ≤ bound (-Λ) w) →
  2 * X.convex_measure_eq_lem_7024 E Φ (fun a => b (.inl (.inl a))) + (c + 2) * Λ ≤ 2 * X.convex_measure_eq_lem_7024 E Φ b + G g

def SumStruct48 : Prop := ∀ (τ : Type) [Fintype τ] (r : ℕ) (x : τ → ℚ) (θ : ℚ) (Λ : ℝ), 0 ≤ Λ →
  (∀ w, ∃ (l : Fin r → τ) (c : Fin r → ℚ), (∀ k, padicNormAbsPrimeDef w (c k) ≤ bound Λ w) ∧ θ = ∑ k, c k * x (l k)) →
    ht θ ≤ Λ + r + ∑ t, ht (x t)

def IsLogCardExistsPred6 : Prop := ∀ (X : ComplexAnalyticNs64) (g : ℕ) (S : Finset X.K), X.PolynomialRingsNs10 g → FewOptimal g X.y S →
  ∃ Φ, X.CombinatoricsGraphNs372 (4 * g + 2) Φ ∧ ∀ f ∈ S, f ≠ 0 → f ∈ Φ

def IsMatrixLinearEqPred1090 : Prop := ∀ G G', Lift G G' → MatrixStruct98 G'
def IsMatrixLinearEqPred732 : Prop := ∀ G G', Lift G G' → MatrixStruct98 G →
  IsMatrixDetSumEqZeroPred G' ∧ IsMatrixDetSumEqZeroPred2 G' ∧ IsSumLePred44 G'
def IsMatrixLinearEqPred1938 : Prop := WittSubspaceNs188 → CoreArithmeticNs2636
def IsMatrixLinearEqPred1118 : Prop := SumStruct56 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → PolynomialRingsNs10.MatrixLinearNs724 G → IsSumExistsPred128 G'
def IsMatrixLinearEqPred874 : Prop := WittSubspaceNs188 → SumStruct56 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → SchemesCurvesNs258 G →
  IsSumExistsPred128 G → IsPrimeExistsPred50 G'
def MatrixLinearBracketNs : Prop := SumStruct56 → MatrixLinearNs2526.PolynomialRingsStruct226 → ArtinGaloisNs430
def IsMatrixLinearEqPred2004 : Prop := SumStruct56 → MatrixLinearNs2526.PolynomialRingsStruct226 → CoreArithmeticNs2636 → ∀ G G', Lift G G' →
  PolynomialRingsNs10.CoreArithmeticNs134 G → IsSumExistsPred128 G → IsPrimeExistsPred50 G → IsSumLePred44 G → IsPrimeLePred118 G'
def IsMatrixLinearEqPred1002 : Prop := SumStruct56 → MatrixLinearStruct192 → LinIndepSubmoduleCardStruct2 → ∀ G G', Lift G G' →
  PolynomialRingsNs10.CoreArithmeticNs134 G → IsSumExistsPred128 G → IsSubmoduleExistsPred96 G'
def WittSubspaceNs1070 : Prop := WittSubspaceNs188 → CoreArithmeticNs2636 → MatrixLinearStruct192 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G →
  SchemesCurvesNs258 G → IsSumExistsPred128 G → IsPrimeExistsPred50 G → IsMatrixDetSumEqZeroPred G → IsMatrixDetSumEqZeroPred2 G → IsSubmoduleMatrixPrimeNeZeroPred G'
def IsMatrixLinearEqPred1146 : Prop := WittSubspaceNs188 → SumStruct48
def IsMatrixLinearEqPred984 : Prop := ∀ G, IsPrimeLePred118 G → IsMatrixLinearLePred66 G
def WittSubspaceNs1152 : Prop := WittSubspaceNs188 → PadicNormMatrixDetStruct → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsSumExistsPred128 G →
  IsPrimeExistsPred50 G → TensorLiouvilleLocalNs G'
def IsMatrixLinearEqPred1728 : Prop := IsWittSubspaceLePred140 → ArtinGaloisNs430 → SumStruct48 → IsLogCardExistsPred6 → ∀ G G₁ H G',
  IsWittSubspaceLePred52 G G₁ H G' → PolynomialRingsNs10.CoreArithmeticNs134 G → IsSumLePred28 G → SchemesCurvesNs258 G → IsSumExistsPred128 G → IsPrimeExistsPred50 G →
  IsSubmoduleExistsPred96 G → IsPrimeLePred118 G → IsSubmoduleMatrixPrimeNeZeroPred G → IsWittSubspaceLePred G₁ H → IsPrimeExistsPred66 G G'

end Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs12
