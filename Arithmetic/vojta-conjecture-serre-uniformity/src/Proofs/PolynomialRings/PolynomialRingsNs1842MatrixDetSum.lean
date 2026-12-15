module
public import Proofs.WittSubspace.DivisorialModelsExistsPred56

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs1842
open AbcStatement MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties Arithmetic2.DivisorialModels
open Fintype (card)

structure IsMatrixDetSumNePred (a : ℕ) (G : ℕ → ℕ) {K : Type} [Field K] [CharZero K] {n : ℕ} (z : Fin n → K) : Prop where
  quot : ∀ (g : ℕ) (ι : Type) [Fintype ι] (w : ι → K) (x : K), card ι ≤ (a + 2) ^ 2 → (∀ l, AlgOfSize g z (w l)) →
    QuotOfSize g w x → AlgOfSize (G g) z x
  base : ∀ (g : ℕ) (ι : Type) [Fintype ι] (y : ι → K) (x : K), AlgebraicIndependent ℚ y → (∀ l, AlgOfSize g z (y l)) →
    AlgOfSize g z x → IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x → AlgOfSize (G g) y x
  det : ∀ (g : ℕ) (M : Matrix (Fin n) (Fin n) K), (∀ i j, AlgOfSize g z (M i j)) → AlgOfSize (G g) z M.det
  deriv : ∀ (g : ℕ) (D : Derivation ℚ K K) (x : K), (∀ i, AlgOfSize g z (D (z i))) → AlgOfSize g z x →
    AlgOfSize (G g) z (D x)

structure ArtinGaloisNs2378 (a : ℕ) (G : ℕ → ℕ) : Prop where
  mono : Monotone G
  submodule_mem_lem_284 : ∀ b, (a + b + 2) ^ 4 ≤ G b
  core_arithmetic_eq_lem_13166 : PolynomialRingsNs10.CoreArithmeticNs1630 G
  field : ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K), IsTranscendenceBasis ℚ z → n ≤ a →
    IsMatrixDetSumNePred a G z
  root : Lang.AbelianHeightsNs158 G
  height : IsSumLePred28 G

def CoreArithmeticNs24 (a : ℕ) (G G' : ℕ → ℕ) : Prop := ArtinGaloisNs2378 a G ∧ ∀ b, G^[99] b ≤ G' b

def IsPolynomialRingsExistsPred308 (a g : ℕ) {K : Type} [Field K] [CharZero K] {n : ℕ} (z : Fin n → K) : Prop :=
  IsTranscendenceBasis ℚ z ∧ n ≤ a ∧ ∃ s ≤ a, ∃ w : Fin s → K, (∀ l, AlgOfSize g z (w l)) ∧ gen w = ⊤

def IsPolynomialRingsLePred166 (a : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Prop :=
  IsTranscendenceBasis ℚ (P.x ∘ T) ∧ P.n ≤ a ∧ P.M + 1 ≤ a

def IsModel {M ι : Type} [Field M] [CharZero M] (O : ValuationSubring M) (S : Set M) (ξ : ι → M)
    (R : Subalgebra ℚ M) : Prop :=
  R.FG ∧ (∀ r ∈ R, r ∈ O) ∧ (∀ s ∈ S, s ∈ O → s ∈ R) ∧ ∀ D : Derivation ℚ M M, (∀ j, ∃ c : ℚ, D (ξ j) = c • ξ j) →
    (∀ r ∈ R, IsIntegral R (D r)) ∧ ∀ s ∈ S, IsIntegral R (D s / s)

def IsCardExistsPred124 (s : ℕ) {M : Type} [Field M] {n : ℕ} (t α : Fin n → M) : Prop :=
  ∀ i, AlgOfSize s (fun j : Set.Iio i => t j) (α i)

def NcardAbsStruct10 : Prop := ∀ (K τ : Type) [Field K] [CharZero K] [Fintype τ] (g : ℕ) (y : τ → K), AlgebraicIndependent ℚ y →
  {f | AlgOfSize g y f}.Finite ∧ {f | AlgOfSize g y f}.ncard ≤ 2 ^ (g + 2) ^ (card τ + 3)

def MatrixLinearNormNs : Prop := ∀ (M : Type) [Field M] [CharZero M] (O : ValuationSubring M) (n s : ℕ) (t α : Fin n → M)
  (D : Fin n → Derivation ℚ M M), (∀ q : ℚ, (q : M) ∈ O) → AlgebraicIndependent ℚ t → IsPolynomialRingsEqPred858 D t →
  IsCardExistsPred124 s t α → MatrixLinearNs2526.matrixDetDef_90 D (t - α) ≠ 0 ∧ ∃ p : Fin n → MvPolynomial (Fin n) ℤ,
    (∀ i, Bounded2 (s * s + s) (p i)) ∧
      O.valuation (MatrixLinearNs2526.matrixDetDef_90 D (t - α)) ≤ O.valuation (MatrixLinearNs2526.matrixDetDef_90 D fun i => aeval t (p i))

variable (a : ℕ) (G : ℕ → ℕ)

def ArtinGaloisNs748 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z z' : Fin n → K), IsPolynomialRingsExistsPred308 a g z →
  AlgebraicIndependent ℚ z' → (∀ l, AlgOfSize g z (z' l)) → IsPolynomialRingsExistsPred308 a (G g) z' ∧ ∀ h ≥ g, ∀ x,
    (AlgOfSize h z x → AlgOfSize (G h) z' x) ∧ (AlgOfSize h z' x → AlgOfSize (G h) z x)

def AbelianHeightsNs20 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K), IsPolynomialRingsExistsPred308 a g z →
  ∃ y W, IsDerivMvpolyPolyNeZeroPred z y W ∧ PolynomialRingsNs1488 (G g) W ∧ AlgOfSize (G g) z y

def IsValExistsPred72 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n), IsPolynomialRingsExistsPred308 a g z → IsPolynomialRingsEqPred858 D z → SchemesCurvesSchemeNs O z → O.valuation (z i) < 1 →
  (∀ x ∈ O, AlgOfSize (G g) z x → ∀ j, D j x ∈ O) → ∃ O', IsValLtPred g z D O O'

def CoreArithmeticNs50 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (c : K), IsPolynomialRingsExistsPred308 a g z → IsPolynomialRingsEqPred858 D z → SchemesCurvesSchemeNs O z → c ≠ 0 → AlgOfSize g z c →
  O.valuation c < 1 → (∀ x ∈ O, AlgOfSize (G g) z x → ∀ j, D j x ∈ O) → ∃ O', IsValLtPred g z D O O'

def IsValExistsPred66 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s : ℕ) (t : Fin s → P.K) (b : P.K)
  (O : ValuationSubring P.K) (u : Fin P.n → P.K), IsPolynomialRingsLePred166 a P T → IsValExistsPred56 g P T e t b → SchemesCurvesSchemeNs O t →
  IsFrame g P T u → (∀ l, O.valuation (u l) = 1) → 1 ≤ O.valuation (b * P.matrixDetDef_90 u ^ e) ∨
    ∃ u', IsFrame (G g) P T u' ∧ (∀ l, O.valuation (u' l) = 1) ∧
      O.valuation (P.matrixDetDef_90 u) < O.valuation (P.matrixDetDef_90 u')

def ArtinGaloisStruct396 : Prop := ∀ (M γ ι : Type) [Field M] [CharZero M] [Fintype γ] (O : ValuationSubring M) (n g : ℕ)
  (t : Fin n → M) (e : γ → Fin n) (ξ : ι → M) (R : Subalgebra ℚ M), (∀ q : ℚ, (q : M) ∈ O) → IsTranscendenceBasis ℚ t →
  n ≤ a → Function.Injective e → IsModel O {x | QuotOfSize (G g) (t ∘ e) x} ξ R →
    ∃ R', IsModel O {x | AlgOfSize g (t ∘ e) x} ξ R'

def IsAbsExistsPred310 : Prop := ∀ (M γ ι : Type) [Field M] [CharZero M] [IsAlgClosed M] [Fintype γ] (O : ValuationSubring M)
  (g : ℕ) (c : Option γ → M) (ξ : ι → M) (R : Subalgebra ℚ M), AlgebraicIndependent ℚ c →
  IsModel O {x | AlgOfSize (G g) (c ∘ some) x} ξ R → ∃ α R', AlgOfSize (G g) (c ∘ some) α ∧
    IsModel O {x | QuotOfSize g c x} (fun o : Option ι => o.elim (c none - α) ξ) R'

def AbsStruct12 : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M) (n g : ℕ)
  (t : Fin n → M), (∀ q : ℚ, (q : M) ∈ O) → IsTranscendenceBasis ℚ t → n ≤ a →
    ∃ α R, IsCardExistsPred124 (G g) t α ∧ IsModel O {x | AlgOfSize g t x} (t - α) R

def IsPolynomialRingsPropPred58 (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e : ℕ) {s n : ℕ} (t : Fin s → P.K)
    (b : Fin n → P.K) : Prop :=
  IsWittSubspaceLePred70 g P T ∧ CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T ∧ e ≤ g ∧ (∀ j, AlgOfSize g (P.x ∘ T) (t j)) ∧
    (∀ i, AlgOfSize g (P.x ∘ T) (b i)) ∧ (∃ i, b i ≠ 0) ∧ ∀ O : ValuationSubring P.K, IsDivisorial ℚ P.n O →
      SchemesCurvesSchemeNs O t → ∃ u i, 1 ≤ O.valuation (b i * P.matrixDetDef_90 u ^ e)

def IsValExistsPred34 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s n : ℕ) (t : Fin s → P.K)
  (b : Fin n → P.K), IsPolynomialRingsLePred166 a P T → IsPolynomialRingsPropPred58 g P T e t b → ∀ O : ValuationSubring P.K, SchemesCurvesSchemeNs O t →
    ∃ u i, IsFrame (G g) P T u ∧ 1 ≤ O.valuation (b i * P.matrixDetDef_90 u ^ e)

def PolynomialRingsNs720 : Prop := ∀ a G G', CoreArithmeticNs24 a G G' → ArtinGaloisNs748 a G'
def PolynomialRingsNs626 : Prop := ∀ a G G', CoreArithmeticNs24 a G G' → AbelianHeightsNs20 a G'
def PolynomialRingsNs1064 : Prop := PolynomialRingsNs1742 → PolynomialRingsNs76 → WittSubspaceNs1140 → PolynomialRingsNs920 → PolynomialRingsNs1984 → ArtinGaloisCoreNs2 →
  PolynomialRingsNs1184 → ∀ a G G', CoreArithmeticNs24 a G G' → AbelianHeightsNs20 a G → IsValExistsPred72 a G'
def PolynomialRingsNs2064 : Prop := PolynomialRingsNs1742 → MatrixLinearNs2156 → ∀ a G G', CoreArithmeticNs24 a G G' → ArtinGaloisNs748 a G → IsValExistsPred72 a G → CoreArithmeticNs50 a G'
def PolynomialRingsNs1686 : Prop := MatrixLinearNs2156 → ∀ a G G', CoreArithmeticNs24 a G G' → ArtinGaloisNs748 a G → CoreArithmeticNs50 a G → IsValExistsPred66 a G'
def PolynomialRingsNs2308 : Prop := (PolynomialRingsNs858.PolynomialRingsStruct314 fun _ _ _ _ => True) → NcardAbsStruct10 → ∀ a G G', CoreArithmeticNs24 a G G' →
  ArtinGaloisStruct396 a G'
def IsPolynomialRingsEqPred462 : Prop := NcardAbsStruct10 → ∀ a G G', CoreArithmeticNs24 a G G' → IsAbsExistsPred310 G'
def PolynomialRingsNs1800 : Prop := ∀ a G G', ArtinGaloisNs2378 a G → (∀ b, G^[2 * a + 1] b ≤ G' b) → ArtinGaloisStruct396 a G → IsAbsExistsPred310 G →
  AbsStruct12 a G'
def MatrixLinearNs1372 : Prop := CoreArithmeticNs144.ArtinGaloisStruct676 → MatrixLinearNs2156 → CoreArithmeticNs2554.IsMvpolyPolyEqPred96 → MatrixLinearNormNs → ∀ a G G', CoreArithmeticNs24 a G G' →
  AbsStruct12 a G → IsValExistsPred34 a G'

end Arithmetic2.PolynomialRingsNs1842
