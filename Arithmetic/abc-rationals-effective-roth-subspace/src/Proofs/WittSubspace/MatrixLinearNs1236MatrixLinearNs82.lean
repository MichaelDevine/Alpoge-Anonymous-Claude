import Proofs.WittSubspace.MatrixLinearNs768MvpolyPolyInfPart2
import Proofs.CoreArithmetic.MatrixLinearNs12NormIff
import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758Part2
import Proofs.PolynomialRings.FieldPolynomialRingsStruct222
import Proofs.WittSubspace.EffectiveFormTangent2Part2

noncomputable section
namespace ExplicitBounds.MatrixLinearNs1236
open Arithmetic2 Arithmetic2.V Arithmetic2.V.MatrixLinearNs768 _root_.AbcStatement NumberField MvPolynomial Module Matrix Arithmetic2.V.EffectiveForm
  WittSubspaceNs430
open WittSubspaceNs430.MatrixLinearNs12 (norm_iff_lem)
open Fintype (card)

def MatrixLinearNs82 {K F : Type} [Field K] [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F) : Prop :=
  ∀ f ∈ z.A, z.val f ≠ 0 → f⁻¹ ∈ z.A

def IsWittSubspaceMemPred14 (e : ℕ) {τ K F : Type} [Field K] [Field F] (y : τ → K)
    (z : Arithmetic2.V.CoreArithmeticNs62 K F) : Prop :=
  ∀ f, AlgOfSize e y f → f ∈ z.A

structure ComplexAnalyticNs64 : Type 1 extends WittSubspaceStruct66 where
  γ : Type
  ι : Type
  [val_fld_4604 : Fintype γ]
  [val_fld_5956 : Fintype ι]
  c : γ → K
  w : ι → K
  m : ℕ
  j : Fin m → γ
  z : Arithmetic2.V.CoreArithmeticNs62 K ℚ
  isLocal : MatrixLinearNs82 z
  mem : (∀ k, c k ∈ z.A) ∧ (∀ l, w l ∈ z.A) ∧ ∀ i, T i ∈ z.A

attribute [instance] ComplexAnalyticNs64.val_fld_4604 ComplexAnalyticNs64.val_fld_5956

def bound (Λ : ℝ) (w : Option Nat.Primes) : ℝ := w.elim (Real.exp Λ) fun _ => 1

def mass_2 (E : Finset Nat.Primes) : ℝ := ∑ q ∈ E, Real.log (q : ℕ)

namespace ComplexAnalyticNs64
variable (X : ComplexAnalyticNs64)

def y : Fin X.m ⊕ Fin X.s → X.K := Sum.elim (X.c ∘ X.j) X.T

def PolynomialRingsNs10 (g : ℕ) : Prop :=
  WittSubspaceNs86.Field.PolynomialRingsStruct222 g X.toWittSubspaceStruct66 X.y X.c X.w

def IsWittSubspaceLePred144 (g : ℕ) (J : ℝ) : Prop := (∀ l, ht (X.z.val (X.w l)) ≤ g * J) ∧ ∀ i,
    ht (X.z.val (X.T i)) ≤ g * J

def ArtinGaloisNs60 (N : ℕ) (J : ℝ) : Prop := N ≤ J ∧ ∀ k, N * ht (X.z.val (X.c k)) ≤ J

def ArtinGaloisNs346 (e : ℕ) (r : ℝ) : Prop := Exceptional e (X.z.val ∘ X.y) ∨ IsMvpolyPolyInfPlaceExistsPred10 e r (X.z.val
    ∘ X.T)

def IsMatrixLinearPropPred40 (G : ℕ → ℕ) (g : ℕ) (J : ℝ) : Prop :=
  X.PolynomialRingsNs10 g ∧ X.IsWittSubspaceLePred144 g J ∧ ∃ g' ≥ g, X.ArtinGaloisNs60 (G g') J ∧ ¬ X.ArtinGaloisNs346 (G g) (J / (g' + 1))

def SchemesCurvesNs180 (g e : ℕ) (J : ℝ) : Prop := X.PolynomialRingsNs10 g ∧ X.IsWittSubspaceLePred144 g J ∧ X.ArtinGaloisNs60 e J ∧ IsWittSubspaceMemPred14 e X.y X.z

def CombinatoricsGraphNs372 (g : ℕ) (Φ : Finset X.K) : Prop :=
  Arithmetic2.V.EffectiveForm.Field.FewOptimal g X.y Φ ∧ (∀ f ∈ Φ, f ≠ 0) ∧ ∀ i, X.T i ∈ Φ ∧ 1 + X.T i ∈ Φ ∧ 1 +
      (X.T i)⁻¹ ∈ Φ

def MatrixLinearNs220 (g : ℕ) {κ : Type} (v : κ → Derivation ℚ X.K X.K) : Prop :=
  (∀ a, ∀ x ∈ X.κ, v a x = 0) ∧ LinearIndependent X.K v ∧ ∀ a i, AlgOfSize g X.y (v a (X.T i))

def IsSubmoduleMemPred18 (g : ℕ) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  X.MatrixLinearNs220 g v ∧ ∀ a b, ⁅v a, v b⁆ ∈ Submodule.span X.K (Set.range v)

def MatrixLinearNs2364 (E : Finset Nat.Primes) (w : Option Nat.Primes) (f : X.K) : Prop :=
  ∀ q, w = some q → q ∉ E → WittSubspaceNs430.padicNormAbsPrimeDef w (X.z.val f) = 1

def row {κ : Type} (v : κ → Derivation ℚ X.K X.K) (f : X.K) : κ → ℚ :=
    fun a => X.z.val (v a f / f)

open Classical in
def IsMatrixDetPrimeMemPred (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type} [Fintype κ] [DecidableEq κ]
    (v : κ → Derivation ℚ X.K X.K) (w : Option Nat.Primes) : ℝ :=
  WittSubspaceNs430.combinatorics_graph_le_lem_16 (WittSubspaceNs430.MatrixLinearNs12.norm_iff_lem w)
      fun f : Φ => if X.MatrixLinearNs2364 E w f then X.row v f else 0

def convex_measure_eq_lem_7024 (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type} [Fintype κ] [DecidableEq κ]
    (v : κ → Derivation ℚ X.K X.K) : ℝ := ∑ᶠ w, Real.log (X.IsMatrixDetPrimeMemPred E Φ v w)

def matrixLinearDef_792 (E : Finset Nat.Primes) (Φ : Finset X.K) {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) : ℝ :=
  X.convex_measure_eq_lem_7024 E Φ X.D - X.convex_measure_eq_lem_7024 E Φ v

def IsMatrixDetExistsPred60 (E : Finset Nat.Primes) (Φ : Finset X.K) {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) (Λ : ℝ) : Prop :=
  ∃ e : Matrix (Fin r) (Fin r) ℚ, e.det ≠ 0 ∧
    ∀ w, ∀ f ∈ Φ, X.MatrixLinearNs2364 E w f → ∀ a, WittSubspaceNs430.padicNormAbsPrimeDef w ((e *ᵥ X.row v f) a) ≤ bound Λ w

def IsSumPrimeExistsPred (E : Finset Nat.Primes) (Φ : Finset X.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K)
    (Λ : ℝ) : Prop :=
  ∃ θ : Fin r → ℚ, θ ≠ 0 ∧ ∀ w, ∃ (f : Fin r → X.K) (c : Fin r → ℚ),
    (∀ k, f k ∈ Φ ∧ X.MatrixLinearNs2364 E w (f k) ∧ WittSubspaceNs430.padicNormAbsPrimeDef w (c k) ≤ bound (-Λ) w) ∧ matrixDetDef_90 v
        f ≠ 0 ∧
      ∀ a, θ a = ∑ k, c k * X.row v (f k) a

def IsMatrixLinearExistsPred284 (g : ℕ) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  ∃ (b : ℕ) (t : Fin b → X.K), b + r = X.s ∧ AlgebraicIndependent X.κ t ∧
    (∀ k, AlgOfSize g X.y (t k)) ∧ ∀ a k, v a (t k) = 0

structure ArtinGaloisDefsNs (X X' : ComplexAnalyticNs64) where
  j : X.K →+* X'.K
  e : Fin X.s ↪ Fin X'.s
  coord : ∀ i, X'.T (e i) = j (X.T i)
  const : ∀ x ∈ X.κ, j x ∈ X'.κ
  size : ∀ g x, AlgOfSize g X.y x → AlgOfSize g X'.y (j x)
  val : ∀ x ∈ X.z.A, j x ∈ X'.z.A ∧ X'.z.val (j x) = X.z.val x

def ArtinGaloisDefsNs.IsWittSubspaceExistsPred58 {X X' : ComplexAnalyticNs64} (ε : ArtinGaloisDefsNs X X') {τ : Type} (ω : τ → ℚ) : Prop :=
  ∃ a : τ → X'.ι, (∀ t, X'.z.val (X'.w (a t)) = ω t) ∧ ∀ u : Derivation ℚ X'.K X'.K,
    (∀ x ∈ X'.κ, u x = 0) → (∀ x, u (ε.j x) = 0) → (∀ t, u (X'.w (a t)) = 0) → u = 0

def IsWittSubspaceExistsPred204 (G : ℕ → ℕ) {τ : Type} (ω : τ → ℚ) (g e : ℕ) (J : ℝ) : Prop :=
  ∃ (X' : ComplexAnalyticNs64) (ε : ArtinGaloisDefsNs X X') (g₁ : ℕ), ε.IsWittSubspaceExistsPred58 ω ∧ g ≤ g₁ ∧ g₁ ≤ e ∧ X'.IsMatrixLinearPropPred40 G g₁ J
end ComplexAnalyticNs64

variable (G G' : ℕ → ℕ)

def IsWittSubspaceLePred140 : Prop := ∀ (G G' : ℕ → ℕ) (X : ComplexAnalyticNs64) (g g₁ k : ℕ) (J : ℝ), CoreArithmeticNs3170 G → g ≤ g₁ → g₁ ≤
  G^[k] g → (∀ b ≥ g, G^[k + 3] b ≤ G' b) → X.IsMatrixLinearPropPred40 G' g J → X.IsMatrixLinearPropPred40 G g₁ J

def SchemesCurvesNs258 : Prop := ∀ (X : ComplexAnalyticNs64) (g : ℕ) (J : ℝ), (X.IsMatrixLinearPropPred40 G g J → X.SchemesCurvesNs180 g g J) ∧
  (X.SchemesCurvesNs180 g (G g) J → ∀ f, AlgOfSize g X.y f → (f ≠ 0 → X.z.val f ≠ 0) ∧ ht (X.z.val f) ≤ G g *
      J ∧
    (f ∈ X.κ → ht (X.z.val f) ≤ G g * (1 + ∑ k, ht (X.z.val (X.c k)))))

def _root_.Arithmetic2.V.MatrixLinearNs768.IsWittSubspaceLePred : Prop :=
  ∀ (X : ComplexAnalyticNs64) (g : ℕ) (J : ℝ) (τ : Type) [Fintype τ] (ω : τ → ℚ), card τ ≤ g →
  (∀ t, ht (ω t) ≤ g * J) → X.IsMatrixLinearPropPred40 G' g J → X.IsWittSubspaceExistsPred204 G ω g (G' g) J

def TensorLiouvilleLocalNs : Prop := ∀ (X : ComplexAnalyticNs64) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (Λ J : ℝ), X.SchemesCurvesNs180 g (G g) J → X.CombinatoricsGraphNs372 g Φ → X.MatrixLinearNs220 g v →
    X.IsSumPrimeExistsPred E Φ v Λ ∨ X.IsMatrixDetExistsPred60 E Φ v (Λ + G g)

def IsMatrixLinearLePred66 : Prop := ∀ (X : ComplexAnalyticNs64) (E : Finset Nat.Primes) (Φ Φ' : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.SchemesCurvesNs180 g (G g) J → X.CombinatoricsGraphNs372 g Φ → X.CombinatoricsGraphNs372 g Φ' →
    Φ ⊆ Φ' → X.MatrixLinearNs220 g v → X.matrixLinearDef_792 E Φ v ≤ X.matrixLinearDef_792 E Φ' v + G g

def IsPrimeExistsPred66 : Prop := ∀ (X : ComplexAnalyticNs64) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (Λ J : ℝ), X.IsMatrixLinearPropPred40 G' g J → X.CombinatoricsGraphNs372 g Φ → X.IsSubmoduleMemPred18 g v →
    -(g * J) ≤ Λ → X.IsSumPrimeExistsPred E Φ v Λ →
      ∃ (X' : ComplexAnalyticNs64) (Φ' : Finset X'.K) (r' g₁ : ℕ) (v' : Fin r' → Derivation ℚ X'.K X'.K), r' < r ∧
        g ≤ g₁ ∧ X'.IsMatrixLinearPropPred40 G g₁ J ∧ X'.CombinatoricsGraphNs372 g₁ Φ' ∧ X'.IsSubmoduleMemPred18 g₁ v' ∧
            X.matrixLinearDef_792 E Φ v + min Λ (r * Λ) ≤ X'.matrixLinearDef_792 E Φ' v' + J / (g + 1)

def IsMatrixLinearLtPred18 : Prop := ∀ (X : ComplexAnalyticNs64) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.SchemesCurvesNs180 g (G g) J → X.CombinatoricsGraphNs372 g Φ →
    X.IsSubmoduleMemPred18 g v → (∀ Φ', X.CombinatoricsGraphNs372 (G g) Φ' → Φ ⊆ Φ' →
        X.IsMatrixDetExistsPred60 E Φ' v (-(J / (g + 1)))) → X.IsMatrixLinearExistsPred284 (G g) v

def ArtinGaloisNs1686 : Prop := ∀ (X : ComplexAnalyticNs64) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.IsMatrixLinearPropPred40 G g J → X.CombinatoricsGraphNs372 g Φ → X.MatrixLinearNs220 g v →
    X.IsMatrixLinearExistsPred284 g v → X.matrixLinearDef_792 E Φ v ≤ mass_2 E + J / (g + 1)

def IsPrimeLePred82 (n : ℕ) : Prop := ∀ (X : ComplexAnalyticNs64) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), r < n → X.IsMatrixLinearPropPred40 G g J → X.CombinatoricsGraphNs372 g Φ →
    X.IsSubmoduleMemPred18 g v → X.matrixLinearDef_792 E Φ v ≤ mass_2 E + J / (g + 1)

def _root_.Arithmetic2.V.MatrixLinearNs768.IsMatrixLinearEqPred282 (q : ℕ → Prop) : Prop :=
  ∀ (X : ComplexAnalyticNs64) (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) (J : ℝ), q X.s →
    X.IsMatrixLinearPropPred40 G g J → X.CombinatoricsGraphNs372 g Φ → X.IsMatrixDetExistsPred60 E Φ X.D (mass_2 E + J / (g + 1))

def WittSubspacePointNs2 : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) ≤ g → (∀ i, Bounded2 g (ρ i)) →
        ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
    ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (a : InfinitePlace F → σ → σ ⊕ ν)
      (b : FinitePlace F → σ → σ ⊕ ν), Arithmetic2.V.EffectiveForm.Tangent2 ρ x v → G g ≤ ∑ l, ht (x l) →
          (∀ w, Arithmetic2.V.EffectiveForm.matrixDetDef_4 x v (a w) ≠ 0) → (∀ w, Arithmetic2.V.EffectiveForm.matrixDetDef_4
              x v (b w) ≠ 0) →
      (1 / (g + 1) : ℝ) * ∑ l, Height.logHeight₁ (x l) + Real.log |(discr F : ℝ)| <
        Arithmetic2.V.infPlaceFinPlaceDef_4 (Arithmetic2.V.EffectiveForm.matrixDetDef_4 x v)
            (fun I s => x (I s)) a b → Exceptional (G g) (x ∘ .inl)

def IsWittSubspaceLePred52 (G G₁ H G' : ℕ → ℕ) : Prop := Lift G G₁ ∧ (∀ b, G₁ b ≤ H b) ∧ Lift H G'

def tac_step_30 (G : ℕ → ℕ) (b : ℕ) : ℕ := jump^[4 * b + 8] G b

def IsCoreArithmeticEqPred1970 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → Arithmetic2.V.EffectiveForm.IsSumLePred28 G →
    SchemesCurvesNs258 G'
def IsWittSubspaceEqPred1466 : Prop := IsWittSubspaceLePred140 → ∀ n G G₁ H G', IsWittSubspaceLePred52 G G₁ H G' → SchemesCurvesNs258 G → TensorLiouvilleLocalNs G →
  IsMatrixLinearLePred66 G → IsMatrixLinearLtPred18 G → ArtinGaloisNs1686 G → IsPrimeExistsPred66 G H → IsPrimeLePred82 G n →
      IsPrimeLePred82 G' (n + 1)
def IsWittSubspaceLePred42 : Prop := IsWittSubspaceLePred140 → WittSubspaceNs430.WittSubspaceNs58.SumStruct56 → ∀ n G G₁ H G',
  IsWittSubspaceLePred52 G G₁ H G' → SchemesCurvesNs258 G → TensorLiouvilleLocalNs G → IsPrimeExistsPred66 G H → IsPrimeLePred82 G n →
    Arithmetic2.V.MatrixLinearNs768.IsMatrixLinearEqPred282 G' (· ≤ n)
def CoreArithmeticNs2412 : Prop := IsWittSubspaceLePred140 → ∀ G, CoreArithmeticNs3170 G → CoreArithmeticNs3170 (tac_step_30 G) ∧ (∀ b, G b ≤ tac_step_30 G b) ∧
  ((∀ n, Arithmetic2.V.MatrixLinearNs768.IsMatrixLinearEqPred282 (jump^[4 * n + 4] G) (· ≤ n)) → CoreArithmeticNs3494 (tac_step_30 G) fun G' =>
      Arithmetic2.V.MatrixLinearNs768.IsMatrixLinearEqPred282 G' fun _ => True)
def IsWittSubspaceEqPred1312 : Prop := ∀ e C, IsMvpolyPolyLogHeightLePred6 e C → IsAbelianHeightsExistsPred258

end ExplicitBounds.MatrixLinearNs1236
