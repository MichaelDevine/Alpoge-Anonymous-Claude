import Proofs.PolynomialRings.UniformPoints2CoreArithmetic830
import Proofs.ArtinGalois.UniformPoints2ExplicitConstantsForm
import Proofs.CoreArithmetic.WSchemesCurvesNs264

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.W
open MvPolynomial IntermediateField Set GT Module
open UniformBounds (MatrixLinearStruct36 ArtinGaloisStruct382 IsMatrixLinearEqPred320 IsMatrixLinearEqPred1128 PolynomialRingsNs2322 ArtinGaloisNs1316 ArtinGaloisNs ArtinGaloisNs1958 ArtinGaloisNs636 MatrixLinearRingNs4 IsMvpolyPolyValNeZeroPred MatrixLinearNs1134 WittSubspacePointsNs4 CombinatoricsGraphNs470 ConvexMeasureSitesNs CoreArithmeticNs184 ht IsSubmoduleIffPred18)
open ArtinGaloisNs3042 (polyIdealPrimeDef Over valDef_34)
open MatrixLinearNs2160.MatrixLinearNs718.J (IsDerivExistsPred14)
open Fintype (card)
open DynamicalSetting (ArtinGaloisStruct462)
open scoped Classical
def ArtinGaloisNs2734 (d : ℕ) (P : ℕ → ℕ → Prop) : Prop := ∃ c : ℕ → ℕ, (∀ s, c s ≤ E (100 ^ d) s) ∧ ∀ s, P s (c s)
section IsCombinatoricsGraphIffPred16
variable (k : Type) {K ι κ : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] [Fintype κ]
def AbelianHeightsNs490 (z : ι → K) (c : ℕ) (x : κ → K) : Prop := ∃ φ ≠ (0 : K), ∀ O, Over k O → O.valuation φ * ht x O ≤ ht z O ^ c
def ArtinGaloisNs846 (A : Finset K) (a : K) : Prop := ∀ O : ValuationSubring K, Over k O → (∀ b ∈ A, b ∈ O) → a ∈ O
def CoreArithmeticNs1252 (F : Set K) (O : ValuationSubring K) : Prop := ∀ δ : Derivation ℤ K K, WittSubspacePointsNs4 δ O F → WittSubspacePointsNs4 δ O univ
variable (σ : Type) [Fintype σ] [DecidableEq σ]
def ArtinGaloisNs1868 (A : Finset K) (O : ValuationSubring K) : Prop := (∀ b ∈ A, b ∈ O) ∧ ∃ (u : σ → K) (i : σ), IsMvpolyPolyValNeZeroPred k O u i ∧ ∀ j ≠ i, u j ∈ A
variable {σ}
structure CoreArithmeticNs3552 (T : Set K) (A : Finset K) (β : K) (h : σ → K) : Prop where
  mem : β ∈ A ∧ β ≠ 0 ∧ ∀ i, h i ∈ A
  unit : ∀ O : ValuationSubring K, Over k O → (∀ b ∈ A, b ∈ O) → O.valuation β = 1 → ∀ τ ∈ T ∪ range h, O.valuation τ = 1
  deriv_sum_eq_of_coeff_lem : ∃ D, ArtinGaloisNs1316 (k := k) h D ∧ ∀ i, ArtinGaloisNs846 k A (h i * D i β / β) ∧ ∀ a, ArtinGaloisNs846 k A a → ArtinGaloisNs846 k A (h i * D i a)
variable (σ) in
def ConvexMeasureNs1758 (T Ξ : Set K) : Prop := ∀ O : ValuationSubring K, Over k O → ∃ (A : Finset K) (β : K) (h : σ → K), ↑A ⊆ Ξ ∧ (∀ b ∈ A, b ∈ O) ∧ CoreArithmeticNs3552 k T A β h
def CoreArithmeticNs1002 (x : ι → K) (O : ValuationSubring K) (b : ι) (J : σ → ι) : Prop := let y := fun a => x (J a) / x b; MatrixLinearNs1610 k x σ O b ∧ (IsPolynomialRingsExistsPred180 k O y ∨ range y ⊆ range x ∧ ∃ i, IsMvpolyPolyValNeZeroPred k O y i)
variable {k}
def WittSubspaceNs282 (D : σ → Derivation k K K) (x : ι → K) : Prop := ∀ m g, (∀ O b (J : σ → ι), CoreArithmeticNs1002 k x O b J → ArtinGaloisNs1958 D O m g 1) → g ∈ CombinatoricsGraphNs470 D m
end IsCombinatoricsGraphIffPred16

def IsProdLePred8 : Prop := MatrixLinearStruct36 fun k K _ _ _ => ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (z : ι → K) (x : κ → K) c c', (range x ⊆ insert 1 (range z) → AbelianHeightsNs490 k z 1 x) ∧ (AbelianHeightsNs490 k z c x → (c ≤ c' → AbelianHeightsNs490 k z c' x) ∧
  (∀ i, AbelianHeightsNs490 k z c ![x i]) ∧ ∀ (μ : Type) [Fintype μ] (w : μ → K), AbelianHeightsNs490 k x c' w → AbelianHeightsNs490 k z (c * c') w) ∧ ((∀ i, AbelianHeightsNs490 k z c ![x i]) → AbelianHeightsNs490 k z (card κ * c) x ∧ AbelianHeightsNs490 k z (card κ * c) fun I : Finset κ => ∏ i ∈ I, x i) ∧
  ∀ a b, AbelianHeightsNs490 k z c ![a] → AbelianHeightsNs490 k z c' ![b] → AbelianHeightsNs490 k z (c + c') ![a * b] ∧ AbelianHeightsNs490 k z (c + c') ![a / b] ∧ AbelianHeightsNs490 k z (c + c') ![a - b] ∧ ∀ p, AbelianHeightsNs490 k z (p * c) ![a ^ p]
def IsPolynomialRingsMemPred22 : Prop := IsMatrixLinearEqPred1128 fun k K σ _ _ _ _ _ _ _ => ∀ A : Finset K, Algebra.IsAlgebraic (adjoin k (A : Set K)) K → ∀ a, (∀ O, ArtinGaloisNs1868 k σ A O → a ∈ O) → ArtinGaloisNs846 k A a
def MatrixLinearStruct122 : Prop := IsMatrixLinearEqPred320 fun k K σ _ _ _ _ _ => ∀ A O (δ : Derivation k K K), ArtinGaloisNs1868 k σ A O → (∀ R : Subalgebra k K, (∀ b ∈ A, b ∈ R) → adjoin k (R : Set K) = ⊤ → (∀ a ∈ R, a ∈ O ∧ δ a ∈ R) → WittSubspacePointsNs4 δ O univ) ∧
  ∀ β ≠ (0 : K), O.valuation β < 1 → (∀ b ∈ A, δ b ∈ O) → δ β / β ∈ O → ∀ c, O.valuation (δ c) ≤ O.valuation c
def IsValLePred8 : Prop := IsMatrixLinearEqPred1128 fun k _ σ _ _ _ _ _ h D => ∀ T A β, CoreArithmeticNs3552 k T A β h → (∀ i, ∀ τ ∈ T, ArtinGaloisNs846 k A (h i * D i τ / τ)) ∧
  ∀ O, ArtinGaloisNs1868 k σ A O → (O.valuation β = 1 → IsPolynomialRingsExistsPred180 k O h) ∧ (O.valuation β < 1 → ∀ i c, O.valuation (h i * D i c) ≤ O.valuation c)
def IsPolynomialRingsEventuallyPred26 : Prop := PolynomialRingsNs2322 fun k F K _ _ _ _ _ _ => ∀ n (t : K) (S : Finset F) (T Ξ : Set F), Transcendental F t → adjoin F {t} = ⊤ → S.Nonempty → (∀ a ∈ S, ∀ a' ∈ S, a ≠ a' → a - a' ∈ T) →
  ConvexMeasureNs1758 k (Fin n) T Ξ → let j := algebraMap F K; let G := insert 1 ((fun a => t - j a) '' S ∪ image2 (fun a a' => j (a - a')) S S)
    ConvexMeasureNs1758 k (Fin (n + 1)) (j '' T ∪ (fun a => t - j a) '' S) {w | ∃ c ∈ insert 1 Ξ, ∃ p ∈ G, ∃ q ∈ G, w = j c * p / q}
def IsPolynomialRingsExistsPred364 : Prop := PolynomialRingsNs2322 fun k F K _ _ _ _ _ _ => FiniteDimensional F K → ∀ n (T₀ Ξ : Set F) (T : Set K), ConvexMeasureNs1758 k (Fin n) T₀ Ξ → (∀ O : ValuationSubring K, Over k O →
  (∀ τ ∈ T₀, O.valuation (algebraMap F K τ) = 1) → CoreArithmeticNs1252 (range (algebraMap F K)) O ∧ ∀ τ ∈ T, O.valuation τ = 1) → ConvexMeasureNs1758 k (Fin n) T (algebraMap F K '' Ξ)
def IsPrimeSpectrumIdealNormIdealLePred8 : Prop := MatrixLinearStruct36 fun k F _ _ _ => ∀ (d : ℕ) (Δ : Polynomial F), Δ.Monic → Δ.natDegree ≤ d → ∃ (f : Polynomial F) (S : Finset F) (N : ℕ), f.Monic ∧ 0 < f.natDegree ∧ f.natDegree ≤ d.factorial ∧
  S.Nonempty ∧ S.card ≤ d + 1 ∧ Δ * f.derivative ∣ (∏ a ∈ S, (f - Polynomial.C a)) ^ N ∧ ∀ O : ValuationSubring F, Over k O → ∀ γ ≥ 1, (∀ i, O.valuation (Δ.coeff i) ≤ γ) →
    ∀ a ∈ ↑S ∪ range f.coeff, O.valuation a ≤ γ ^ (d + 1) ^ (3 * d)
def CombinatoricsGraphNs884 (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} (s : ℕ) (z : Fin n → K) (θ : K) (T : Finset K) : Prop := n ≤ s ∧ IsTranscendenceBasis k z ∧
  adjoin k (insert θ (range z)) = ⊤ ∧ finrank (adjoin k (range z)) K ≤ s ∧ T.card ≤ s ∧ 0 ∉ T ∧ ∀ τ ∈ insert θ T, AbelianHeightsNs490 k z s ![τ]
def IsMvpolyPolyTotDegExistsPred16 : Prop := MatrixLinearStruct36 fun k K _ _ _ => ∀ n s (z : Fin (n + 1) → K) θ T, CombinatoricsGraphNs884 k s z θ T → ∃ p ≠ (0 : MvPolynomial (Fin (n + 1)) k), p.totalDegree ≤ (s + 2) ^ 4 ∧
  ∀ O, Over k O → (∀ i, z i ∈ O) → O.valuation (aeval z p) = 1 → CoreArithmeticNs1252 (adjoin k (range z) : Set K) O ∧ ∀ τ ∈ T, O.valuation τ = 1
def PolynomialRingsNs410 (n s B : ℕ) : Prop := MatrixLinearStruct36 fun k K _ _ _ => ∀ (z : Fin n → K) θ T, CombinatoricsGraphNs884 k s z θ T → ∃ Ξ : Finset K, Ξ.card ≤ B ∧ (∀ ξ ∈ Ξ, AbelianHeightsNs490 k z B ![ξ]) ∧ ConvexMeasureNs1758 k (Fin n) (T : Set K) Ξ
def IsPolynomialRingsEqPred990 : Prop := ∀ n s B, PolynomialRingsNs410 n ((s + 2) ^ (s + 2) ^ 9) B → PolynomialRingsNs410 (n + 1) s ((B + (s + 2) ^ (s + 2) ^ 9) ^ 2)
def IsPolynomialRingsEqPred160 : Prop := ArtinGaloisNs2734 1 fun s B => ∀ n, PolynomialRingsNs410 n s B

def IsPolynomialRingsLePred66 : Prop := ArtinGaloisNs2734 1 fun s C => IsSubmodulePropPred4 fun k _ σ _ _ _ _ _ _ _ D x => card σ ≤ s → ∀ l u, IsFinrankNeZeroPred10 D s l x u → MatrixLinearNs100 k C x
def IsAbsExistsPred366 : Prop := IsSubmodulePropPred4 fun k K σ _ _ _ _ _ _ _ D x => ∀ s (y : σ → K) i, 1 ∈ range x → MatrixLinearNs100 k s x → range y ⊆ range x → {O | IsMvpolyPolyValNeZeroPred k O y i}.encard ≤ s ∧ ∀ O π, IsMvpolyPolyValNeZeroPred k O y i → MatrixLinearNs1134 O π →
  (∀ p ≠ (0 : MvPolynomial σ k), O.valuation π ^ (s * p.totalDegree) ≤ O.valuation (aeval y p)) ∧ (∀ l, x l ≠ 0 → O.valuation π ^ (s * s) ≤ O.valuation (x l)) ∧
    ∀ u : σ → K, (∀ j, u j ∈ O) → O.valuation (π ^ s * IsDerivExistsPred14 D u) ≤ O.valuation (IsDerivExistsPred14 D y)
def IsPolynomialRingsEqPred1598 : Prop := IsMatrixLinearEqPred1128 fun k K σ _ _ _ _ _ _ D => ∀ O (v h : σ → K) i N, IsMvpolyPolyValNeZeroPred k O v i → MatrixLinearNs1134 O (v i) → (∀ j, h j ∈ O ∧ O.valuation (v i) ^ N ≤ O.valuation (h j)) →
  O.valuation (IsDerivExistsPred14 D h) ≤ O.valuation (IsDerivExistsPred14 D v * ∏ j, h j) ∨ ∃ (i₀ : σ) (y : σ → K), IsMvpolyPolyValNeZeroPred k O y i₀ ∧ y i₀ = h i₀ ∧ ∀ j ≠ i₀, ∃ p ≤ N, ∃ q ≤ N, y j = h j ^ p / h i₀ ^ q
def IsPolynomialRingsExistsPred174 : Prop := IsSubmodulePropPred4 fun k K σ _ _ _ _ _ _ _ D ξ => ∀ s m g, 1 ∈ range ξ → MatrixLinearNs100 k s ξ → ConvexMeasureNs1758 k σ ∅ (range ξ) → (∀ O (u y : σ → K) i, IsMvpolyPolyValNeZeroPred k O u i →
  ((∀ j ≠ i, u j ∈ range ξ) ∧ range y ⊆ range ξ ∧ IsPolynomialRingsExistsPred180 k O y) ∨ (∀ j, ∃ a b, ∃ p ≤ s ^ 4, ∃ q ≤ s ^ 4, u j = ξ a ^ p / ξ b ^ q) → ArtinGaloisNs1958 D O m g 1) → g ∈ CombinatoricsGraphNs470 D m
def IsPolynomialRingsExistsPred40 : Prop := ArtinGaloisNs2734 1 fun s C => IsSubmodulePropPred4 fun k K σ ι _ _ _ _ _ _ D ξ => card ι ≤ s → 1 ∈ range ξ → MatrixLinearNs100 k s ξ → ConvexMeasureNs1758 k σ ∅ (range ξ) →
  ∃ M ≤ C, ∃ x : Fin M → K, range ξ ⊆ range x ∧ AbelianHeightsNs490 k ξ C x ∧ WittSubspaceNs282 D x

def MvpolyPolyStruct108 : Prop := ArtinGaloisNs2734 1 fun σ C => ArtinGaloisStruct382 fun k _ => ∀ N ≤ σ, ∀ (X : Set (Fin N → k)) (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L) (a : Fin σ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k),
  UniformBounds.GeneralPosition.CutOutInWeight σ X → (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → (∀ i, (a i).totalDegree ≤ σ) → b.totalDegree ≤ σ → MatrixLinearNs100 k C fun i => aeval ξ (a i) / aeval ξ b
def IsLinIndepSumLePred : Prop := ArtinGaloisNs2734 1 fun σ c => ∀ N ≤ σ, ∀ m ≤ σ, IsMatrixLinearEqPred1128 fun k K κ _ _ _ _ _ y D => ∀ ξ : Fin N → K, range y ⊆ range ξ → adjoin k (range ξ) = ⊤ →
  (∀ θ ∈ UniformBounds.coreArithmeticDef_62 k ξ, ∃ P ≠ (0 : MvPolynomial (Option κ) k), P.totalDegree ≤ σ ∧ aeval (Option.elim · θ y) P = 0) →
    ∃ d ≠ 0, ∀ g, ArtinGaloisNs636 D m (fun O => UniformBounds.ht ξ O ^ (2 * N * m)) g → d * g ∈ Submodule.span k (insert 1 (range ξ)) ^ c
def IsMatrixLinearEqPred1446 : Prop := ArtinGaloisNs2734 2 fun σ B => ArtinGaloisStruct382 fun k _ => Uncountable k → ∀ N ≤ σ, ∀ X : Set (Fin N → k), UniformBounds.GeneralPosition.CutOutInWeight σ X → ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, DynamicalSetting.Irred X Z ∧ UniformBounds.GeneralPosition.CutOutInWeight B Z
def IsNcardExistsPred28 : Prop := ArtinGaloisNs2734 3 fun σ B => ArtinGaloisStruct382 fun k _ => Uncountable k → ∀ N ≤ σ, ∀ X : Set (Fin N → k), UniformBounds.GeneralPosition.CutOutInWeight σ X → ∃ S : Set (Fin N → k), S.encard ≤ B ∧ ∀ x ∈ X, ∃ s ∈ S, x = s ∨ PolynomialRingsNs1332 X x s
def IsMvpolyPolyTotDegExistsPred32 : Prop := ArtinGaloisNs2734 1 fun σ B => ArtinGaloisStruct382 fun k _ => ∀ (τ ι ν : Type) [Fintype τ] [Fintype ι] [Fintype ν] (N : MvPolynomial (τ ⊕ ι ⊕ ν) k), card τ + card ι + card ν ≤ σ → N.totalDegree ≤ σ → ∀ δ,
  ∃ M ≤ B, ∃ (X : Set (Fin M → k)) (e : ν ↪ Fin M), UniformBounds.GeneralPosition.CutOutInWeight B X ∧ (· ∘ e) '' X = {t | ∃ c ≠ (0 : MvPolynomial ι k), ∃ P : MvPolynomial τ (MvPolynomial ι k), MatrixLinearGenNs δ P ∧ artin_galois_le_lem_2234 t N = C c * P}
def IsValExistsPred50 : Prop := ArtinGaloisNs2734 4 fun s B => IsMatrixLinearEqPred320 fun k K σ _ _ _ _ _ => IsAlgClosed k → Uncountable k → ∀ M ≤ s, ∀ x : Fin M → K, 1 ∈ range x → adjoin k (range x) = ⊤ → MatrixLinearNs100 k s x → ∀ U : Fin (B + 1) → Fin s → K,
  (∀ i, U i ≠ 0 ∧ ∀ l, U i l ∈ UniformBounds.coreArithmeticDef_62 k x ^ s) → ∃ i j, i < j ∧ ∃ g, ∀ J, ∃ φ ≠ (0 : K), ∀ O b, MatrixLinearNs1610 k x σ O b → O.valuation φ * valDef_34 O (U j) ^ J ≤ valDef_34 O (U i) ^ J * ht x O ^ g
def TensorLiouvilleNs22 : Prop := ArtinGaloisNs2734 1 fun s a => IsMatrixLinearEqPred1128 fun k K σ _ _ _ _ _ _ D => card σ ≤ s → ∀ (ι : Type) [Fintype ι] (x : ι → K) l u b (J : σ → ι), IsFinrankNeZeroPred10 D s l x u → let y := fun i => x (J i) / x b
  AlgebraicIndependent k y → ∀ j > 0, ∀ t ∈ CombinatoricsGraphNs470 D (l * j), ∀ t' ∈ CombinatoricsGraphNs470 D (l * j), ∃ p ≠ (0 : MvPolynomial σ k), p.totalDegree ≤ a * j ∧ ∀ O, Over k O → O.valuation (aeval y p * (t / t')) ≤ ht y O ^ (a * j)
def IsPolynomialRingsPropPred60 (s : ℕ) (p : ∀ (k K σ : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ], (σ → Derivation k K K) → ∀ M, (Fin M → K) → ℕ → Prop) : Prop :=
  IsMatrixLinearEqPred1128 fun k K σ _ _ _ _ _ _ D => IsAlgClosed k → Uncountable k → Nonempty σ → ∀ M ≤ s, ∀ (x : Fin M → K) l u, 1 ∈ range x → adjoin k (range x) = ⊤ → WittSubspaceNs282 D x → MatrixLinearNs100 k s x → IsFinrankNeZeroPred10 D s l x u → IsPolynomialRingsExistsPred208 D s x →
    p k K σ D M x l
def IsValExistsPred6 : Prop := ArtinGaloisNs2734 2 fun s e => IsPolynomialRingsPropPred60 s fun k K σ _ _ _ _ _ D M x l => ∀ m > 0, m < l → ∀ O b (J : σ → Fin M) π, CoreArithmeticNs1002 k x O b J → MatrixLinearNs1134 O π → polynomialRingsDef_1168 D (l * (2 * s + 1)) O π ∨
  ∃ r ≤ e * (2 * s + 1), ((IsPolynomialRingsExistsPred180 k O fun a => x (J a) / x b) → r = 0) ∧ ∃ g, ArtinGaloisNs636 D (m + 2 * e) (fun O => ht x O ^ (s + 4 * card σ * e)) g ∧
    ∀ u : σ → K, (∀ j, u j ∈ O) → O.valuation (π ^ r * x b ^ (s + 4 * card σ * e) * IsDerivExistsPred14 D u ^ (m + 2 * e)) ≤ O.valuation g
def ArtinGaloisStruct224 : Prop := ArtinGaloisNs2734 2 fun s B => IsPolynomialRingsPropPred60 s fun k K _ _ _ _ _ _ D _ x l => ∀ m < l, ∀ c ≤ s, ∃ ψ ≠ (0 : K), ∃ U : Fin B → K, UniformBounds.coreArithmeticDef_62 k U = IsSubmoduleIffPred18 D m (fun O => ht x O ^ c) ∧ ∀ i, ψ * U i ∈ UniformBounds.coreArithmeticDef_62 k x ^ B
def ArtinGaloisStruct484 : Prop := ∀ s, IsPolynomialRingsPropPred60 s fun k K σ _ _ _ _ _ D M x l => ∀ j, ∀ f : K, (∀ O b (J : σ → Fin M) π, CoreArithmeticNs1002 k x O b J → MatrixLinearNs1134 O π → polynomialRingsDef_1168 D (l * j) O π ∨ f ∈ O) → IsAlgebraic k f
def IsPolynomialRingsLePred174 : Prop := ArtinGaloisNs2734 5 fun s B => IsPolynomialRingsPropPred60 s fun _ _ _ _ _ _ _ _ _ _ _ l => l ≤ B
def IsPolynomialRingsEqPred48 : Prop := ArtinGaloisNs2734 6 fun s B => CoreArithmeticNs1650 s B True ℂ
def IsArtinGaloisIffPred76 : Prop := ArtinGaloisNs2734 7 fun s B => ∀ (k : Type) [Field k] [Algebra ArtinGaloisStruct462 k], ArtinGaloisNs ArtinGaloisStruct462 k → CoreArithmeticNs1650 s B False k
def IsFinrankComputableExistsPred2 : Prop := ∃ C : ℕ → ℕ → ℕ, (∀ n m, C n m ≤ E 100 (n + m)) ∧ ∀ n, ∀ m > 0, (∀ d < n, MatrixLinearNs2814 d m) → IsMatrixLinearEqPred1128 fun k K σ _ _ _ _ _ _ D => ∀ [Algebra ArtinGaloisStruct462 k], ArtinGaloisNs ArtinGaloisStruct462 k → CoreArithmeticNs184 k K → GeneralType k K → card σ = n →
  ∀ μ > 0, ∀ w, ∀ b > 0, w ≤ μ * b → b ^ n < finrank k (CombinatoricsGraphNs470 D w) → ∃ l > 0, l ≤ C n m * μ ∧ ConvexMeasureSitesNs k K l
def AnalyticZeroFree : Prop := ∃ f : ℕ → ℕ → ℕ, (∀ n m, f n m ≤ E (100 ^ 8) (n + m)) ∧ ∀ n, ∀ m > 0, (∀ d < n, MatrixLinearNs2814 d m) → 0 < f n m ∧ MatrixLinearNs2814 n (f n m)
def IsMatrixLinearEqPred862 : Prop := AnalyticZeroFree → ExplicitConstantsForm
end UniformPoints2.W
