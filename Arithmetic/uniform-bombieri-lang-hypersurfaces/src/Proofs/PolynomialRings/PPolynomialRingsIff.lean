import Proofs.PolynomialRings.WArtinGaloisNs2734
import Proofs.PolynomialRings.UniformBoundsMatrixLinearNs556

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.P
open MvPolynomial IntermediateField Set Module
open UniformBounds (MatrixLinearStruct36 IsMatrixLinearEqPred320 IsMatrixLinearEqPred1128 ArtinGaloisNs1316 ArtinGaloisNs1958 MatrixLinearNs556 MatrixLinearRingNs4 IsMvpolyPolyValNeZeroPred MatrixLinearNs1134 ht)
open UniformPoints2.W (AbelianHeightsNs490 ArtinGaloisNs846 ArtinGaloisNs1868)
open SmoothHypersurfaces.EffectiveForm (LinearRecurrenceNatNs8)
open ArtinGaloisNs3042 (polyIdealPrimeDef Over)
open MatrixLinearNs2160.MatrixLinearNs718.J (IsDerivExistsPred14)
open Fintype (card)
open PolynomialRingsNs1080.MatrixLinearNs1998
section IsCombinatoricsGraphIffPred16
variable (k : Type) {K ι κ σ : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq σ]
def IsPolynomialRingsIffPred48 (O : ValuationSubring K) (a : K) : ℕ := sSup {e | ∀ π, MatrixLinearNs1134 O π → O.valuation a ≤ O.valuation π ^ e}
def CombinatoricsGraphNs172 (A : Finset K) (h : σ → K) : Prop := (∀ i, h i ∈ A) ∧ ∃ D, ArtinGaloisNs1316 (k := k) h D ∧ ∀ i a, ArtinGaloisNs846 k A a → ArtinGaloisNs846 k A (D i a)
def Sc (z : ι → K) (p : K) (A : Finset K) (h : σ → K) (η : K) : Prop := CombinatoricsGraphNs172 k A h ∧ η ∈ range z ∧ ∀ O : ValuationSubring K, Over k O → (∀ a ∈ A, a ∈ O) →
  O.valuation η = ht z O ∧ ((∀ i, O.valuation (h i) = 1) → O.valuation η = 1 ∧ O.valuation p = 1)
variable (σ) in
def MatrixLinearNs2200 (z : ι → K) (p : K) (Ξ : Set K) : Prop := ∀ O : ValuationSubring K, Over k O → ∃ (A : Finset K) (h : σ → K) (η : K), ↑A ⊆ Ξ ∧ (∀ a ∈ A, a ∈ O) ∧ Sc k z p A h η
def IsPolynomialRingsNeZeroPred2 (O : ValuationSubring K) (h : σ → K) : Prop := ∃ (i : σ) (y : σ → K), IsMvpolyPolyValNeZeroPred k O y i ∧ y i = h i ∧ ∀ j ≠ i, y j = h j ^ IsPolynomialRingsIffPred48 O (h i) / h i ^ IsPolynomialRingsIffPred48 O (h j)
def PolynomialRingsNs712 (n s : ℕ) (Λ : ℕ → Submodule k K) (x : ι → K) : Prop := (∀ i j, Λ i * Λ j ≤ Λ (i + j)) ∧ (∃ u ≠ 0, ∀ i, u * x i ∈ Λ 1) ∧ 1 ∈ Λ 0 ∧ ∀ j > 0, (Λ j).FG ∧ finrank k (Λ j) ≤ (s * j) ^ n
variable {k} (D : σ → Derivation k K K) (μ : ValuationSubring K → ℕ)
def MatrixLinearNs298 (O : ValuationSubring K) (m : ℕ) (g : K) (γ : O.ValueGroup) : Prop := ∀ π, MatrixLinearNs1134 O π → ArtinGaloisNs1958 D O m (g * π ^ (m - m ⌈/⌉ μ O)) γ
def coeffSumDef_2 (z : ι → K) (m c : ℕ) : Submodule k K := Submodule.span k {g | MatrixLinearNs556 D μ m (fun O => ht z O ^ c) g}
def IsPolynomialRingsExistsPred208 (c : ℕ) (z : ι → K) : Prop := ∀ m > 0, coeffSumDef_2 D μ z m c ≠ ⊥
def ContainsSpecialLinear (l : ℕ) (z : ι → K) : Prop := 0 < l ∧ ∃ u ≠ 0, MatrixLinearNs556 D μ l (fun O => (ht z O)⁻¹) u
variable (k) in
def CoreArithmeticNs1002 (s : ℕ) (x : ι → K) (O : ValuationSubring K) (b : ι) (J : σ → ι) : Prop := let y := fun a => x (J a) / x b
  MatrixLinearNs1610 k x σ O b ∧ (IsPolynomialRingsExistsPred180 k O y ∧ μ O = 1 ∨ μ O ≤ s ∧ range y ⊆ range x ∧ ∃ i, IsMvpolyPolyValNeZeroPred k O y i)
def WittSubspaceNs282 (s : ℕ) (z : κ → K) (x : ι → K) : Prop := (∀ O, Over k O → ∃ e, O.valuation e * ht z O = ht x O ∧ ∀ O', Over k O' → O'.valuation e * ht z O' ≤ ht x O') ∧
  ∀ m c g, (∀ O b (J : σ → ι), CoreArithmeticNs1002 k μ s x O b J → MatrixLinearNs298 D μ O m g (ht z O ^ c)) → g ∈ coeffSumDef_2 D μ z m c
end IsCombinatoricsGraphIffPred16

def IsValProdIffPred : Prop := IsMatrixLinearEqPred1128 fun k K σ _ _ _ _ _ _ D => ∀ μ O (h : σ → K) D' m g (e : K), MatrixLinearRingNs4 k O → ArtinGaloisNs1316 (k := k) h D' → (∀ i, h i ∈ O) → e ≠ 0 → let G := g * ((∏ i, h i) / IsDerivExistsPred14 D h) ^ m / e
  (¬ IsPolynomialRingsNeZeroPred2 k O h → G ∈ O → MatrixLinearNs298 D μ O m g (O.valuation e)) ∧ (IsPolynomialRingsNeZeroPred2 k O h → (∀ i c, O.valuation (h i * D' i c) ≤ O.valuation c) ∧
    (MatrixLinearNs298 D μ O m g (O.valuation e) ↔ G ∈ O ∧ (G ≠ 0 → m ⌈/⌉ μ O ≤ IsPolynomialRingsIffPred48 O G)))
def ValStruct44 : Prop := IsMatrixLinearEqPred320 fun k K σ _ _ _ _ _ => ∀ A (h : σ → K) O O' (r r' : ℕ), CombinatoricsGraphNs172 k A h → (∀ a ∈ A, a ∈ O ∧ a ∈ O') → IsPolynomialRingsNeZeroPred2 k O h → IsPolynomialRingsNeZeroPred2 k O' h →
  (∀ G, ArtinGaloisNs846 k A G → O.valuation G < 1 → O'.valuation G < 1) → (∀ i, r * IsPolynomialRingsIffPred48 O (h i) ≤ r' * IsPolynomialRingsIffPred48 O' (h i)) → ∀ G ≠ 0, ArtinGaloisNs846 k A G → r * IsPolynomialRingsIffPred48 O G ≤ r' * IsPolynomialRingsIffPred48 O' G
def IsFinrankNcardValLePred : Prop := IsMatrixLinearEqPred320 fun k K σ _ _ _ _ _ => ∀ A (h : σ → K), CombinatoricsGraphNs172 k A h →
  ((fun O : ValuationSubring K => {G | ArtinGaloisNs846 k A G ∧ O.valuation G < 1}) '' {O | (∀ a ∈ A, a ∈ O) ∧ IsPolynomialRingsNeZeroPred2 k O h}).encard ≤ (2 ^ card σ * finrank (adjoin k (range h)) K : ℕ)
def IsValProdEqPred : Prop := IsMatrixLinearEqPred1128 fun k K σ _ _ _ _ _ _ D => ∀ μ (ι : Type) [Fintype ι] (z : ι → K) p A (h : σ → K) η, Sc k z p A h η → (∀ O, ArtinGaloisNs1868 k σ A O → IsPolynomialRingsExistsPred180 k O h ∧ ((∀ i, O.valuation (h i) = 1) ∨ IsPolynomialRingsNeZeroPred2 k O h)) ∧
  ∀ m c g, (∀ O, ArtinGaloisNs1868 k σ A O → MatrixLinearNs298 D μ O m g (ht z O ^ c) ∧ ((∀ i, O.valuation (h i) = 1) → μ O = 1)) → ArtinGaloisNs846 k A (g * ((∏ i, h i) / IsDerivExistsPred14 D h) ^ m / η ^ c)
def IsComputableSumExistsPred : Prop := ∀ F : ℕ → ℕ, Computable F → LinearRecurrenceNatNs8 fun s T => ∀ (ι : Type) (col : ι → Fin s) (v : ι → Fin s → ℕ), ∃ N, s ≤ N ∧ F N ≤ T ∧
  ∀ i, ∑ a, v i a ≤ F N → ∃ j, col j = col i ∧ v j ≤ v i ∧ ∑ a, v j a ≤ N
def IsValExistsPred60 : Prop := LinearRecurrenceNatNs8 fun s C => IsSubmodulePropPred4 fun k K σ ι _ _ _ _ _ _ D ξ => ∀ μ (κ : Type) [Fintype κ] (z : κ → K) p, card ι + card κ ≤ s → 1 ∈ range z → range z ⊆ range ξ → MatrixLinearNs2200 k σ z p (range ξ) →
  (∀ A (h : σ → K) η O, ↑A ⊆ range ξ → Sc k z p A h η → (∀ a ∈ A, a ∈ O) → (ArtinGaloisNs1868 k σ A O → (∀ i, O.valuation (h i) = 1) → μ O = 1) ∧ (IsPolynomialRingsNeZeroPred2 k O h → ∀ i, μ O * IsPolynomialRingsIffPred48 O (h i) ≤ s)) →
    ∃ M ≤ C, ∃ x : Fin M → K, range ξ ⊆ range x ∧ AbelianHeightsNs490 k ξ C x ∧ WittSubspaceNs282 D μ s z x

def IsPolynomialRingsLePred52 : Prop := LinearRecurrenceNatNs8 fun s a => IsMatrixLinearEqPred1128 fun k K σ _ _ _ _ _ _ _ => ∀ (ι : Type) [Fintype ι] (x : ι → K) Λ, card σ ≤ s → 1 ∈ range x → PolynomialRingsNs712 k (card σ) s Λ x →
  (∀ b (J : σ → ι), let y := fun i => x (J i) / x b; AlgebraicIndependent k y → ∀ j > 0, ∀ t ∈ Λ j, ∀ t' ∈ Λ j, ∃ p ≠ (0 : MvPolynomial σ k), p.totalDegree ≤ a * j ∧
    ∀ O, Over k O → O.valuation (aeval y p * (t / t')) ≤ ht y O ^ (a * j)) ∧ (adjoin k (range x) = ⊤ → MatrixLinearNs100 k a x ∧ (card ι ≤ s → ∀ j ≤ s, 0 < j → ∀ (V : Submodule k K), ∀ φ ≠ (0 : K),
      (∀ g ∈ V, φ * g ∈ Λ j) → ∃ ψ ≠ (0 : K), ∃ U : Fin a → K, UniformBounds.coreArithmeticDef_62 k U = V ∧ ∀ i, ψ * U i ∈ UniformBounds.coreArithmeticDef_62 k x ^ a))
def IsPolynomialRingsNeZeroPred24 : Prop := IsMatrixLinearEqPred1128 fun _ K σ _ _ _ _ _ _ D => ∀ μ (ι : Type) [Fintype ι] (x : ι → K) b (y u : σ → K) i m c, x b ≠ 0 → (∀ j, y j ∈ range fun l => x l / x b) → (∀ j ≠ i, u j ∈ range fun l => x l / x b) →
  IsDerivExistsPred14 D y ≠ 0 → ∀ g ∈ coeffSumDef_2 D μ x m c, x b ^ (c + 4 * card σ) * IsDerivExistsPred14 D y ^ (m + 1) * IsDerivExistsPred14 D (Function.update u i (g / (x b ^ c * IsDerivExistsPred14 D y ^ m))) ∈ coeffSumDef_2 D μ x (m + 2) (c + 4 * card σ)
def IsPolynomialRingsExistsPred366 : Prop := IsMatrixLinearEqPred1128 fun k K σ _ _ _ _ _ _ D => ∀ μ (ι : Type) [Fintype ι] (x : ι → K) O b (J : σ → ι) π m c e g, let w := IsDerivExistsPred14 D fun a => x (J a) / x b
  1 ∈ range x → MatrixLinearNs1610 k x σ O b → (IsPolynomialRingsExistsPred180 k O fun a => x (J a) / x b) → MatrixLinearNs1134 O π → g ∈ coeffSumDef_2 D μ x m c → O.valuation (π ^ (e + 1) * x b ^ c * w ^ m) ≤ O.valuation g →
    ∃ g' ∈ coeffSumDef_2 D μ x (m + 2) (c + 4 * card σ), O.valuation (π ^ e * x b ^ (c + 4 * card σ) * w ^ (m + 2)) ≤ O.valuation g'
def IsPolynomialRingsPropPred60 (s : ℕ) (p : ∀ (k K σ : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ], (σ → Derivation k K K) → (ValuationSubring K → ℕ) → ∀ M, (Fin M → K) → ℕ → ℕ →
    (ValuationSubring K → K → Prop) → Prop) : Prop :=
  IsMatrixLinearEqPred1128 fun k K σ _ _ _ _ _ _ D => IsAlgClosed k → Nonempty σ → ∀ μ (κ : Type) [Fintype κ] (z : κ → K), ∀ M ≤ s, ∀ c ≤ s, ∀ (x : Fin M → K) l l', 1 ∈ range x → adjoin k (range x) = ⊤ → WittSubspaceNs282 D μ s z x → MatrixLinearNs100 k s x →
    AbelianHeightsNs490 k z c x → IsPolynomialRingsExistsPred208 D μ c z → ContainsSpecialLinear D μ l' z → (∀ j > 0, (coeffSumDef_2 D μ z (l * j) (2 * c * j)).FG ∧ finrank k (coeffSumDef_2 D μ z (l * j) (2 * c * j)) ≤ (s * j) ^ card σ) → 0 < l →
      p k K σ D μ M x l c fun O π => ∀ j, ∀ t ∈ coeffSumDef_2 D μ z (l * j) (2 * c * j), MatrixLinearNs298 D μ O (l * j) t (O.valuation π ^ j * ht z O ^ (2 * c * j))
def IsValExistsPred6 : Prop := LinearRecurrenceNatNs8 fun s e => IsPolynomialRingsPropPred60 s fun k K σ _ _ _ _ _ D μ M x l c Γ => ∀ m > 0, m < l → ∀ O b (J : σ → Fin M) π, CoreArithmeticNs1002 k μ s x O b J → MatrixLinearNs1134 O π → Γ O π ∨
  ∃ r ≤ (e + 1) * (2 * s + 3), ((IsPolynomialRingsExistsPred180 k O fun a => x (J a) / x b) → μ O = 1 → r = 0) ∧ ∃ g ∈ coeffSumDef_2 D μ x (m + 2 * e) (c + 4 * card σ * e), ∀ u : σ → K, (∀ j, u j ∈ O) →
    O.valuation (π ^ r * x b ^ (c + 4 * card σ * e) * IsDerivExistsPred14 D u ^ (m + 2 * e)) ≤ O.valuation (g * π ^ (m + 2 * e - (m + 2 * e) ⌈/⌉ μ O))
def ArtinGaloisStruct484 : Prop := ∀ s, IsPolynomialRingsPropPred60 s fun k K σ _ _ _ _ _ _ μ M x _ _ Γ => ∀ f : K, (∀ O b (J : σ → Fin M) π, CoreArithmeticNs1002 k μ s x O b J → MatrixLinearNs1134 O π → Γ O π ∨ f ∈ O) → IsAlgebraic k f
def IsPolynomialRingsLePred174 : Prop := LinearRecurrenceNatNs8 fun s B => IsPolynomialRingsPropPred60 s fun _ _ _ _ _ _ _ _ _ _ _ _ l _ _ => l ≤ B
def PolynomialRingsNs2228 (s l : ℕ) {k K σ ι : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype ι] (D : σ → Derivation k K K) (μ : ValuationSubring K → ℕ) (z : ι → K) (p : K) : Prop :=
  ContainsSpecialLinear D μ l z ∧ IsPolynomialRingsExistsPred208 D μ s z ∧ (∀ j > 0, (coeffSumDef_2 D μ z (l * j) 0).FG ∧ finrank k (coeffSumDef_2 D μ z (l * j) 0) ≤ (s * j) ^ card σ) ∧ ∀ O, (∀ i, z i ∈ O) → O.valuation p = 1 → μ O = 1
def IsMvpolyPolyNeZeroPred44 : Prop := LinearRecurrenceNatNs8 fun s B => IsSubmodulePropPred4 fun k K σ ι _ _ _ _ _ _ D ξ => IsAlgClosed k → Nonempty σ → ∀ μ (κ : Type) [Fintype κ] (z : κ → K) p l, card ι + card κ ≤ s → 1 ∈ range z → range z ⊆ range ξ →
  (∀ i, ξ i ≠ 0) → AbelianHeightsNs490 k z s ξ → MatrixLinearNs2200 k σ z p (range ξ) → PolynomialRingsNs2228 s l D μ z p → l ≤ B

def LinearRecurrenceNs142 {L : Type} [Field L] [Algebra ℂ L] {n M b : ℕ} (r : ℕ) (a : Fin b → Fin b → Fin M) (h : Fin b → Fin n → Fin b) (η : Fin b → Option (Fin (n + 1))) (R : Fin b → Fin b → MvPolynomial (Option (Fin n)) ℂ)
    (V : Fin b → Fin b → Fin n → MvPolynomial (Fin b) ℂ) (Q : (Fin b → Fin b) → Fin b → MvPolynomial (Fin b) ℂ) (z : Fin (n + 1) → L) (p : L) (ξ : Fin M → L) : Prop :=
  (∀ i, ξ i ≠ 0) ∧ (∀ w : Fin b → Fin b, ∑ c, (ξ (a c (w c)))⁻¹ * aeval (fun c => (ξ (a c (w c)))⁻¹) (Q w c) = 1) ∧ ∀ c, let e := (η c).elim 1 z; let β := (∏ i, ξ (a c (h c i))) ^ r
    (∀ o : Option (Fin (n + 1)), ∃ l, ξ (a c l) * e = o.elim 1 z) ∧ (∃ l, ξ (a c l) = β * e) ∧ (∃ l, ξ (a c l) * p = β) ∧ ∀ l, let y := fun o : Option (Fin n) => ξ (a c (o.elim l (h c)))
      aeval y (R c l) = 0 ∧ aeval y (pderiv none (R c l)) ≠ 0 ∧ ∀ i, aeval y (pderiv (some i) (R c l)) + aeval (ξ ∘ a c) (V c l i) * aeval y (pderiv none (R c l)) = 0
def PolynomialRingsNs1156 (b : ℕ) {n : ℕ} (P p : MvPolynomial (Fin (n + 1)) ℂ) : Prop := ∃ M ≤ b, ∃ r ≤ b, ∃ (A : Option (Fin M) → MvPolynomial (Fin (n + 1)) ℂ) (a : Fin b → Fin b → Fin M) (h : _) (η : _) (R : _) (V : _) (Q : _),
  (∀ o, (A o).totalDegree ≤ b) ∧ (∀ c l, (R c l).totalDegree ≤ b ∧ ∀ i, (V c l i).totalDegree ≤ b) ∧ (∀ w c, (Q w c).totalDegree ≤ b) ∧ (∃ z, eval z P = 0 ∧ eval z (A none) ≠ 0) ∧
    ∀ z ξ, eval z P = 0 → eval z (A none) ≠ 0 → (∀ i, eval z (A none) * ξ i = eval z (A (some i))) → LinearRecurrenceNs142 r a h η R V Q z (eval z p) ξ
def IsMvpolyPolyExistsPred20 : Prop := IsMatrixLinearEqPred1128 fun k K σ _ _ _ _ _ _ _ => ∀ N (z : Fin N → K) (p : MvPolynomial (Fin N) k), adjoin k (range z) = ⊤ → (∀ i, z i ≠ 0) → aeval z p ≠ 0 → ∃ 𝒜 : Finset (Finset K),
  (∀ O, Over k O → ∃ A ∈ 𝒜, ∀ a ∈ A, a ∈ O) ∧ ∀ A ∈ 𝒜, ∃ (h : σ → K) (D : _) (e : ℕ), ∃ η ∈ insert 1 (range z), ArtinGaloisNs1316 (k := k) h D ∧
    ∀ a ∈ range h ∪ image2 (fun i a => D i a) univ A ∪ (· / η) '' insert 1 (range z) ∪ {(∏ i, h i) ^ e * η, (∏ i, h i) ^ e / aeval z p}, a ∈ Algebra.adjoin k (A : Set K)
def IsArtinGaloisEqPred2076 (q : ∀ {n : ℕ}, MvPolynomial (Fin (n + 1)) ℂ → MvPolynomial (Fin (n + 1)) ℂ → Prop) {n : ℕ} (P p : MvPolynomial (Fin (n + 1)) ℂ) : Prop :=
  Irreducible P → (∃ z, eval z P = 0 ∧ eval z p ≠ 0 ∧ ∀ i, z i ≠ 0) → q P p
def IsMvpolyPolyIrredExistsPred2 : Prop := ∀ n (P p : MvPolynomial (Fin (n + 1)) ℂ), ∃ b, IsArtinGaloisEqPred2076 (PolynomialRingsNs1156 b) P p
def IsMvpolyPolyIrredEqPred : Prop := ∀ (Γ : CoreArithmeticNs2664) b n (P p : ∀ a, MvPolynomial (Fin (n a + 1)) ℂ), PolynomialRingsNs1072 Γ b → PolynomialRingsNs1072 Γ n → CoreArithmeticNs1462 Γ P → CoreArithmeticNs1462 Γ p → PolynomialRingsNs1076 Γ fun a => IsArtinGaloisEqPred2076 (PolynomialRingsNs1156 (b a)) (P a) (p a)
def IsMvpolyPolyIrredExistsPred : Prop := LinearRecurrenceNatNs8 fun s c => ∀ n ≤ s, ∀ P p : MvPolynomial (Fin (n + 1)) ℂ, P.totalDegree ≤ s → p.totalDegree ≤ s → ∃ b ≤ c, IsArtinGaloisEqPred2076 (PolynomialRingsNs1156 b) P p
def MvpolyPolyIdealStruct86 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] n b (z : Fin (n + 1) → K) P p, IsTranscendenceBasis ℂ (z ∘ Fin.succ) → adjoin ℂ (range z) = ⊤ → polyIdealPrimeDef ℂ z = Ideal.span {P} → PolynomialRingsNs1156 b P p →
  ∃ M ≤ b, ∃ ξ : Fin M → K, (∀ i, ξ i ≠ 0) ∧ AbelianHeightsNs490 ℂ z b ξ ∧ MatrixLinearNs2200 ℂ (Fin n) (Option.elim · 1 z) (aeval z p) (range ξ)
def IsPolynomialRingsEqPred48 : Prop := LinearRecurrenceNatNs8 fun s B => ∀ (K : Type) [Field K] [Algebra ℂ K], ∀ n ≤ s, ∀ (z : Fin (n + 1) → K) D μ (p : MvPolynomial (Fin (n + 1)) ℂ) l, 0 < n → ArtinGaloisNs1316 (k := ℂ) (z ∘ Fin.succ) D → z 0 ≠ 0 →
  adjoin ℂ (range z) = ⊤ → (∃ P ≠ (0 : MvPolynomial _ ℂ), P.totalDegree ≤ s ∧ aeval z P = 0) → p.totalDegree ≤ s → aeval z p ≠ 0 → PolynomialRingsNs2228 s l D μ z (aeval z p) → l ≤ B
end UniformPoints2.P
