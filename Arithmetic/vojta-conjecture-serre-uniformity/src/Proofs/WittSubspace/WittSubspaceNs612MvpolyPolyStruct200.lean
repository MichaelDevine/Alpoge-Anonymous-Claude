import Proofs.WittSubspace.WittSubspaceNs60Specialize
import Proofs.WittSubspace.WittSubspaceNs612DescentMvpolyPolyIdeal

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 WittSubspaceNs70
open AbcStatement (ht)
open Arithmetic2.V.WittSubspaceNs60 (specialize WittSubspaceNs468 AbelianHeightsStateNs CoreArithmeticNs596)

structure MvpolyPolyStruct200 {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k B : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F) (τ : α ⊕ β → ℝ) (M : 𝓞 F) :
    Prop where
  IsLogPrimeEqPred : mvpolyPolyIdealDef_30 B F ≤ ρ * J
  small : ∀ g, logHeightFinrankDef_2 (c g) ≤ ρ * J
  size : ∀ l, logHeightFinrankDef_2 (z l) ≤ τ l * J ∧ τ l ≤ k
  artin_galois_ne_zero_of_matrix_det_lem : abelianHeightsDef_36 c (z ∘ .inl) den ≠ 0
  rel : ∀ l, abelianHeightsDef_36 c (z ∘ .inl) den * z (.inr l) = abelianHeightsDef_36 c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ logNorm M ≤ k * J

def MvpolyPolyCoeffStruct64 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k → ∃ ρ > (0 : ℝ), ∃ B : ℕ,
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), mvpolyPolyIdealDef_30 B F ≤ ρ * J → (∀ l, logHeightFinrankDef_2 (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, logHeightFinrankDef_2 ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm (z (u j)) / J)) → M ≠ 0 → logNorm M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* WittSubspaceNs46 p), IsUnit (σ M) ∧ k < p ∧
      IsMvpolyPolyPropPred136 p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (r i)) u g τ γ

def WittSubspaceNs1034 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k a a' κ E : ℕ), 0 < n → ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B : ℕ,
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    MvpolyPolyStruct200 den num k B ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ a * logNorm (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittSubspaceNs46 p), k < p → IsUnit (s M) →
      coeffDef_64 p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      WittSubspaceNs468 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    CoreArithmeticNs596 κ (r * J) fun i => z (.inl (e i))

def WittSubspaceNs344 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k κ : ℕ), 0 < n → 0 < k →
  ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    MvpolyPolyStruct200 den num k B ρ J c z τ M → 0 ≤ γ' → (γ' + 1 / k) * J ≤ logNorm (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittSubspaceNs46 p), k < p → IsUnit (s M) →
      AbelianHeightsStateNs p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    CoreArithmeticNs596 κ (r * J) fun i => z (.inl (e i))

def WittSubspaceStruct234 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : 𝓞 F) (X : ℝ), g ≠ 0 → 2 * finrankLogDef_14 F ≤ X →
  ∃ a : 𝓞 F, logHeightFinrankDef_2 a ≤ X + 1 ∧ X - 1 ≤ logNorm (1 + a * g)

def WittSubspaceStruct220 : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ δ : 𝓞 F, δ ≠ 0 ∧ logHeightFinrankDef_2 δ ≤ 3 * finrankLogDef_14 F ∧
  ∀ x : F, (∀ y : 𝓞 F, ∃ m : ℤ, Algebra.trace ℚ F (x * y) = m) → ∃ x' : 𝓞 F, (x' : F) = δ * x

def MatrixDetLogStruct6 : Prop := ∀ (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L → (∀ i, logHeightFinrankDef_2 (y i) ≤ Y) →
    L + Y + C * finrankLogDef_14 F ≤ Real.log w → (∀ c : μ → 𝓞 F, (∀ i, logHeightFinrankDef_2 (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      logHeightFinrankDef_2 (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L + C * finrankLogDef_14 F ∧
      logHeightFinrankDef_2 (t b) ≤ 2 * Real.log w ∧ logHeightFinrankDef_2 (v b i) ≤ 2 * Real.log w

abbrev MvpolyPolyAbsStruct (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 3 ⊕ μ ⊕ μ × μ × Bool

def mvpolyPolyAbsDef_8 {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R) (num : β → MvPolynomial α R) (e : σ → α)
    (E : ℕ) (mon : μ → σ →₀ ℕ) : β ⊕ Unit ⊕ μ × μ → MvPolynomial (MvpolyPolyAbsStruct α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl _) => X (.inr (.inl 1)) - (1 + X (.inr (.inl 0)) * rename (.inl ∘ .inl) den ^ E)
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 2)) * X (.inr (.inr (.inr (b, i, false)))))

def IsAbsPropPred38 {α β μ : Type} (u : α) : ℕ → MvpolyPolyAbsStruct α β μ
  | 0 => .inr (.inl 1)
  | 1 => .inl (.inl u)
  | _ => .inr (.inl 2)

def IsAbsPropPred4 (a G : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => a
  | _ => G

def ArtinGaloisNs2402 : Prop := ∀ (N n k a a' κ E : ℕ), 0 < n → ∃ c₀ : ℕ, ∀ G : ℕ, ∃ k₀ : ℕ, ∀ k' ≥ k₀,
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (WittSubspaceNs46 p)) (num : β → MvPolynomial α (WittSubspaceNs46 p)) (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ)
    (τ : MvpolyPolyAbsStruct α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N → Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) → WittSubspaceNs468 p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    c₀ * t ≤ γ 0 → γ' ≤ γ 1 → c₀ * t + (a' + G) * s ≤ γ 2 → ∀ x : MvpolyPolyAbsStruct α β μ → WittSubspaceNs46 p,
      IsMvpolyPolyPropPred136 p n 3 k' x (mvpolyPolyAbsDef_8 den num e E mon) (IsAbsPropPred38 u) (IsAbsPropPred4 a G) τ γ →
      (eval (fun l => x (.inl (.inl l))) den * (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0

def InfPlaceFinPlaceFinrankStruct12 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ζ : Type) [Fintype ζ] (z : ζ → F) (ν : ℝ),
  ∑ i, ht (z i) + 2 * finrankLogDef_14 F ≤ ν → ∃ (n : Bool → 𝓞 F) (w : Bool → ζ → 𝓞 F),
    (∀ s, n s ≠ 0 ∧ logHeightFinrankDef_2 (n s) ≤ ν ∧ ∀ i, (w s i : F) = n s * z i ∧ logHeightFinrankDef_2 (w s i) ≤ ν) ∧
    (∀ v : InfinitePlace F, (∀ i, v (z i) ≤ 1) → ν - 2 ≤ Real.log (v (n true : F))) ∧
    ∀ S : Finset (FinitePlace F), (∀ v ∈ S, ∀ i, v (z i) ≤ 1) →
      ∑ v ∈ S, -Real.log (v (n false : F)) ≤ finrank ℚ F * (2 * finrankLogDef_14 F)

def InfPlaceCardSumStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (φ : Type) [Fintype φ] (x : φ → F),
  ∃ y : φ → 𝓞 F, (∀ f, logHeightFinrankDef_2 (y f) ≤ (Fintype.card φ + 2) * finrankLogDef_14 F) ∧
    ∀ (v : InfinitePlace F) f, v (x f) ≤ v (∑ f', y f' * x f')

def FinPlaceCardSumStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (φ : Type) [Fintype φ] (x : φ → F),
  ∃ (g : φ → 𝓞 F) (U M μ : 𝓞 F), U ≠ 0 ∧ M ≠ 0 ∧ logHeightFinrankDef_2 M ≤ 4 * finrankLogDef_14 F ∧
    (∀ a ∈ U :: μ :: (Finset.univ.toList.map g), logHeightFinrankDef_2 a ≤ ∑ f, ht (x f) + (Fintype.card φ + 5) * finrankLogDef_14 F) ∧
    (M : F) = U * (∑ f, g f * x f + μ) ∧ ∀ (w : FinitePlace F) f, w (U * x f) ≤ 1

def WittSubspaceNs50 : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (A : ℕ) (C : ℝ), ∃ N : ℕ,
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), finrankLogDef_14 F ≤ J → (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ logHeightFinrankDef_2 (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ logHeightFinrankDef_2 (w f s i) ≤ ν) ∧
      (∀ f, logHeightFinrankDef_2 (y f) ≤ ν' ∧ logHeightFinrankDef_2 (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧ logHeightFinrankDef_2 U ≤ N * J ∧ M ≠ 0 ∧
      logHeightFinrankDef_2 M ≤ N * finrankLogDef_14 F ∧ logHeightFinrankDef_2 μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      ν' + A * ν + infPlaceFinPlaceDef_2 β a b / finrank ℚ F ≤ logNorm U + N * finrankLogDef_14 F

def IsWittSubspaceExistsPred128 : Prop := WittSubspaceStruct50 → (∃ B, IsWittSubspaceEqPred1580 B) → MvpolyPolyCoeffStruct64
def WittSubspaceNs466 : Prop := InfPlaceIdealNormIdealStruct10 → WittSubspaceStruct234
def WittSubspaceNs366 : Prop := InfPlaceIdealNormIdealStruct18 → WittSubspaceStruct220
def IsWittSubspaceEqPred972 : Prop := WittSubspaceStruct220 → InfPlaceStruct2 → MatrixDetLogStruct6
def IsWittSubspaceEqPred422 : Prop := PolynomialRingsNs54 → ArtinGaloisNs2402
def IsWittSubspaceEqPred1032 : Prop := WittSubspaceStruct50 → WittSubspaceNs60.InfPlaceFinrankLogStruct4 → WittSubspaceNs60.MvpolyPolyCoeffStruct58 → MvpolyPolyCoeffStruct64 → ArtinGaloisNs2402 →
  WittSubspaceStruct234 → MatrixDetLogStruct6 → WittSubspaceNs1034
def IsWittSubspaceEqPred1308 : Prop := WittSubspaceStruct50 → WittSubspaceNs60.IsWittMvpolyPolyExistsPred38 → WittSubspaceNs60.MvpolyPolyCoeffStruct58 → WittSubspaceNs1034 → WittSubspaceNs344
def WittSubspaceNs222 : Prop := InfPlaceIdealNormIdealStruct18 → InfPlaceFinPlaceFinrankStruct12
def IsWittSubspaceEqPred912 : Prop := InfPlaceIdealNormIdealStruct10 → InfPlaceCardSumStruct
def WittSubspaceNs1024 : Prop := InfPlaceIdealNormIdealStruct10 → InfPlaceIdealNormIdealStruct18 → FinPlaceCardSumStruct
def IsWittSubspaceEqPred1332 : Prop := InfPlaceFinPlaceFinrankStruct12 → InfPlaceCardSumStruct → FinPlaceCardSumStruct → WittSubspaceNs50
def IsWittSubspaceEqPred830 : Prop := WittSubspaceStruct50 → WittSubspaceNs60.InfPlaceFinrankLogStruct4 → WittSubspaceNs344 → WittSubspaceNs50 → WittSubspaceNs60.IsNatDegExistsPred6 →
  WittSubspaceNs60.ArtinGaloisHomogenizeNs → WittSubspaceNs136 → IsMvpolyPolyIdealLtPred2 (· = 1)

end Arithmetic2.AllDegreesForm.WittSubspaceNs612
