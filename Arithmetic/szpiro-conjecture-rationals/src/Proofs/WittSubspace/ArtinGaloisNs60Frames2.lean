module
public import Proofs.WittSubspace.VAbelianHeights608

@[expose] public section

noncomputable section
namespace Arithmetic2.V.ArtinGaloisNs60
open NumberField Height Module AbcStatement MvPolynomial

structure Frames2 (P : Pair) : Type 1 where
  B : Type
  [fintype : Fintype B]
  u : B → Fin P.n → P.K
  ne_zero : ∀ β i, u β i ≠ 0
  matrix_linear_ne_zero_lem_274 : ∀ β, P.matrixDetDef_90 (u β) ≠ 0

attribute [instance] Frames2.fintype

def tensorLiouvilleDef_6 (P : Pair) {F : Type} [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F) : ℝ :=
  logHeight (fun i => z.val (P.x i)) / finrank ℚ F

def IsMvpolyPolyPropPred186 {γ σ L : Type} [CommRing L] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (h : MvPolynomial (γ ⊕ σ) ℤ)
    (c : γ → L) (v : σ → L) : Prop :=
  (∀ f ∈ I, aeval (Sum.elim c v) f = 0) ∧ aeval (Sum.elim c v) h ≠ 0

def MvpolyPolyIdealStruct56 {γ σ : Type} (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (h : MvPolynomial (γ ⊕ σ) ℤ) (s : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (c : γ → L) (v : σ → L), IsMvpolyPolyPropPred186 I h c v →
    ∀ T : Fin s → σ, ¬ AlgebraicIndependent (IntermediateField.adjoin ℚ (Set.range c)) (v ∘ T)

def Dominates {γ σ K : Type} [CommRing K] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (e : σ → K) : Prop :=
  ∀ f : MvPolynomial σ ℤ, rename Sum.inr f ∈ I ↔ aeval e f = 0

namespace Frames2
variable {P : Pair} (𝒰 : Frames2 P)

abbrev WittSubspaceNs16 : Type := Fin (P.M + 1) ⊕ (𝒰.B × Fin P.n) ⊕ 𝒰.B

def gen : 𝒰.WittSubspaceNs16 → P.K := Sum.elim P.x (Sum.elim (fun q => 𝒰.u q.1 q.2) fun β => P.matrixDetDef_90 (𝒰.u β))

def IsMvpolyPolyLogHeightExistsPred58 (ε ρ : ℝ) {F : Type} [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F) : Prop :=
  1 + Real.log |(discr F : ℝ)| ≤ ρ * tensorLiouvilleDef_6 P z ∧ ∃ a b, ε * logHeight (fun i => z.val (P.x i)) <
    infPlaceFinPlaceDef_4 (fun β => z.val (P.matrixDetDef_90 (𝒰.u β))) (fun β i => z.val (𝒰.u β i)) a b

def IsMvpolyPolyPropPred160 (𝒟 : Set ℕ) (ε : ℝ) {γ : Type} (I : Ideal (MvPolynomial (γ ⊕ 𝒰.WittSubspaceNs16) ℤ))
    (h : MvPolynomial (γ ⊕ 𝒰.WittSubspaceNs16) ℤ) : Prop :=
  ∃ G : Finset P.K, ∀ d ∈ 𝒟, ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (z : CoreArithmeticNs62 P.K F) (c : γ → F), (∀ g ∈ G, g ∈ z.A) → (∀ j, ht (c j) ≤ ρ * tensorLiouvilleDef_6 P z) →
      IsMvpolyPolyPropPred186 I h c (fun i => z.val (𝒰.gen i)) → ¬ 𝒰.IsMvpolyPolyLogHeightExistsPred58 ε ρ z

def MvpolyPolyIdealStruct78 (𝒟 : Set ℕ) (ε : ℝ) (s : ℕ) : Prop :=
  ∀ (γ : Type) [Fintype γ] (I : Ideal (MvPolynomial (γ ⊕ 𝒰.WittSubspaceNs16) ℤ)) (h : MvPolynomial (γ ⊕ 𝒰.WittSubspaceNs16) ℤ),
    MvpolyPolyIdealStruct56 I h s → 𝒰.IsMvpolyPolyPropPred160 𝒟 ε I h
end Frames2

def SumStruct46 : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ : Type) [Fintype τ] (y : τ → K) (E : Finset K),
  (∀ f ∈ E, f ∈ IntermediateField.adjoin ℚ (Set.range y)) → ∃ (G : Finset K) (C : ℝ), 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 K F), (∀ g ∈ G, g ∈ z.A) →
      ∀ f ∈ E, ht (z.val f) ≤ C * (1 + ∑ i, ht (z.val (y i)))

def WittSubspaceNs512 : Prop := ∀ (F : Type) [Field F] [NumberField F] (M : ℕ) (y : Fin (M + 1) → F), y 0 = 1 →
  ∀ i, logHeight₁ (y i) ≤ logHeight y

def InfPlaceFinPlaceLogHeightStruct4 : Prop := ∀ (F B τ : Type) [Field F] [NumberField F] [Fintype B] (j : B → F) (u : B → τ → F)
  (a : InfinitePlace F → B) (b : FinitePlace F → B), infPlaceFinPlaceDef_4 j u a b ≤ ∑ β, logHeight₁ (j β)

def IsFinrankExistsPred114 : Prop := ∀ (F B B' τ τ' η : Type) [Field F] [NumberField F] [Finite B] [Finite B'] [Finite τ]
  [Fintype η] (j : B → F) (u : B → τ → F) (j' : B' → F) (u' : B' → τ' → F) (y : η → F) (ψ : F) (N : ℕ),
  ψ ≠ 0 → (∀ β, j β ≠ 0) → (∀ β i, u β i ≠ 0) →
  (∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ k, w (y k) ≤ μ) → ∀ β, ∃ β', (∀ i', ∃ i, u' β' i' = u β i) ∧
    w (ψ * j β) ≤ N * μ * w (j' β') ∧ (IsNonarchimedean w → w (ψ * j β) ≤ μ * w (j' β'))) →
  ∀ a b, ∃ a' b', infPlaceFinPlaceDef_4 j u a b ≤ infPlaceFinPlaceDef_4 j' u' a' b' + finrank ℚ F * (N + ∑ k, ht (y k))

def MvpolyPolyStruct220 : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ : Type) (v : τ → K),
  IntermediateField.adjoin ℚ (Set.range v) = ⊤ → ∀ G : Finset K, ∃ h : MvPolynomial τ ℤ, aeval v h ≠ 0 ∧
    ∀ (F : Type) [Field F] (v' : τ → F), (∀ f : MvPolynomial τ ℤ, aeval v f = 0 → aeval v' f = 0) → aeval v' h ≠ 0 →
      ∃ z : CoreArithmeticNs62 K F, (∀ g ∈ G, g ∈ z.A) ∧ ∀ i, z.val (v i) = v' i

def MvpolyPolyStruct68 : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ τ' : Type) [Finite τ] (v : τ → K) (T : τ' → τ),
  (∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (v ∘ T))) (v i)) →
    ∃ h : MvPolynomial τ ℤ, aeval v h ≠ 0 ∧ ∀ (L : Type) [Field L] [CharZero L] (v' : τ → L),
      (∀ f : MvPolynomial τ ℤ, aeval v f = 0 → aeval v' f = 0) → aeval v' h ≠ 0 →
        ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (v' ∘ T))) (v' i)

def WittSubspaceStruct96 : Prop := ∀ (κ L : Type) [Field κ] [Field L] [Algebra κ L] (s : ℕ) (t y : Fin s → L),
  ¬ AlgebraicIndependent κ t → (∀ i, IsAlgebraic (IntermediateField.adjoin κ (Set.range t)) (y i)) →
    ¬ AlgebraicIndependent κ y

def PolynomialRingsNs1698 : Prop := ∀ (K₀ : Type) [Field K₀] [CharZero K₀] (γ σ : Type) [Finite γ] [Finite σ] (e : σ → K₀),
  IntermediateField.adjoin ℚ (Set.range e) = ⊤ → ∀ I : Ideal (MvPolynomial (γ ⊕ σ) ℤ), I.IsPrime → Dominates I e →
    ∃ (X : PolynomialRingsNs44) (c : γ → X.K) (ι : K₀ →+* X.K) (T : Fin X.s → σ),
      X.κ = IntermediateField.adjoin ℚ (Set.range c) ∧ X.T = ι ∘ e ∘ T ∧
      IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ e))) = ⊤ ∧
      ∀ f, aeval (Sum.elim c (ι ∘ e)) f = 0 ↔ f ∈ I

def IsFinrankExistsPred40 (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (𝒰 : Frames2 P), ∀ ε > (0 : ℝ), ∀ (γ : Type) [Fintype γ]
  (X : PolynomialRingsNs44) (c : γ → X.K) (ι : P.K →+* X.K) (T₀ : Fin X.s → P.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → X.T = ι ∘ T₀ →
  IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ 𝒰.gen))) = ⊤ →
    ∃ (G₀ : Finset P.K) (G : Finset X.K) (e : ℕ), ∀ d ∈ 𝒟, ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (z₀ : CoreArithmeticNs62 P.K F) (z : CoreArithmeticNs62 X.K F),
        (∀ g ∈ G₀, g ∈ z₀.A) → (∀ g ∈ G, g ∈ z.A) → (∀ i, z.val (ι (𝒰.gen i)) = z₀.val (𝒰.gen i)) →
        (∀ j, ht (z.val (c j)) ≤ ρ * tensorLiouvilleDef_6 P z₀) → 𝒰.IsMvpolyPolyLogHeightExistsPred58 ε ρ z₀ →
          ∃ H : MvPolynomial (Fin X.s) F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ η * tensorLiouvilleDef_6 P z₀) ∧
            eval (fun i => z.val (X.T i)) H = 0

def IsMvpolyPolyIdealExistsPred66 (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (𝒰 : Frames2 P), ∀ ε > (0 : ℝ), ∀ s : ℕ,
  𝒰.MvpolyPolyIdealStruct78 𝒟 ε s → ∀ (γ : Type) [Fintype γ] (I : Ideal (MvPolynomial (γ ⊕ 𝒰.WittSubspaceNs16) ℤ))
    (h : MvPolynomial (γ ⊕ 𝒰.WittSubspaceNs16) ℤ), I.IsPrime → Dominates I 𝒰.gen → h ∉ I → MvpolyPolyIdealStruct56 I h (s + 1) →
      ∃ h' ∉ I, 𝒰.IsMvpolyPolyPropPred160 𝒟 ε I h'

def IsWittSubspaceEqPred874 (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (𝒰 : Frames2 P), ∀ ε > (0 : ℝ), ∀ s : ℕ, 𝒰.MvpolyPolyIdealStruct78 𝒟 ε s

def IsWittSubspaceEqPred1528 : Prop := AbelianHeightsStruct214 → PolynomialRingsNs1698

def IsWittSubspaceEqPred982 : Prop := SumStruct46 → WittSubspaceNs512 → IsFinrankExistsPred114 → CoreArithmeticNs220 →
  ∀ 𝒟, PolynomialRingsNs52 𝒟 → IsFinrankExistsPred40 𝒟

def IsWittSubspaceEqPred606 : Prop := MvpolyPolyStruct220 → MvpolyPolyStruct68 → WittSubspaceStruct96 → PolynomialRingsNs1698 →
  ∀ 𝒟, IsFinrankExistsPred40 𝒟 → IsMvpolyPolyIdealExistsPred66 𝒟

def IsWittSubspaceEqPred374 : Prop := ∀ 𝒟, IsMvpolyPolyIdealExistsPred66 𝒟 → IsWittSubspaceEqPred874 𝒟

def IsWittSubspaceEqPred776 : Prop := SumStruct46 → WittSubspaceNs512 → InfPlaceFinPlaceLogHeightStruct4 →
  ∀ 𝒟, IsWittSubspaceEqPred874 𝒟 → IsLogHeightDiscrFinrankExistsPred12 𝒟 fun C L => C * (1 + L)

theorem witt_subspace_prop_lem_536 (nat_deg_ne_zero_of_coeff_lem : SumStruct46) (coordinate : WittSubspaceNs512) (le : InfPlaceFinPlaceLogHeightStruct4)
    (compare : IsFinrankExistsPred114) (point : MvpolyPolyStruct220) (core_arithmetic_prop_lem_1492 : MvpolyPolyStruct68)
    (exchange : WittSubspaceStruct96) (generic : IsWittSubspaceEqPred1528) (relation : IsWittSubspaceEqPred982)
    (part : IsWittSubspaceEqPred606) (all : IsWittSubspaceEqPred374) (final : IsWittSubspaceEqPred776) : AbelianHeightsNs386 :=
  fun dual contraction 𝒟 gate => final nat_deg_ne_zero_of_coeff_lem coordinate le 𝒟 (all 𝒟
    (part point core_arithmetic_prop_lem_1492 exchange (generic dual) 𝒟 (relation nat_deg_ne_zero_of_coeff_lem coordinate compare contraction 𝒟 gate)))

end Arithmetic2.V.ArtinGaloisNs60
