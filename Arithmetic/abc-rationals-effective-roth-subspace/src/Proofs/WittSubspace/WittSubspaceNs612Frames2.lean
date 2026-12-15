import Proofs.WittSubspace.ExplicitBoundsMatrixDet90

section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs612
open NumberField Height Module AbcStatement MvPolynomial

structure Frames2 (P : Pair) : Type 1 where
  B : Type
  [fintype : Fintype B]
  u : B → Fin P.n → P.K
  ne_zero : ∀ β i, u β i ≠ 0
  matrix_linear_ne_zero_lem_274 : ∀ β, P.matrixDetDef_90 (u β) ≠ 0

attribute [instance] Frames2.fintype

def wittSubspaceDef_406 (P : Pair) {F : Type} [Field F] [NumberField F] (z : Arithmetic2.V.CoreArithmeticNs62 P.K F) : ℝ :=
  logHeight (fun i => z.val (P.x i)) / finrank ℚ F

namespace Frames2
variable {P : Pair} (𝒰 : Frames2 P)

abbrev WittSubspaceNs16 : Type := Fin (P.M + 1) ⊕ (𝒰.B × Fin P.n) ⊕ 𝒰.B

def wittPrimeDef : 𝒰.WittSubspaceNs16 → P.K :=
  Sum.elim P.x (Sum.elim (fun q => 𝒰.u q.1 q.2) fun β => P.matrixDetDef_90 (𝒰.u β))

end Frames2

def WittSubspaceNs512 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (M : ℕ) (y : Fin (M + 1) → F), y 0 = 1 →
    ∀ i, logHeight₁ (y i) ≤ logHeight y

def InfPlaceFinPlaceLogHeightStruct4 : Prop :=
  ∀ (F B τ : Type) [Field F] [NumberField F] [Fintype B] (j : B → F) (u : B → τ → F)
    (a : InfinitePlace F → B) (b : FinitePlace F → B),
      Arithmetic2.V.infPlaceFinPlaceDef_4 j u a b ≤ ∑ β, logHeight₁ (j β)

def IsFinrankExistsPred114 : Prop :=
  ∀ (F B B' τ τ' η : Type) [Field F] [NumberField F] [Finite B] [Finite B'] [Finite τ]
    [Fintype η] (j : B → F) (u : B → τ → F) (j' : B' → F) (u' : B' → τ' → F) (y : η → F) (ψ : F)
    (N : ℕ), ψ ≠ 0 → (∀ β, j β ≠ 0) → (∀ β i, u β i ≠ 0) →
    (∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ k, w (y k) ≤ μ) → ∀ β, ∃ β',
      (∀ i', ∃ i, u' β' i' = u β i) ∧ w (ψ * j β) ≤ N * μ * w (j' β') ∧
        (IsNonarchimedean w → w (ψ * j β) ≤ μ * w (j' β'))) →
    ∀ a b, ∃ a' b', Arithmetic2.V.infPlaceFinPlaceDef_4 j u a b ≤
      Arithmetic2.V.infPlaceFinPlaceDef_4 j' u' a' b' + finrank ℚ F * (N + ∑ k, ht (y k))

def Dominates {γ σ K : Type} [CommRing K] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (e : σ → K) : Prop :=
  ∀ f : MvPolynomial σ ℤ, rename Sum.inr f ∈ I ↔ aeval e f = 0

end ExplicitBounds.WittSubspaceNs612
