import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace97

section

noncomputable section
namespace aux_sym_4781.aux_sym_5681
open NumberField Height Module aux_sym_4157 MvPolynomial

structure AuxNs100 (P : Pair) : Type 1 where
  B : Type
  [fintype : Fintype B]
  u : B → Fin P.n → P.K
  ne_zero : ∀ β i, u β i ≠ 0
  aux_sym_3190 : ∀ β, P.aux_sym_10671 (u β) ≠ 0

attribute [instance] AuxNs100.fintype

def aux_decl_633 (P : Pair) {F : Type} [Field F] [NumberField F] (z : aux_sym_5167.V.AuxStruct13 P.K F) : ℝ :=
  logHeight (fun i => z.val (P.x i)) / finrank ℚ F

namespace AuxNs100
variable {P : Pair} (𝒰 : AuxNs100 P)

abbrev AuxNs73 : Type := Fin (P.M + 1) ⊕ (𝒰.B × Fin P.n) ⊕ 𝒰.B

def aux_decl_143 : 𝒰.AuxNs73 → P.K :=
  Sum.elim P.x (Sum.elim (fun q => 𝒰.u q.1 q.2) fun β => P.aux_sym_10671 (𝒰.u β))

end AuxNs100

def AuxNs3106 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (M : ℕ) (y : Fin (M + 1) → F), y 0 = 1 →
    ∀ i, logHeight₁ (y i) ≤ logHeight y

def numberFieldSumDef_6 : Prop :=
  ∀ (F B τ : Type) [Field F] [NumberField F] [Fintype B] (j : B → F) (u : B → τ → F)
    (a : InfinitePlace F → B) (b : FinitePlace F → B),
      aux_sym_5167.V.aux_sym_5267 j u a b ≤ ∑ β, logHeight₁ (j β)

def numberFieldFinrankSumDef_6 : Prop :=
  ∀ (F B B' τ τ' η : Type) [Field F] [NumberField F] [Finite B] [Finite B'] [Finite τ]
    [Fintype η] (j : B → F) (u : B → τ → F) (j' : B' → F) (u' : B' → τ' → F) (y : η → F) (ψ : F)
    (N : ℕ), ψ ≠ 0 → (∀ β, j β ≠ 0) → (∀ β i, u β i ≠ 0) →
    (∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ k, w (y k) ≤ μ) → ∀ β, ∃ β',
      (∀ i', ∃ i, u' β' i' = u β i) ∧ w (ψ * j β) ≤ N * μ * w (j' β') ∧
        (IsNonarchimedean w → w (ψ * j β) ≤ μ * w (j' β'))) →
    ∀ a b, ∃ a' b', aux_sym_5167.V.aux_sym_5267 j u a b ≤
      aux_sym_5167.V.aux_sym_5267 j' u' a' b' + finrank ℚ F * (N + ∑ k, ht (y k))

def AuxNs4911 {γ σ K : Type} [CommRing K] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (e : σ → K) : Prop :=
  ∀ f : MvPolynomial σ ℤ, rename Sum.inr f ∈ I ↔ aeval e f = 0

end aux_sym_4781.aux_sym_5681
