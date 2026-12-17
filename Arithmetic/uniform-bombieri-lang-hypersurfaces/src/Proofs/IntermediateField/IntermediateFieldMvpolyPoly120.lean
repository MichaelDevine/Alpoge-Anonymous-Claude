import Proofs.IntermediateField.IntermediateFieldMvpolyPoly20
import Proofs.IntermediateField.IntermediateFieldDerivationMatrix14
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly117
import Proofs.IntermediateField.IntermediateFieldSubmoduleLinIndep3

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.S
open MvPolynomial IntermediateField Set GT Module
open aux_sym_9017 (auxDef_8165 auxDef_959 auxDef_2714 AuxNs15 aux_sym_311)
open aux_sym_9017.AuxStruct27 (AuxNs200)
open aux_sym_10583 (aux_sym_407)
open Fintype (card)
def mvpolyFinrankCardDef : Prop := auxDef_959 fun k K _ _ _ => ∀ (ι : Type) [Fintype ι] (x : ι → K) (g : ι → MvPolynomial ι k) δ, adjoin k (range x) = ⊤ → (∀ i, (g i).totalDegree ≤ δ) →
  (AlgebraicIndependent k fun i => aeval x (g i)) → finrank (adjoin k (range fun i => aeval x (g i))) K ≤ (δ + 1) ^ card ι
def auxDef_388 : Prop := auxDef_8165 fun k _ => ∀ (ι : Type) [Fintype ι] δ (T : Set (MvPolynomial ι k)), (∀ A ∈ T, A.totalDegree ≤ δ) → let X := {x : ι → k | ∀ A ∈ T, eval x A = 0}
  {x ∈ X | ∃ q, eval x q ≠ 0 ∧ ∀ x' ∈ X, eval x' q ≠ 0 → x' = x}.encard ≤ ((δ + 1) ^ card ι : ℕ)
def mvpolyCardEvalDef : Prop := auxDef_8165 fun k _ => ∀ (ι : Type) [Fintype ι] δ (T : Set (MvPolynomial ι k)), (∀ A ∈ T, A.totalDegree ≤ δ) → ∃ 𝒵 : Set (Set (ι → k)), 𝒵.encard ≤ ((2 * δ + 4) ^ card ι : ℕ) ∧
  ⋃₀ 𝒵 = {x | ∀ A ∈ T, eval x A = 0} ∧ ∀ Z ∈ 𝒵, AuxNs5946.auxDef_7465 univ Z
def auxDef_7314 (p : ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (N : ℕ), ℕ → (Fin N → L) → Prop) : Prop := auxDef_8165 fun k _ => ∀ (L : Type) [Field L] [Algebra k L] N δ (X : Set (Fin N → k)) (ξ : Fin N → L),
  AuxNs200 δ X → (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → adjoin k (range ξ) = ⊤ → p k L N δ ξ
def aux_decl_671 (k : Type) {L σ : Type} [Field k] [Field L] [Algebra k L] (w : Option σ → L) : ℕ := (minpoly (adjoin k (range (w ∘ some))) (w none)).natDegree
def mvpolyIdealOptionDef_3 : Prop := auxDef_7314 fun k _ _ _ _ N δ ξ => ∀ c ≥ δ, ∀ (σ : Type) [Fintype σ] (a : Option σ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k), let w := fun o => aeval ξ (a o) / aeval ξ b
  (∀ o, (a o).totalDegree ≤ c) → b.totalDegree ≤ c → AlgebraicIndependent k (w ∘ some) → ¬ AlgebraicIndependent k w →
    ∃ R, aux_sym_407 k w = Ideal.span {R} ∧ R.degreeOf none = aux_decl_671 k w ∧ R.totalDegree ≤ (N + 1) * (c + 2) ^ N
def mvpolyAlgHomOptionDef_2 : Prop := AuxNs6091.auxDef_5693 → auxDef_7314 fun k L _ _ _ N δ ξ => ∀ (W : Type) [Field W] [Algebra k W], auxDef_13048 k W → Nonempty (W →ₐ[k] L) → ∃ d ≤ N, ∃ w : Option (Fin d) → W,
  IsTranscendenceBasis k (w ∘ some) ∧ adjoin k (range w) = ⊤ ∧ ∀ j : W →ₐ[k] L, ∃ (a : Option (Fin d) → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k),
    (∀ o, (a o).totalDegree ≤ (δ + 2) ^ 2 ^ (N + 16)) ∧ b.totalDegree ≤ (δ + 2) ^ 2 ^ (N + 16) ∧ aeval ξ b ≠ 0 ∧ ∀ o, j (w o) = aeval ξ (a o) / aeval ξ b
def aux_sym_638 {k L ρ σ : Type} [Field k] [Field L] [Algebra k L] [Fintype ρ] (β : ρ → L) (c : Option σ → ρ → k) (o : σ) : L := (∑ l, c (some o) l • β l) / ∑ l, c none l • β l
def optionSumDef_3 : Prop := auxDef_2714 fun k F L K _ _ _ _ _ _ _ _ j => IsAlgClosed k → AuxNs15 k K → aux_sym_311 F j → ∀ (π ρ σ : Type) [Fintype π] [Fintype ρ] [Fintype σ] (β : ρ → K) (i : Option (Option σ) → ρ → π) (p : π → k) (η : π → F),
  let w := aux_sym_638 β fun o l => p (i o l); let w' : Option σ → L := aux_sym_638 (j ∘ β) fun o l => η (i o l); adjoin k (range η) = ⊤ → aux_sym_407 k η ≤ aux_sym_407 k p → ∑ l, p (i none l) • β l ≠ 0 → AlgebraicIndependent k (w ∘ some) → ¬ AlgebraicIndependent F w' → aux_decl_671 F w' ≤ aux_decl_671 k w →
    auxDef_13048 k (adjoin k (range w)) → auxDef_13048 F (adjoin F (range w'))
def mvpolyOptionAevalDef_6 : Prop := auxDef_8165 fun k _ => ∀ (L π ρ σ : Type) [Field L] [Algebra k L] [Fintype π] [Fintype ρ] [Fintype σ] (β : ρ → L) (i : Option (Option σ) → ρ → π) (R : MvPolynomial (Option σ) (MvPolynomial π k))
  (Z : Set (π → k)), let w := fun p : π → k => aux_sym_638 β fun o l => p (i o l); AuxNs15 k L → AuxNs5946.auxDef_7465 univ Z → (∀ p ∈ Z, ∑ l, p (i none l) • β l ≠ 0 → aeval (w p) (map (eval p) R) = 0) →
    ((fun p => adjoin k (range (w p))) '' {p ∈ Z | ∑ l, p (i none l) • β l ≠ 0 ∧ map (eval p) R ≠ 0 ∧ AlgebraicIndependent k (w p ∘ some) ∧ R.degreeOf none ≤ aux_decl_671 k (w p) ∧
      auxDef_13048 k (adjoin k (range (w p)))}).Subsingleton
def aux_sym_6951 : Prop := AuxNs6091.auxDef_5693 → auxDef_7314 fun k L _ _ _ N δ _ => {W : IntermediateField k L | auxDef_13048 k W}.encard ≤ (2 ^ (δ + 2) ^ 2 ^ (2 * N + 24) : ℕ)
def TM : Prop := AuxNs6091.auxDef_5693 → aux_sym_9017.AuxNs8 → aux_sym_6951 → AuxNs6091.AuxNs6373
def aux_sym_9859 : Prop := AuxNs6091.auxDef_5693 → AuxNs6091.AuxNs6373 → AuxNs6091.derivationMatrixFinrankDef
end AuxNs2186.S
