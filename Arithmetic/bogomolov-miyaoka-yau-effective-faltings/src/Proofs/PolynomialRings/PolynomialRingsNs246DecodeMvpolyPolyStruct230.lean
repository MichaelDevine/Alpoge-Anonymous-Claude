module
public import Proofs.PolynomialRings.WittSubspaceNs66MatrixLinearNs598

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs246
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66
open Fintype (card)

def MvpolyPolyStruct230 {γ ι : Type} (P : ∀ (S : Type) [Field S] [CharZero S], (γ → S) → (ι → S) → Prop) (b : ℕ) : Prop :=
  ∃ (α κ : Type) (_ : Fintype α) (_ : Fintype κ) (Y : κ → MvPolynomial (γ ⊕ ι ⊕ α) ℤ), card α ≤ b ∧
    (∀ i, Bounded2 b (Y i)) ∧ ∀ (S : Type) [Field S] [CharZero S] (c : γ → S) (u : ι → S),
      P S c u ↔ ∃ w : α → S, ∀ i, aeval (Sum.elim c (Sum.elim u w)) (Y i) = 0

abbrev PolynomialRingsStruct292 (γ σ : Type) [Fintype σ] (s r n : ℕ) : Type :=
  (Fin (card σ) × γ) ⊕ (Fin (card σ) × (Fin s → σ ⊕ Fin r) × (σ ⊕ Fin r) × Fin n × ((Fin s → σ ⊕ Fin r) → Fin (n + 1)))
    ⊕ Fin s ⊕ Unit

section Decode
variable {γ σ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r n : ℕ} (u : PolynomialRingsStruct292 γ σ s r n → S)

def mvpolyPolyDef_590 : Fin (card σ) → γ → S := fun b k => u (.inl (b, k))

def IsMvpolyPolySumLePred : Fin (card σ) → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S :=
  fun b I l k => ∑ m ∈ Finset.univ.filter (fun m : (Fin s → σ ⊕ Fin r) → Fin (n + 1) => ∑ i, (m i : ℕ) ≤ n),
    monomial (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)) (u (.inr (.inl (b, I, l, k, m))))

def wittCoeffDef_12 : Fin s → S := fun j => u (.inr (.inr (.inl j)))

def CoreArithmeticNs1824 : S := u (.inr (.inr (.inr ())))
end Decode

section Clause
variable {γ σ S S' : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] [Field S'] [Algebra S S'] {s r r' : ℕ}
  (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)

def IsMvpolyPolyPropPred216 (c : γ → S) (n : ℕ) (z : Fin r' → γ → S)
    (q : Fin r' → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S) (t : Fin s → S')
    (ϑ : S') : Prop :=
  let c' := algebraMap S S' ∘ c
  ∀ b, 𝒮.IsDerivSumEqZeroPred2 ρ c' t ϑ (algebraMap S S' ∘ z b) ∧ ∀ I y, 𝒮.mvpolyPolyMvpolyDef c' t ϑ I ≠ 0 →
    let v := 𝒮.polynomialRingsDef_630 c' t ϑ (Sum.elim (algebraMap S S' ∘ z b) y)
    (∀ j, v (I j) = 0) → ∀ l, v l ^ n +
      ∑ k, aeval (fun I' => 𝒮.mvpolyPolyMvpolyDef c' t ϑ I' / 𝒮.mvpolyPolyMvpolyDef c' t ϑ I) (q b I l k) * v l ^ (k : ℕ) = 0
end Clause

def IsMvpolyPolyPropPred2 {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r r' : ℕ} (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r))
    (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → S) (n : ℕ) (z : Fin r' → γ → S)
    (q : Fin r' → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S) : Prop :=
  ∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'), 𝒮.Regular2 (algebraMap S S' ∘ c) t ϑ →
    IsMvpolyPolyPropPred216 𝒮 ρ c n z q t ϑ

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs246
