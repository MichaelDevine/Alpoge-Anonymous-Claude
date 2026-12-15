module
public import Proofs.PolynomialRings.FieldSized2

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.Field.PolynomialRingsNs44
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field
open Fintype (card)

def mvpolyPolyDef_944 {σ : Type} (ν : Type) (S : MatrixLinearStateNs σ) : Finset (S.γ ⊕ (σ ⊕ ν)) :=
  S.U.disjSum (S.T.map Function.Embedding.inl)

def mvpolyPolyMvpolyDef_418 {σ ν : Type} (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : MatrixLinearStateNs σ) :
    S.γ ⊕ (σ ⊕ ν) → MvPolynomial (S.γ ⊕ (σ ⊕ ν)) ℤ :=
  Sum.elim (fun j => rename Sum.inl (S.H j))
    (Sum.elim (fun i => rename (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) (S.R i)) fun k => rename Sum.inr (ρ k))

def MvpolyPolyMatrixStruct64 : Prop := ∀ (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : MatrixLinearStateNs σ) (x : σ ⊕ ν → F) (c : S.γ → F), (∀ i, aeval x (ρ i) = 0) →
  (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 → S.ArtinGaloisNs1958 c (x ∘ .inl) →
    IsMvpolyPolyPropPred238 (mvpolyPolyDef_944 ν S) (mvpolyPolyMvpolyDef_418 ρ S) (Sum.elim c x)

def IsMvpolyPolyExistsPred174 : Prop := ArtinGaloisMainNs4 → PolynomialRingsNs2248 → ∀ (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Field F] [CharZero F] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : MatrixLinearStateNs σ) (x : σ ⊕ ν → F)
  (c : S.γ → F), IsMvpolyPolyPropPred238 (mvpolyPolyDef_944 ν S) (mvpolyPolyMvpolyDef_418 ρ S) (Sum.elim c x) → IsMvpolyPolyPropPred238 S.U S.H c →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : S.γ ⊕ (σ ⊕ ν) → K), gen w = ⊤ ∧
      Specialises w (Sum.elim c x) ∧ AlgebraicIndependent ℚ (S.ncard_supp_eq_zero_of_lin_indep_lem (w ∘ .inl) (w ∘ .inr ∘ .inl)) ∧
      IsMvpolyPolyPropPred238 (mvpolyPolyDef_944 ν S) (mvpolyPolyMvpolyDef_418 ρ S) w ∧ IsMvpolyPolyPropPred238 S.U S.H (w ∘ .inl) ∧ ∀ i, aeval (w ∘ .inr) (ρ i) = 0

def IsMvpolyPolyLePred70 : Prop := ∀ (G : ℕ → ℕ), PolynomialRingsNs10.ArtinGaloisNs90 G → ∀ (g : ℕ) (σ ν K : Type) [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] [Field K] [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : MatrixLinearStateNs σ)
  (w : S.γ ⊕ (σ ⊕ ν) → K), card (σ ⊕ ν) ≤ g → (∀ i, Bounded2 g (ρ i)) → S.PolynomialRingsNs10 g →
  IsMvpolyPolyPropPred238 (mvpolyPolyDef_944 ν S) (mvpolyPolyMvpolyDef_418 ρ S) w → IsMvpolyPolyPropPred238 S.U S.H (w ∘ .inl) →
    (∀ j, AlgOfSize (G (2 * g)) (fun u : S.U => w (.inl u)) (w (.inl j))) ∧
      ∀ l, AlgOfSize (G (2 * g)) (S.ncard_supp_eq_zero_of_lin_indep_lem (w ∘ .inl) (w ∘ .inr ∘ .inl)) (w l)

def PolynomialRingsStruct186 : Prop := ∀ (K : Type) [Field K] [CharZero K] (γ υ τ : Type) [Fintype γ]
  [Fintype υ] [Fintype τ] (c : γ → K) (u : υ → K) (t : τ → K), AlgebraicIndependent ℚ (Sum.elim u t) →
  (∀ k, u k ∈ gen c) → (∀ j, IsAlgebraic (gen u) (c j)) → (∀ x : K, IsAlgebraic (gen (Sum.elim u t)) x) →
    IsTranscendenceBasis (gen c) t

def IsMvpolyPolyLePred76 : Prop := AbelianHeightsStruct214 → PolynomialRingsStruct186 → ∀ (g g₀ : ℕ) (σ ν K : Type) [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K] [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
  (S : MatrixLinearStateNs σ) (w : S.γ ⊕ (σ ⊕ ν) → K), card (σ ⊕ ν) ≤ g → card S.γ ≤ g → 5 * g ≤ g₀ → gen w = ⊤ →
  AlgebraicIndependent ℚ (S.ncard_supp_eq_zero_of_lin_indep_lem (w ∘ .inl) (w ∘ .inr ∘ .inl)) →
  (∀ j, AlgOfSize g₀ (fun u : S.U => w (.inl u)) (w (.inl j))) →
  (∀ l, AlgOfSize g₀ (S.ncard_supp_eq_zero_of_lin_indep_lem (w ∘ .inl) (w ∘ .inr ∘ .inl)) (w l)) → (∀ i, aeval (w ∘ .inr) (ρ i) = 0) →
    ∃ (X : PolynomialRingsNs44) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (T : Fin X.s ≃ S.T), (∀ i, X.T i = x' (.inl (T i))) ∧
      Sized2 g₀ X (S.ncard_supp_eq_zero_of_lin_indep_lem c' (x' ∘ .inl)) c' x' ∧
      (∀ f : MvPolynomial (S.γ ⊕ (σ ⊕ ν)) ℤ, aeval (Sum.elim c' x') f = 0 → aeval w f = 0) ∧
      ∀ i, aeval x' (ρ i) = 0

end Arithmetic2.Variants.PolynomialRingsNs966.Field.PolynomialRingsNs44
