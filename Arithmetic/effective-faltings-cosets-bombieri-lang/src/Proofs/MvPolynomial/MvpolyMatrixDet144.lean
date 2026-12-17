module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs4

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs2938.Field.AuxStruct16
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field
open Fintype (card)

def finsetDef_289 {σ : Type} (ν : Type) (S : AuxNs343 σ) : Finset (S.γ ⊕ (σ ⊕ ν)) :=
  S.U.disjSum (S.T.map Function.Embedding.inl)

def mvpolyDef_331 {σ ν : Type} (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : AuxNs343 σ) :
    S.γ ⊕ (σ ⊕ ν) → MvPolynomial (S.γ ⊕ (σ ⊕ ν)) ℤ :=
  Sum.elim (fun j => rename Sum.inl (S.H j))
    (Sum.elim (fun i => rename (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) (S.R i)) fun k => rename Sum.inr (ρ k))

def mvpolyMatrixDetDef_29 : Prop := ∀ (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : AuxNs343 σ) (x : σ ⊕ ν → F) (c : S.γ → F), (∀ i, aeval x (ρ i) = 0) →
  (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 → S.aux_sym_6738 c (x ∘ .inl) →
    mvpolyFinsetAevalDef_14 (finsetDef_289 ν S) (mvpolyDef_331 ρ S) (Sum.elim c x)

def mvpolyAevalDef_62 : Prop := AuxNs5184 → AuxNs6622 → ∀ (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Field F] [CharZero F] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : AuxNs343 σ) (x : σ ⊕ ν → F)
  (c : S.γ → F), mvpolyFinsetAevalDef_14 (finsetDef_289 ν S) (mvpolyDef_331 ρ S) (Sum.elim c x) → mvpolyFinsetAevalDef_14 S.U S.H c →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : S.γ ⊕ (σ ⊕ ν) → K), gen w = ⊤ ∧
      AuxNs3351 w (Sum.elim c x) ∧ AlgebraicIndependent ℚ (S.aux_decl_202 (w ∘ .inl) (w ∘ .inr ∘ .inl)) ∧
      mvpolyFinsetAevalDef_14 (finsetDef_289 ν S) (mvpolyDef_331 ρ S) w ∧ mvpolyFinsetAevalDef_14 S.U S.H (w ∘ .inl) ∧ ∀ i, aeval (w ∘ .inr) (ρ i) = 0

def mvpolyCardDef_16 : Prop := ∀ (G : ℕ → ℕ), AuxNs32.AuxNs454 G → ∀ (g : ℕ) (σ ν K : Type) [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] [Field K] [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : AuxNs343 σ)
  (w : S.γ ⊕ (σ ⊕ ν) → K), card (σ ⊕ ν) ≤ g → (∀ i, aux_sym_388 g (ρ i)) → S.AuxNs32 g →
  mvpolyFinsetAevalDef_14 (finsetDef_289 ν S) (mvpolyDef_331 ρ S) w → mvpolyFinsetAevalDef_14 S.U S.H (w ∘ .inl) →
    (∀ j, aux_sym_9536 (G (2 * g)) (fun u : S.U => w (.inl u)) (w (.inl j))) ∧
      ∀ l, aux_sym_9536 (G (2 * g)) (S.aux_decl_202 (w ∘ .inl) (w ∘ .inr ∘ .inl)) (w l)

def auxDef_5651 : Prop := ∀ (K : Type) [Field K] [CharZero K] (γ υ τ : Type) [Fintype γ]
  [Fintype υ] [Fintype τ] (c : γ → K) (u : υ → K) (t : τ → K), AlgebraicIndependent ℚ (Sum.elim u t) →
  (∀ k, u k ∈ gen c) → (∀ j, IsAlgebraic (gen u) (c j)) → (∀ x : K, IsAlgebraic (gen (Sum.elim u t)) x) →
    IsTranscendenceBasis (gen c) t

def mvpolyCardAevalDef_11 : Prop := auxDef_12438 → auxDef_5651 → ∀ (g g₀ : ℕ) (σ ν K : Type) [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K] [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
  (S : AuxNs343 σ) (w : S.γ ⊕ (σ ⊕ ν) → K), card (σ ⊕ ν) ≤ g → card S.γ ≤ g → 5 * g ≤ g₀ → gen w = ⊤ →
  AlgebraicIndependent ℚ (S.aux_decl_202 (w ∘ .inl) (w ∘ .inr ∘ .inl)) →
  (∀ j, aux_sym_9536 g₀ (fun u : S.U => w (.inl u)) (w (.inl j))) →
  (∀ l, aux_sym_9536 g₀ (S.aux_decl_202 (w ∘ .inl) (w ∘ .inr ∘ .inl)) (w l)) → (∀ i, aeval (w ∘ .inr) (ρ i) = 0) →
    ∃ (X : AuxStruct16) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (T : Fin X.s ≃ S.T), (∀ i, X.T i = x' (.inl (T i))) ∧
      AuxNs302 g₀ X (S.aux_decl_202 c' (x' ∘ .inl)) c' x' ∧
      (∀ f : MvPolynomial (S.γ ⊕ (σ ⊕ ν)) ℤ, aeval (Sum.elim c' x') f = 0 → aeval w f = 0) ∧
      ∀ i, aeval x' (ρ i) = 0

end aux_sym_5167.AuxNs105.AuxNs2938.Field.AuxStruct16
