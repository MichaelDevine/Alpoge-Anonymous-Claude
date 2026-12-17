module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly33
public import Proofs.MvPolynomial.MvpolyMatrixDet144

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs5880
open aux_sym_4157 NumberField MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs47
open Fintype (card)

open Classical in
def mvpolyDef_71 (X : AuxStruct121) {τ : Type} (S : AuxNs343 (Fin X.s ⊕ τ)) (a : Fin X.m → S.γ) :
    S.γ ⊕ τ → MvPolynomial ((Fin X.m ⊕ Fin X.s) ⊕ (S.γ ⊕ τ)) ℤ :=
  Sum.elim
    (fun j => if h : ∃ k, a k = j then MvPolynomial.X (.inr (.inl j)) - MvPolynomial.X (.inl (.inl h.choose))
      else if j ∈ S.U then 0 else rename (fun l => Sum.inr (Sum.inl l)) (S.H j))
    (fun t => if (Sum.inr t : Fin X.s ⊕ τ) ∈ S.T then 0 else
      rename (Sum.elim (fun l => Sum.inr (Sum.inl l)) (Sum.elim (fun i => Sum.inl (Sum.inr i)) fun t' => Sum.inr (Sum.inr t')))
        (S.R (.inr t)))

open Classical in
def aux_sym_8958 (X : AuxStruct121) {τ : Type} [Fintype τ] (S : AuxNs343 (Fin X.s ⊕ τ)) (a : Fin X.m → S.γ) : Finset (S.γ ⊕ τ) :=
  (S.U.filter fun j => ∀ k, a k ≠ j).disjSum (Finset.univ.filter fun t => (Sum.inr t : Fin X.s ⊕ τ) ∈ S.T)

def auxDef_4519 (X : AuxStruct121) {τ : Type} (S : AuxNs343 (Fin X.s ⊕ τ)) {K' : Type} [Field K'] [Algebra X.K K']
    (x' : S.γ ⊕ τ → K') : X.γ ⊕ S.γ → K' :=
  Sum.elim (algebraMap X.K K' ∘ X.c) fun j => x' (.inl j)

def auxDef_10540 {σ τ : Type} (S : AuxNs343 σ) {K' : Type} (x' : S.γ ⊕ τ → K') : S.U → K' := fun j => x' (.inl j)

def auxDef_4307 (X : AuxStruct121) {τ : Type} (S : AuxNs343 (Fin X.s ⊕ τ)) {K' : Type} [Field K'] [Algebra X.K K']
    (x' : S.γ ⊕ τ → K') : S.T → K' := fun i => Sum.elim (algebraMap X.K K' ∘ X.T) (x' ∘ .inr) i

def auxDef_4060 (X : AuxStruct121) {τ : Type} (S : AuxNs343 (Fin X.s ⊕ τ)) {K' : Type} [Field K'] [Algebra X.K K']
    (x' : S.γ ⊕ τ → K') : S.U ⊕ S.T → K' :=
  Sum.elim (auxDef_10540 S x') (auxDef_4307 X S x')

def AuxNs2636 : Prop := ∀ (X : AuxStruct121) (τ : Type) [Fintype τ] (ω : τ → ℚ) (S : AuxNs343 (Fin X.s ⊕ τ)) (c : S.γ → ℚ)
  (a : Fin X.m ↪ S.γ), S.aux_sym_6738 c (Sum.elim (X.z.val ∘ X.T) ω) → (∀ i, Sum.inl i ∈ S.T) →
  (∀ k, a k ∈ S.U ∧ c (a k) = X.z.val (X.c (X.j k))) →
    mvpolyFinsetAevalDef_14 (aux_sym_8958 X S a) (fun i => subst (X.z.val ∘ X.y) (mvpolyDef_71 X S a i)) (Sum.elim c ω)

def subfieldDef_12 : Prop := ∀ (X : AuxStruct121) (g : ℕ), X.AuxNs32 g → Subfield.closure (X.z.A : Set X.K) = ⊤

def algHomCardAevalDef : Prop := Field.AuxNs6622 → ∀ (G : ℕ → ℕ), AuxNs32.AuxNs454 G → ∀ (X : AuxStruct121) (g : ℕ) (τ : Type)
  [Fintype τ] (ω : τ → ℚ) (S : AuxNs343 (Fin X.s ⊕ τ)) (c : S.γ → ℚ) (a : Fin X.m ↪ S.γ) (K' : Type) [Field K']
  [CharZero K'] [Algebra X.K K'] (x' : S.γ ⊕ τ → K') (z' : AuxStruct13 K' ℚ), X.s + card τ ≤ 2 * g → S.AuxNs32 g →
  S.aux_sym_6738 c (Sum.elim (X.z.val ∘ X.T) ω) → (∀ i, Sum.inl i ∈ S.T) →
  (∀ k, a k ∈ S.U ∧ c (a k) = X.z.val (X.c (X.j k))) →
  (∀ f ∈ X.z.A, algebraMap X.K K' f ∈ z'.A ∧ z'.val (algebraMap X.K K' f) = X.z.val f) →
  (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = Sum.elim c ω i) →
  (∀ i ∉ aux_sym_8958 X S a, aeval (Sum.elim (algebraMap X.K K' ∘ X.y) x') (mvpolyDef_71 X S a i) = 0) →
    (∀ j, aux_sym_9536 (G (3 * g)) (auxDef_10540 S x') (x' (.inl j))) ∧ ∀ l, aux_sym_9536 (G (3 * g)) (auxDef_4060 X S x') (x' l)

def algHomAevalDef_2 : Prop := ∀ (X : AuxStruct121) (g : ℕ) (τ : Type) [Fintype τ] (S : AuxNs343 (Fin X.s ⊕ τ))
  (a : Fin X.m ↪ S.γ) (K' : Type) [Field K'] [CharZero K'] [Algebra X.K K'] (x' : S.γ ⊕ τ → K'), X.AuxNs32 g →
  (∀ i, Sum.inl i ∈ S.T) → (∀ k, a k ∈ S.U) →
  (∀ i ∉ aux_sym_8958 X S a, aeval (Sum.elim (algebraMap X.K K' ∘ X.y) x') (mvpolyDef_71 X S a i) = 0) →
  AlgebraicIndependent X.K (fun t : aux_sym_8958 X S a => x' t) → AlgebraicIndependent ℚ (auxDef_4060 X S x')

def auxDef_10891 : Prop := ∀ (X : AuxStruct121) (g : ℕ), X.AuxNs32 g → ∀ k, IsAlgebraic (gen (X.c ∘ X.j)) (X.c k)

def AuxNs4624 : Prop := ∀ (K K' ι : Type) [Field K] [Field K'] [CharZero K'] [Algebra K K'] (x : ι → K'),
  IntermediateField.adjoin K (Set.range x) = ⊤ → ∀ u : Derivation ℚ K' K', (∀ f, u (algebraMap K K' f) = 0) →
    (∀ i, u (x i) = 0) → u = 0

def AuxNs3723 : Prop := ∀ (g g' : ℕ) (τ τ' K K' : Type) [CommRing K] [CommRing K'] (φ : K →+* K') (e : τ → τ')
  (y : τ → K) (y' : τ' → K') (x : K), Function.Injective e → (∀ t, y' (e t) = φ (y t)) → g ≤ g' →
    aux_sym_9536 g y x → aux_sym_9536 g' y' (φ x)

def AuxNs4703 : Prop := Field.AuxStruct16.auxDef_5651 → algHomAevalDef_2 → auxDef_10891 →
  AuxNs3723 → ∀ (X : AuxStruct121) (g e : ℕ) (τ : Type) [Fintype τ] (S : AuxNs343 (Fin X.s ⊕ τ)) (a : Fin X.m ↪ S.γ)
  (K' : Type) [Field K'] [CharZero K'] [Algebra X.K K'] (x' : S.γ ⊕ τ → K'), X.AuxNs32 g → (∀ i, Sum.inl i ∈ S.T) →
  (∀ k, a k ∈ S.U) →
  (∀ i ∉ aux_sym_8958 X S a, aeval (Sum.elim (algebraMap X.K K' ∘ X.y) x') (mvpolyDef_71 X S a i) = 0) →
  AlgebraicIndependent X.K (fun t : aux_sym_8958 X S a => x' t) → IntermediateField.adjoin X.K (Set.range x') = ⊤ →
  (∀ j, aux_sym_9536 e (auxDef_10540 S x') (x' (.inl j))) → (∀ l, aux_sym_9536 e (auxDef_4060 X S x') (x' l)) →
    IsTranscendenceBasis (gen (auxDef_4519 X S x')) (auxDef_4307 X S x')

def AuxNs593 : Prop := auxDef_12438 → algHomAevalDef_2 → AuxNs4624 → AuxNs3723 → ∀ (X : AuxStruct121)
  (g e : ℕ) (τ : Type) [Fintype τ] (ω : τ → ℚ) (S : AuxNs343 (Fin X.s ⊕ τ)) (c : S.γ → ℚ) (a : Fin X.m ↪ S.γ)
  (K' : Type) [Field K'] [CharZero K'] [Algebra X.K K'] (x' : S.γ ⊕ τ → K') (z' : AuxStruct13 K' ℚ), X.AuxNs32 g →
  card τ ≤ g → S.AuxNs32 g → 8 * g ≤ e → (∀ i, Sum.inl i ∈ S.T) → (∀ k, a k ∈ S.U ∧ c (a k) = X.z.val (X.c (X.j k))) →
  AuxNs245 z' → (∀ f ∈ X.z.A, algebraMap X.K K' f ∈ z'.A ∧ z'.val (algebraMap X.K K' f) = X.z.val f) →
  (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = Sum.elim c ω i) →
  (∀ i ∉ aux_sym_8958 X S a, aeval (Sum.elim (algebraMap X.K K' ∘ X.y) x') (mvpolyDef_71 X S a i) = 0) →
  AlgebraicIndependent X.K (fun t : aux_sym_8958 X S a => x' t) → IntermediateField.adjoin X.K (Set.range x') = ⊤ →
  (∀ l, aux_sym_9536 e (auxDef_4060 X S x') (x' l)) → IsTranscendenceBasis (gen (auxDef_4519 X S x')) (auxDef_4307 X S x') →
    ∃ (X' : AuxStruct121) (ε : AuxStruct121.AuxNs447 X X'), ε.derivationDef_22 ω ∧ X'.AuxNs32 e ∧
      (∀ k', (∃ k, X'.z.val (X'.c k') = X.z.val (X.c k)) ∨ ∃ k, X'.z.val (X'.c k') = c k) ∧
      (∀ (h : ℕ) (J : ℝ), X.aux_sym_7257 h J → (∀ t, ht (ω t) ≤ h * J) → X'.aux_sym_7257 h J) ∧
      ∀ e' r, X'.AuxNs995 e' r → aux_sym_6190 e' (S.aux_decl_202 c (Sum.elim (X.z.val ∘ X.T) ω)) ∨
        mvpolyDef_257 e' r fun i : S.T => Sum.elim (X.z.val ∘ X.T) ω i

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs5880
