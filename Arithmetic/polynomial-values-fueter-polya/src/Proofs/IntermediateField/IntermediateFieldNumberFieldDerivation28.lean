module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs4

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs2938.Field.AuxNs57
open aux_sym_4157 NumberField Height MvPolynomial Module
open aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field
open Fintype (card)

def mvpolyDef_174 : Prop := ∀ (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v v' : σ → σ ⊕ ν → F), AuxNs332 ρ x v → AuxNs332 ρ x v' → v = v'

def mvpolyMatrixDetDef_23 : Prop := ∀ (σ ν K F : Type) [Fintype σ] [Fintype ν] [DecidableEq ν] [Field K] [Field F]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x' : σ ⊕ ν → K) (x : σ ⊕ ν → F), AuxNs3351 x' x →
  (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
    (Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ i))).det ≠ 0

def auxDef_302 : Prop := ∀ G : ℕ → ℕ, aux_sym_8606 G → AuxNs32.AuxNs263 G → ∀ (g : ℕ) (σ ν F : Type) [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F] (S : AuxNs343 σ) (X : AuxStruct16) (c' : S.γ → X.K)
  (x' : σ ⊕ ν → X.K) (c : S.γ → F) (x : σ ⊕ ν → F), AuxNs302 (G g) X (S.aux_decl_202 c' (x' ∘ .inl)) c' x' →
  AuxNs3351 (Sum.elim c' x') (Sum.elim c x) → ¬ AlgebraicIndependent ℚ (x' ∘ .inl) → aux_sym_6190 (G^[10] g) (x ∘ .inl)

def finsetDef_128 : Prop := ∀ G : ℕ → ℕ, aux_sym_8606 G → AuxNs32.AuxNs263 G → aevalDef_24 G → ∀ (g : ℕ) (σ ν : Type) [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (S : AuxNs343 σ) (X : AuxStruct16) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K)
  (𝒢 : Finset X.K), AuxNs302 (G g) X (S.aux_decl_202 c' (x' ∘ .inl)) c' x' → AuxNs1384 (G^[30] g) (S.aux_decl_202 c' (x' ∘ .inl)) 𝒢 →
  ∀ (F : Type) [Field F] (c : S.γ → F) (x : σ ⊕ ν → F), AuxNs3351 (Sum.elim c' x') (Sum.elim c x) →
    aux_sym_6190 (G^[60] g) (S.aux_decl_202 c (x ∘ .inl)) ∨ ∃ z : AuxStruct13 X.K F, (∀ f ∈ 𝒢, f ∈ z.A) ∧
      (∀ j, c' j ∈ z.A ∧ z.val (c' j) = c j) ∧ ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l

def mvpolyMatrixDetDef_31 : Prop := ∀ G : ℕ → ℕ, aux_sym_8606 G → AuxNs32.AuxNs263 G → mvpolyCardDef_13 G → ∀ (g : ℕ) (σ ν : Type)
  [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : AuxNs343 σ)
  (X : AuxStruct16) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K), card (σ ⊕ ν) ≤ g → (∀ i, aux_sym_388 g (ρ i)) →
  AuxNs302 (G g) X (S.aux_decl_202 c' (x' ∘ .inl)) c' x' → (∀ i, aeval x' (ρ i) = 0) →
  (Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ i))).det ≠ 0 →
    ∃ v' : σ → σ ⊕ ν → X.K, AuxNs332 ρ x' v' ∧ (∀ s l, aux_sym_9536 (G^[5] g) (S.aux_decl_202 c' (x' ∘ .inl)) (v' s l)) ∧
      ∀ I, aux_sym_9536 (G^[5] g) (S.aux_decl_202 c' (x' ∘ .inl)) (matrixDetDef_2 x' v' I)

def mvpolyDef_205 : Prop := mvpolyDef_174 → ∀ (σ ν K F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Field K] [Field F] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (z : AuxStruct13 K F) (x' : σ ⊕ ν → K)
  (v' : σ → σ ⊕ ν → K) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), AuxNs332 ρ x' v' → AuxNs332 ρ x v →
  (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) → (∀ s l, v' s l ∈ z.A) → ∀ s l, z.val (v' s l) = v s l

def intermediateFieldDerivationMvpolyDef : Prop := mvpolyDef_174 → auxDef_1953 → ∀ (σ ν K : Type) [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Field K] [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x' : σ ⊕ ν → K) (v' : σ → σ ⊕ ν → K),
  AuxNs332 ρ x' v' → AlgebraicIndependent ℚ (x' ∘ .inl) →
    ∃ (K₀ : Type) (_ : Field K₀) (_ : CharZero K₀) (ι : K₀ →+* K)
      (aux_sym_1508 : Basis (Fin (card σ)) K₀ (Derivation ℚ K₀ K₀)) (x₀ : σ ⊕ ν → K₀) (e : Fin (card σ) ≃ σ),
      (⊤ : IntermediateField ℚ K₀).FG ∧ ι ∘ x₀ = x' ∧
      ∀ I : σ → σ ⊕ ν, ι (aux_sym_7846 aux_sym_1508 (x₀ ∘ I ∘ e)) = matrixDetDef_2 x' v' I

def intermediateFieldNumberFieldDerivationDef_7 : Prop := ∀ G : ℕ → ℕ, aux_sym_8606 G → AuxNs32.AuxNs263 G → intermediateFieldNumberFieldDerivationDef_4 G →
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (S : AuxNs343 σ) (X : AuxStruct16)
    (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (v' : σ → σ ⊕ ν → X.K) (aux_sym_1097 : Fin X.s ≃ S.T)
    (K₀ : Type) [Field K₀] [CharZero K₀] (ι : K₀ →+* X.K) (aux_sym_1508 : Basis (Fin (card σ)) K₀ (Derivation ℚ K₀ K₀))
    (x₀ : σ ⊕ ν → K₀) (e : Fin (card σ) ≃ σ),
    card (σ ⊕ ν) ≤ g → (∀ i, X.T i = x' (.inl (aux_sym_1097 i))) → AuxNs302 (G g) X (S.aux_decl_202 c' (x' ∘ .inl)) c' x' →
    (∀ s l, aux_sym_9536 (G^[5] g) (S.aux_decl_202 c' (x' ∘ .inl)) (v' s l)) →
    (∀ I, aux_sym_9536 (G^[5] g) (S.aux_decl_202 c' (x' ∘ .inl)) (matrixDetDef_2 x' v' I)) →
    (⊤ : IntermediateField ℚ K₀).FG → ι ∘ x₀ = x' →
    (∀ I : σ → σ ⊕ ν, ι (aux_sym_7846 aux_sym_1508 (x₀ ∘ I ∘ e)) = matrixDetDef_2 x' v' I) →
    ∃ 𝒢 : Finset X.K, AuxNs1384 (G^[30] g) (S.aux_decl_202 c' (x' ∘ .inl)) 𝒢 ∧ (∀ s l, v' s l ∈ 𝒢) ∧
      ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' → 1 ≤ g' * r →
        ∀ (z : AuxStruct13 X.K F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), (∀ f ∈ 𝒢, f ∈ z.A) →
          (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) → (∀ j, c' j ∈ z.A ∧ z.val (c' j) = c j) →
          (∀ s l, z.val (v' s l) = v s l) → numberFieldDef_210 g x v →
          G^[60] g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) →
          (∀ j, G^[60] g' * ht (c j) ≤ ∑ l, ht (x l)) →
          mvpolyDef_257 (G^[60] g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i)

def auxDef_9638 : Prop := mvpolyDef_174 → mvpolyMatrixDetDef_23 → auxDef_302 → finsetDef_128 → mvpolyMatrixDetDef_31 → mvpolyDef_205 →
  intermediateFieldDerivationMvpolyDef → intermediateFieldNumberFieldDerivationDef_7 → auxDef_3836

end aux_sym_5167.AuxNs105.AuxNs2938.Field.AuxNs57
