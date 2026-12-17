import Proofs.IntermediateField.IntermediateFieldMvpolyPoly34
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10004.AuxNs6173
open MvPolynomial IntermediateField Matrix aux_sym_10583
noncomputable section

variable {k ι τ Ω : Type} [Field k] [Fintype ι] [DecidableEq ι] [Field Ω] [Algebra k Ω]

structure aux_sym_328 (d : ℕ) (F : ι → MvPolynomial ι k) : Prop where
  two : 2 ≤ d
  hom : ∀ i, (F i).IsHomogeneous d
  aux_sym_8135 : ∀ y : ι → k, (∀ i, eval y (F i) = 0) → y = 0
def AuxNs283 (F : ι → MvPolynomial ι k) (y : ι → k) : ι → k := fun i => eval y (F i)
def AuxStruct101 (k₀ : Subfield k) (P : MvPolynomial τ k) : Prop := ∀ α, P.coeff α ∈ k₀
def AuxNs2883 (k₀ : Subfield k) : Prop := ∀ c : k, IsAlgebraic k₀ c → c ∈ k₀
def auxDef_3446 (k₀ : Subfield k) (d : ℕ) (F : ι → MvPolynomial ι k) : Prop := ∃ (g : Matrix ι ι k) (G : ι → MvPolynomial ι k),
  g.det ≠ 0 ∧ aux_sym_328 d G ∧ (∀ i, AuxStruct101 k₀ (G i)) ∧ ∀ y, AuxNs283 F (g *ᵥ y) = g *ᵥ AuxNs283 G y
def aux_sym_7939 (k₀ : Subfield k) (w : τ → Ω) : Prop := ∀ P Q : MvPolynomial τ k, aeval w P = 0 → aeval w Q ≠ 0 →
  ∃ a : τ → k, (∀ i, a i ∈ k₀) ∧ eval a P = 0 ∧ eval a Q ≠ 0
structure Lift (F : ι → MvPolynomial ι k) (x : ι → Ω) (φ : Ω →ₐ[k] Ω) : Prop where
  ind : AlgebraicIndependent k x
  alg : ∀ a : Ω, IsAlgebraic (adjoin k (Set.range x)) a
  app : ∀ i, φ (x i) = aeval x (F i)
def AuxNs5301 (k : Type) [Field k] [Algebra k Ω] (v : τ → Ω) (ψ : Ω → Ω) : Prop := ∀ i, ∃ (j : τ) (c : k), ψ (v i) = c • v j

def auxDef_4243 : Prop := ∀ (k ι : Type) [Field k] [IsAlgClosed k] [Fintype ι] (d : ℕ) (F : ι → MvPolynomial ι k), aux_sym_328 d F →
  ∀ q : MvPolynomial ι k, q ≠ 0 → ∃ y a b, b < a ∧ (AuxNs283 F)^[a] y = (AuxNs283 F)^[b] y ∧ eval y q ≠ 0
def auxDef_12274 : Prop := ∀ (k ι τ Ω : Type) [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] [Nontrivial ι] [Field Ω]
  [IsAlgClosed Ω] [Algebra k Ω] (k₀ : Subfield k) (d : ℕ) (F : ι → MvPolynomial ι k) (x : ι → Ω) (φ : Ω →ₐ[k] Ω) (v : τ → Ω),
  AuxNs2883 k₀ → aux_sym_328 d F → Lift F x φ → (∀ r ∈ aux_sym_138 x, IsAlgebraic (adjoin k (Set.range v)) r) → aux_sym_7939 k₀ (Sum.elim v (φ ∘ v)) →
  auxDef_3446 k₀ d F
def auxDef_13449 : Prop := ∀ (k ι τ Ω : Type) [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] [Nontrivial ι] [Field Ω]
  [IsAlgClosed Ω] [Algebra k Ω] (k₀ : Subfield k) (d : ℕ) (F : ι → MvPolynomial ι k) (x : ι → Ω) (φ : Ω →ₐ[k] Ω) (v : τ → Ω),
  AuxNs2883 k₀ → aux_sym_328 d F → Lift F x φ → (∀ r ∈ aux_sym_138 x, IsAlgebraic (adjoin k (Set.range v)) r) → aux_sym_7939 k₀ v → AuxNs5301 k v φ →
  aux_sym_79 k (Set.range v) ≤ 2 → (∃ s : Fin 3 → τ, (∀ i, v (s i) ≠ 0) ∧ ∀ (n : Fin 3 → ℤ) (c : k),
    ∏ i, v (s i) ^ n i = algebraMap k Ω c → n = 0) →
  auxDef_3446 k₀ d F ∨ ∃ u ∈ adjoin k (Set.range v), Transcendental k u ∧ IsAlgebraic k⟮u⟯ (φ u) ∧ ∀ (ψ : Ω ≃+* Ω) (h_step_36782 : k ≃+* k),
    (∀ c, ψ (algebraMap k Ω c) = algebraMap k Ω (h_step_36782 c)) → AuxNs5301 k v ψ → IsAlgebraic k⟮u⟯ (ψ u)
def auxDef_6681 : Prop := ∀ (k ι : Type) [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] (k₀ : Subfield k) (q : MvPolynomial ι k),
  AuxNs2883 k₀ → Prime q → ((∃ r, r ≠ 0 ∧ AuxStruct101 k₀ r ∧ q ∣ r) ∨ ∃ d F, aux_sym_328 d F ∧ (∀ i, AuxStruct101 k₀ (F i)) ∧ q ∣ bind₁ F q) →
  ∃ c : k, c ≠ 0 ∧ AuxStruct101 k₀ (c • q)
def auxDef_692 : Prop := ∀ (k ι : Type) [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] (k₀ : Subfield k)
  (d e l : ℕ) (F G : ι → MvPolynomial ι k), AuxNs2883 k₀ → aux_sym_328 d F → 0 < l → AuxNs283 G = (AuxNs283 F)^[l] → auxDef_3446 k₀ e G → auxDef_3446 k₀ d F

end
end aux_sym_10004.AuxNs6173
