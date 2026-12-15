import Proofs.ArtinGalois.ArtinGaloisNs3042MvpolyPolyEq
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2890.ArtinGaloisNs2840
open MvPolynomial IntermediateField Matrix ArtinGaloisNs3042
noncomputable section

variable {k ι τ Ω : Type} [Field k] [Fintype ι] [DecidableEq ι] [Field Ω] [Algebra k Ω]

structure ArtinGaloisNs82 (d : ℕ) (F : ι → MvPolynomial ι k) : Prop where
  two : 2 ≤ d
  hom : ∀ i, (F i).IsHomogeneous d
  prop_fld_1726 : ∀ y : ι → k, (∀ i, eval y (F i) = 0) → y = 0
def MatrixLinearNs98 (F : ι → MvPolynomial ι k) (y : ι → k) : ι → k := fun i => eval y (F i)
def ArtinGaloisNs846 (k₀ : Subfield k) (P : MvPolynomial τ k) : Prop := ∀ α, P.coeff α ∈ k₀
def ArtinGaloisNs1262 (k₀ : Subfield k) : Prop := ∀ c : k, IsAlgebraic k₀ c → c ∈ k₀
def IsPolynomialRingsExistsPred112 (k₀ : Subfield k) (d : ℕ) (F : ι → MvPolynomial ι k) : Prop := ∃ (g : Matrix ι ι k) (G : ι → MvPolynomial ι k),
  g.det ≠ 0 ∧ ArtinGaloisNs82 d G ∧ (∀ i, ArtinGaloisNs846 k₀ (G i)) ∧ ∀ y, MatrixLinearNs98 F (g *ᵥ y) = g *ᵥ MatrixLinearNs98 G y
def PolynomialRingsNs1702 (k₀ : Subfield k) (w : τ → Ω) : Prop := ∀ P Q : MvPolynomial τ k, aeval w P = 0 → aeval w Q ≠ 0 →
  ∃ a : τ → k, (∀ i, a i ∈ k₀) ∧ eval a P = 0 ∧ eval a Q ≠ 0
structure Lift (F : ι → MvPolynomial ι k) (x : ι → Ω) (φ : Ω →ₐ[k] Ω) : Prop where
  ind : AlgebraicIndependent k x
  alg : ∀ a : Ω, IsAlgebraic (adjoin k (Set.range x)) a
  app : ∀ i, φ (x i) = aeval x (F i)
def WittSubspacePointsNs4 (k : Type) [Field k] [Algebra k Ω] (v : τ → Ω) (ψ : Ω → Ω) : Prop := ∀ i, ∃ (j : τ) (c : k), ψ (v i) = c • v j

def MvpolyPolyStruct118 : Prop := ∀ (k ι : Type) [Field k] [IsAlgClosed k] [Fintype ι] (d : ℕ) (F : ι → MvPolynomial ι k), ArtinGaloisNs82 d F →
  ∀ q : MvPolynomial ι k, q ≠ 0 → ∃ y a b, b < a ∧ (MatrixLinearNs98 F)^[a] y = (MatrixLinearNs98 F)^[b] y ∧ eval y q ≠ 0
def IsMvpolyPolyMemPred14 : Prop := ∀ (k ι τ Ω : Type) [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] [Nontrivial ι] [Field Ω]
  [IsAlgClosed Ω] [Algebra k Ω] (k₀ : Subfield k) (d : ℕ) (F : ι → MvPolynomial ι k) (x : ι → Ω) (φ : Ω →ₐ[k] Ω) (v : τ → Ω),
  ArtinGaloisNs1262 k₀ → ArtinGaloisNs82 d F → Lift F x φ → (∀ r ∈ linear_recurrence_le_lem x, IsAlgebraic (adjoin k (Set.range v)) r) → PolynomialRingsNs1702 k₀ (Sum.elim v (φ ∘ v)) →
  IsPolynomialRingsExistsPred112 k₀ d F
def IsPolynomialRingsEqPred1598 : Prop := ∀ (k ι τ Ω : Type) [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] [Nontrivial ι] [Field Ω]
  [IsAlgClosed Ω] [Algebra k Ω] (k₀ : Subfield k) (d : ℕ) (F : ι → MvPolynomial ι k) (x : ι → Ω) (φ : Ω →ₐ[k] Ω) (v : τ → Ω),
  ArtinGaloisNs1262 k₀ → ArtinGaloisNs82 d F → Lift F x φ → (∀ r ∈ linear_recurrence_le_lem x, IsAlgebraic (adjoin k (Set.range v)) r) → PolynomialRingsNs1702 k₀ v → WittSubspacePointsNs4 k v φ →
  mvpoly_poly_eq_lem_4 k (Set.range v) ≤ 2 → (∃ s : Fin 3 → τ, (∀ i, v (s i) ≠ 0) ∧ ∀ (n : Fin 3 → ℤ) (c : k),
    ∏ i, v (s i) ^ n i = algebraMap k Ω c → n = 0) →
  IsPolynomialRingsExistsPred112 k₀ d F ∨ ∃ u ∈ adjoin k (Set.range v), Transcendental k u ∧ IsAlgebraic k⟮u⟯ (φ u) ∧ ∀ (ψ : Ω ≃+* Ω) (h_eq_hyp_6376 : k ≃+* k),
    (∀ c, ψ (algebraMap k Ω c) = algebraMap k Ω (h_eq_hyp_6376 c)) → WittSubspacePointsNs4 k v ψ → IsAlgebraic k⟮u⟯ (ψ u)
def IsAnalyticExistsPred8 : Prop := ∀ (k ι : Type) [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] (k₀ : Subfield k) (q : MvPolynomial ι k),
  ArtinGaloisNs1262 k₀ → Prime q → ((∃ r, r ≠ 0 ∧ ArtinGaloisNs846 k₀ r ∧ q ∣ r) ∨ ∃ d F, ArtinGaloisNs82 d F ∧ (∀ i, ArtinGaloisNs846 k₀ (F i)) ∧ q ∣ bind₁ F q) →
  ∃ c : k, c ≠ 0 ∧ ArtinGaloisNs846 k₀ (c • q)
def IsPolyDiffExistsPred : Prop := ∀ (k ι : Type) [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] (k₀ : Subfield k)
  (d e l : ℕ) (F G : ι → MvPolynomial ι k), ArtinGaloisNs1262 k₀ → ArtinGaloisNs82 d F → 0 < l → MatrixLinearNs98 G = (MatrixLinearNs98 F)^[l] → IsPolynomialRingsExistsPred112 k₀ e G → IsPolynomialRingsExistsPred112 k₀ d F

end
end ArtinGaloisNs2890.ArtinGaloisNs2840
