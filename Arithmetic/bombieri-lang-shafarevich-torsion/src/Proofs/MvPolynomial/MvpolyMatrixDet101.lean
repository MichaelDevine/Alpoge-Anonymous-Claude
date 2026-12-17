module
public import Proofs.NumberField.NumberFieldMvpolyMatrix37

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs4786

open MvPolynomial aux_sym_5167.V.aux_sym_7037 Matrix

def auxDef_10608 : Prop := mvpolyRingHomPrimeDef_2 → ∀ (𝒞 : Cone) (g r k : ℕ) (𝓗 : aux_sym_3661 𝒞 g) (σ : Fin r ⊕ Fin k ≃ Fin g)
  (ι K τ : Type) [Field K] [CharZero K] [Fintype τ] [DecidableEq τ] (w : ι → K) (Λ : MvpolyMatrixDetStruct4 𝓗 σ w τ)
  (p : ℕ) [Fact p.Prime], ∃ ξ : 𝒞.θ → MvPolynomial ι ℤ, ∀ (S : Type) [CommRing S] (x : ι → S)
  (δ : MvPolynomial ι ℤ → S), (p : S) = 0 → AuxNs3351 w x → mvpolyIdealAlgHomDef_11 p (AuxNs2876.aux_decl_31 w) x δ → ∀ c,
    δ (X (Λ.point (.inl c))) =
      aeval x (ξ c) + ∑ t, δ (X (Λ.point (.inl (Λ.free t)))) * x (Λ.tangent t (.inl c)) ^ p

def AuxNs3949 : Prop := ∀ (S : Type) [Field S] (O : ValuationSubring S) (r k g : ℕ) (σ : Fin r ⊕ Fin k ≃ Fin g)
  (ν A : Fin r → Fin g → S) (h : Fin g → Fin g → S) (β : S), (∀ i e, O.valuation (A i ⬝ᵥ h e) ≤ O.valuation β) →
  ∃ E₂ : Fin k → Fin g, O.valuation ((Matrix.of h).det * (Matrix.of fun i i' => A i ⬝ᵥ ν i').det) ≤
    O.valuation (β ^ r * (Matrix.of fun i j => Sum.elim ν (h ∘ E₂) i (σ j)).det)

def algHomPrimeDef_13 : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : Type) [Field S] [Algebra (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) S]
  (O : ValuationSubring S) (t : aux_sym_4249.aux_sym_1256.aux_sym_7932 p), O.valuation (algebraMap _ S t) ≤ 1

def AuxNs4550 : Prop := ∀ (𝒞 : Cone) (g : ℕ) (𝓗 : aux_sym_3661 𝒞 g) (b p : ℕ) [Fact p.Prime]
  (P : 𝓗.AuxNs1227 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)),
  (∀ l f e, (P.const l f e).IsWeightedHomogeneous 𝒞.aux_sym_257 (p * (𝒞.k₁ + 1) + b) ∧
    ∀ c, (P.lin l f e c).IsWeightedHomogeneous 𝒞.aux_sym_257 (p * 𝒞.k₁ + b)) →
  ∀ (S : Type) [Field S] [Algebra (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) S] (O : ValuationSubring S) (x : 𝒞.θ ⊕ 𝒞.η → S)
    (ξ : 𝒞.θ → S) (a : 𝒞.θ), (∀ G ∈ 𝒞.I, aeval x G = 0) →
    (∀ l f e, ∑ c, aeval x (P.lin l f e c) * x (.inl c) ^ p = 0) → auxDef_11997 p O (x ∘ .inl) ξ a →
    ∀ l f e, O.valuation (P.aux_sym_42 x ξ l f e) ≤ O.valuation (x (.inl a) ^ (p * (𝒞.k₁ + 1) + b))

def AuxNs330 : Prop := ∀ (K ι : Type) [Field K] [Infinite K] (d : ℕ) (m : Fin d → MvPolynomial ι K)
  (z : Fin d → ι → K), (∀ j, eval (z j) (m j) ≠ 0) → ∃ c : Fin d → K, ∀ j, eval (z j) (∑ j', C (c j') * m j') ≠ 0

def matrixDetLinIndepDef_6 : Prop := ∀ (K L : Type) [Field K] (r : ℕ) (v : Fin r → L → K), LinearIndependent K v →
  ∃ col : Fin r → L, (Matrix.of fun i i' => v i (col i')).det ≠ 0

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs4786
