import Proofs.PolynomialRings.ArtinGaloisNs1976ProdEqZero

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042
open MvPolynomial IntermediateField
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem artin_galois_prop_lem_14 {y : ι → Ω} {τ : Ω ≃ₐ[k] Ω} (h : ∀ i, τ (y i) = y i) {b : Ω}
    (hb : IsIntegral (Algebra.adjoin k (Set.range y)) b) : IsIntegral (Algebra.adjoin k (Set.range y)) (τ b) := by
  have hfix : ∀ a : Algebra.adjoin k (Set.range y), τ a = a := by
    rintro ⟨a, ha⟩
    refine Algebra.adjoin_induction (p := fun a _ => τ a = a) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨i, rfl⟩; exact h i
    · intro r; exact τ.commutes r
    · intro a b _ _ h1 h2; rw [map_add, h1, h2]
    · intro a b _ _ h1 h2; rw [map_mul, h1, h2]
  let τ' : Ω →ₐ[Algebra.adjoin k (Set.range y)] Ω := { (τ : Ω →+* Ω) with commutes' := hfix }
  exact hb.map τ'

def val_lt_lem_298 (k : Type) [Field k] [Algebra k Ω] (O : ValuationSubring Ω) (y : ι → Ω) : Subgroup (Ω ≃ₐ[k] Ω) where
  carrier := {τ | (∀ i, τ (y i) = y i) ∧
    ∀ b, IsIntegral (Algebra.adjoin k (Set.range y)) b → O.valuation (τ b - b) < 1}
  one_mem' := ⟨fun _ => rfl, fun b _ => by simp⟩
  mul_mem' := by
    rintro σ τ ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun i => by rw [AlgEquiv.mul_apply, h3, h1], fun b hb => ?_⟩
    have : (σ * τ) b - b = (σ (τ b) - τ b) + (τ b - b) := by rw [AlgEquiv.mul_apply]; ring
    rw [this]
    exact O.valuation.map_add_lt (h2 _ (artin_galois_prop_lem_14 h3 hb)) (h4 b hb)
  inv_mem' := by
    rintro τ ⟨h1, h2⟩
    have h3 : ∀ i, τ⁻¹ (y i) = y i := fun i => by
      conv_lhs => rw [← h1 i]
      exact τ.symm_apply_apply _
    refine ⟨h3, fun b hb => ?_⟩
    have := h2 _ (artin_galois_prop_lem_14 h3 hb)
    rw [show τ (τ⁻¹ b) = b from τ.apply_symm_apply b] at this
    rwa [Valuation.map_sub_swap]

theorem val_iff_lem_450 {O : ValuationSubring Ω} {y : ι → Ω} {τ : Ω ≃ₐ[k] Ω} : τ ∈ val_lt_lem_298 k O y ↔ (∀ i, τ (y i) = y i) ∧
    ∀ b, IsIntegral (Algebra.adjoin k (Set.range y)) b → O.valuation (τ b - b) < 1 := Iff.rfl

def IsMvpolyPolyCoeffLtPred6 (O : ValuationSubring Ω) (Ψ : IntermediateField k Ω) (x : ι → Ω) : Prop :=
  ∀ P : MvPolynomial ι Ψ, (∀ α, (P.coeff α : Ω) ∈ O) → O.valuation (aeval x P) < 1 →
    ∀ α, O.valuation (P.coeff α : Ω) < 1

namespace ArtinGaloisNs1976
variable (S : ArtinGaloisNs1976 k)
def IsConvexMeasureExistsPred2 (y : S.ι → Ω) : Fin S.n → Ω := fun i => y (.inl i)
def ArtinGaloisNs1938 (y y' : S.ι → Ω) (D : Ideal S.R) : Prop := ∀ (O : ValuationSubring Ω) (D' : Ideal S.R), S.ArtinGaloisNs28 D' → D' ≤ D →
  IsMvpolyPolyPropPred34 O y D' → ∀ a ∈ S.polynomialRingsDef_528 y', ∃ (r : ℕ) (b : Ω), b ∈ S.polynomialRingsDef_528 y ∧ O.valuation a ^ ringExpChar k ^ r = O.valuation b
end ArtinGaloisNs1976

def AbsStruct6 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (S : ArtinGaloisNs1976 k) (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  (y : S.ι → Ω) (O : ValuationSubring Ω) (l : ℕ), S.GeneralPosition y → Algebra.IsAlgebraic (S.polynomialRingsDef_528 y) Ω → Over k O → (∀ i, y i ∈ O) →
  S.sum_ne_zero_of_abs_lem O l y = {w | ∃ τ ∈ val_lt_lem_298 k O (S.matrix_linear_exists_lem_20^[l] y), w = τ ∘ y}

def PolynomialRingsNs818 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (S : ArtinGaloisNs1976 k), S.ArtinGaloisNs2378 → ∃ Δ ∉ S.I,
  ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (y y' : S.ι → Ω) (O : ValuationSubring Ω) (D : Ideal S.R) (l : ℕ),
  S.GeneralPosition y → Algebra.IsAlgebraic (S.polynomialRingsDef_528 y) Ω → S.ArtinGaloisNs2186 y' → S.matrix_linear_exists_lem_20^[l] y' = S.matrix_linear_exists_lem_20^[l] y → IsMvpolyPolyPropPred34 O y D → Δ ∉ D → S.ArtinGaloisNs1938 y y' D →
  ∀ τ ∈ val_lt_lem_298 k O y, τ ∘ y' = y'

def IdealStruct74 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (S : ArtinGaloisNs1976 k), S.ArtinGaloisNs2378 → ∃ Δ ∉ S.I,
  ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (y y' : S.ι → Ω) (O : ValuationSubring Ω) (D D' : Ideal S.R)
  (l e e' : ℕ), S.GeneralPosition y → Algebra.IsAlgebraic (S.polynomialRingsDef_528 y) Ω → S.ArtinGaloisNs2186 y' → S.matrix_linear_exists_lem_20^[l] y' = S.matrix_linear_exists_lem_20^[l] y → IsMvpolyPolyPropPred34 O y D →
  IsMvpolyPolyPropPred34 O y' D' → Δ ∉ D → Δ ∉ D' → S.ArtinGaloisNs1938 y y' D → S.ArtinGaloisNs1938 y' y D' → S.Loc l D e → S.Loc l D' e' → e = e'

def IdealPrimeStruct52 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (S : ArtinGaloisNs1976 k), S.ArtinGaloisNs2378 → ∀ g ∉ S.I, ∃ g' ∉ S.I,
  ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (y : S.ι → Ω) (G : Subgroup (Ω ≃ₐ[k] Ω)) (m : ℕ)
  (P : Ideal S.R) (h : S.R), S.GeneralPosition y → Algebra.IsAlgebraic (S.polynomialRingsDef_528 y) Ω →
  (∀ σ ∈ G, ∃ l, S.matrix_linear_exists_lem_20^[l] (σ ∘ y) = S.matrix_linear_exists_lem_20^[l] y) → mvpoly_poly_eq_lem_4 (fixedField G) (Set.range y) = m →
  P.IsPrime → S.I ≤ P → g' ∉ P →
  (∀ (i : ℕ) (O : ValuationSubring Ω) (D : Ideal S.R), IsMvpolyPolyPropPred34 O y D → S.push^[i] D = P → g ∉ D →
    (∀ σ ∈ G, O.valuation (aeval (S.matrix_linear_exists_lem_20^[i] (σ ∘ y)) h) < 1 ∧ S.ArtinGaloisNs1938 y (σ ∘ y) D) ∧
    ∃ (O' : ValuationSubring Ω) (w : Fin m → S.R), (∀ a ∈ fixedField G, a ∈ O' ↔ a ∈ O) ∧ (∀ j, y j ∈ O') ∧
      O'.valuation (aeval (S.matrix_linear_exists_lem_20^[i] y) h) = 1 ∧ IsMvpolyPolyCoeffLtPred6 O' (fixedField G) fun a => aeval y (w a)) → False

end
end ArtinGaloisNs3042
