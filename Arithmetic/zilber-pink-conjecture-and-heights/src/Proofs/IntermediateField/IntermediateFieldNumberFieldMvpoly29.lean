import Proofs.IntermediateField.IntermediateFieldMvpolyPoly19
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 AuxNs163 aux_sym_305 aux_sym_4240 aux_sym_4958)
open aux_sym_9078.aux_sym_7320 (AuxStruct297 AuxStruct101 AuxNs211)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def complexDef_82 : Prop := ∀ g (l : ℕ), l.Prime → Odd l → ∀ τ ∈ aux_sym_5808 g, ∀ (s κ : ℂ) (O : ValuationSubring ℂ) (a b : AuxNs196 g ℤ),
  O.valuation (2 * l : ℂ) = 1 → O.valuation κ = 1 → aux_sym_8606 O.valuation l (fun x => s * aux_sym_3191 (2 * l) τ x) →
  aux_sym_5904 32 a → aux_sym_5904 32 b → AuxNs1940 (32 * l ^ 2) (aᵀ * J (Fin g) ℤ * a) (J (Fin g) ℤ) →
  AuxNs1940 (32 * l ^ 2) (bᵀ * J (Fin g) ℤ * b) (J (Fin g) ℤ) →
  (∀ x, O.valuation (s * aux_sym_3191 (2 * l) τ (a *ᵥ x) - κ * (s * aux_sym_3191 (2 * l) τ (b *ᵥ x))) < 1) →
  AuxNs1940 (32 * l) a b ∨ AuxNs1940 (32 * l) a (-b)
def auxDef_11512 : Prop := ∀ g σ (τ : aux_sym_3628 g) u (𝔥 : Lie g) N₀ v, AuxNs1714 σ τ τ u → aux_sym_5904 4 (u 4) → auxDef_4041 𝔥 τ → AuxNs244 𝔥 N₀ v →
  ∀ N : ℕ, 0 < N → ∀ A B : AuxNs196 g ℤ, AuxNs1940 N (u N * A) (B * u N) → AuxNs1940 N (u N * aux_sym_387 v A) (aux_sym_387 v B * u N)
def primeComplexDef_9 : Prop := ∀ g M m, AuxNs34 g M → ∀ (I : AuxStruct7 g M m) c₀ a τ τ' (S : Fin m → ℂ) X (𝔥 : Lie g) N₀ v (l : ℕ),
  aux_sym_6738 I c₀ τ τ' S → Is I X S (.inl a) → (∀ i, IsAlgebraic ℚ (S i)) → auxDef_4041 𝔥 τ → AuxNs244 𝔥 N₀ v → l.Prime → Odd l →
  ∃ v', ∀ (O : ValuationSubring ℂ) σ, O.valuation (M * l : ℂ) = 1 → (∀ i, S i ∈ O) → AuxNs3849 O σ →
    (∀ c, σ (S (I.u c)) = S (I.u' c)) → aux_sym_10006 l v v' (S I.ζ) (S I.z) (aux_decl_215 l c₀ τ) (aux_decl_215 l c₀ τ') O (.inl a : aux_sym_6522 g M)
def primeComplexDef_18 : Prop := ∀ g M, AuxNs34 g M → ∀ (c₀ : aux_sym_6119 g M) (τ : aux_sym_3628 g) (k : AuxStruct297) (𝔥 : Lie g) N₀ v (l a₁ : ℕ)
  (O : ValuationSubring ℂ) (z π : ℂ), AuxStruct101 M k τ → aux_sym_9136 M τ c₀ ≠ 0 → auxDef_4041 𝔥 τ → AuxNs244 𝔥 N₀ v → l.Prime → M + 2 * g < l →
  O.valuation (M * l : ℂ) = 1 → π ∈ k → π ≠ 0 → O.valuation π < 1 →
  (∀ x ∈ k, O.valuation x < 1 → O.valuation x ≤ O.valuation π) → O.valuation z = O.valuation π ^ a₁ → ¬ l ∣ a₁ →
  ∃ N s, ¬ (l : ℤ) ∣ s ∧ aux_sym_7762 l v N ∧ ∀ a η D j, aux_sym_9112 l z (aux_decl_215 l c₀ τ) O a η D j → aux_sym_10966 l N s a D j
def mvpolyPrimeComplexDef_2 : Prop := ∀ g M m n, AuxNs34 g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : AuxStruct7 g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : AuxStruct27 g L) v v' (w : ValuationSubring ℂ) (O : ValuationSubring L), AuxStruct249 I c₀ t τ τ' S X Z T ξ ev N →
  l.Prime → Odd l → G.AuxNs149 I c₀ l ξ → G.aux_sym_2406 c₀ l (val ev) τ τ' → S I.z ≠ 0 → w.valuation (2 * N : ℂ) = 1 → (∀ i, S i ∈ w) →
  aux_sym_10006 l v v' (S I.ζ) (S I.z) (aux_decl_215 l c₀ τ) (aux_decl_215 l c₀ τ') w t → aux_sym_3096.Over (aux_sym_1037 T) (MvPolynomial.X 0) O →
  O.valuation (ξ I.z) < 1 → auxDef_9977 T (G.K T ξ) ev w O → (t.isLeft → aux_sym_9697 (ξ I.ζ) G.U G.U' O) →
  AuxStruct26 l v v' (ξ I.ζ) (ξ I.z) G.U G.U' O t
def auxDef_9282 : Prop := ∀ m n (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) X Z (T : Fin (n + 1) → L) ξ ev N (i₀ : Fin m) (Q : MvPolynomial (Fin m) ℤ)
  (E : IntermediateField (AuxNs187 T) L) [FiniteDimensional (AuxNs187 T) E] (O : ValuationSubring L) (w : ValuationSubring ℂ)
  (ψ : L) (M₀ : ℕ), AuxNs400 S X Z T ξ ev N → T 0 = ξ i₀ * MvPolynomial.aeval ξ Q → ξ i₀ ∈ E → ψ ∈ E → ψ ∈ aux_decl_700 T →
  aux_sym_3096.Over (aux_sym_1037 T) (MvPolynomial.X 0) O → w.valuation (N : ℂ) = 1 → (∀ i, S i ∈ w) →
  (∀ σ : L ≃ₐ[AuxNs187 T] L, O.valuation (σ (ξ i₀)) < 1 → auxDef_9977 T E ev w (aux_sym_68 O σ) →
    O.valuation (σ ψ) ≤ O.valuation (T 0) ^ M₀) → w.valuation (val ev ψ) ≤ w.valuation (S i₀) ^ M₀
def numberFieldFinrankRingHomDef_47 : Prop := ∀ (k : AuxStruct297) [NumberField k] (κ : Type) [Fintype κ] (y : κ → k) (z : k) (x : ℂ) (D M₀ : ℕ) (B : ℝ)
  (𝒬 : Finset ℕ), x ≠ 0 → IsAlgebraic ℚ x → 1 ≤ B →
  (∀ (O : ValuationSubring ℂ) (γ : O.ValueGroup), 1 ≤ γ → (∀ i, O.valuation (y i : ℂ) ≤ γ) → O.valuation x ≤ γ ^ D) →
  (∀ (σ : ℂ ≃+* ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖σ (y i)‖ ≤ ρ) → ‖σ x‖ ≤ B * ρ ^ D) →
  (∀ p ∈ 𝒬, p.Prime ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ w.valuation z < 1 ∧
    ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → O.valuation x ≤ O.valuation (z : ℂ) ^ M₀) →
  M₀ * ∑ p ∈ 𝒬, Real.log p ≤ Module.finrank ℚ k * Real.log B + D * Height.logHeight fun o : Option κ => o.elim 1 y
def auxDef_663 : Prop := ∀ m (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) X Z (T : σ → L) ξ ev N (ψ : L) (D : ℕ) (B : ℝ),
  AuxNs400 S X Z T ξ ev N → 1 ≤ B → aux_sym_4240 T ψ D B → ((∀ i, IsAlgebraic ℚ (S i)) → IsAlgebraic ℚ (val ev ψ)) ∧
  (∀ (O : ValuationSubring ℂ) (γ : O.ValueGroup), 1 ≤ γ → (∀ i, O.valuation (S i) ≤ γ) →
    O.valuation (val ev ψ) ≤ γ ^ (X * D)) ∧
  ∀ (s : ℂ ≃+* ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖s (S i)‖ ≤ ρ) → ‖s (val ev ψ)‖ ≤ B * 2 ^ (X * D) * ρ ^ (X * D)
def auxDef_9964 : Prop := ∃ c : ℕ, ∀ Y aux_sym_2733 : ℕ, 2 ≤ Y → 0 < aux_sym_2733 → aux_sym_2733 ≤ 2 ^ Y → ∃ l : ℕ, l.Prime ∧ Y < l ∧ l ≤ Y ^ c ∧ ¬ l ∣ aux_sym_2733
def auxDef_2625 : Prop := ∃ c : ℕ, ∀ (k : Type) [Field k] [NumberField k], Real.log |(NumberField.discr k : ℝ)| ≤
  (Module.finrank ℚ k : ℝ) ^ c * ∑ p ∈ (NumberField.discr k).natAbs.primeFactors, Real.log p
def auxDef_3853 : Prop := ∀ (k : AuxStruct297) [NumberField k] (p : ℕ), p.Prime → (p : ℤ) ∣ NumberField.discr k →
  ∃ O σ, O.valuation (p : ℂ) < 1 ∧ AuxNs3849 O σ ∧ ∃ a ∈ k, σ a ≠ a
def complexDef_83 : Prop := ∀ (k : AuxStruct297) [NumberField k] (O O' : ValuationSubring ℂ) σ,
  O.comap (algebraMap k ℂ) = O'.comap (algebraMap k ℂ) → AuxNs3849 O σ →
  ∃ σ', AuxNs3849 O' σ' ∧ ∀ a ∈ k, σ a ∈ k → σ' a = σ a
def auxDef_10264 : Prop := ∀ (k : Type) [Field k] [NumberField k] (x : k) (A : ℕ) (𝒬 : Finset ℕ), x ≠ 0 →
  (∀ p ∈ 𝒬, p.Prime ∧ ∃ (w : ValuationSubring k) (π : k), w.valuation (p : k) < 1 ∧ w.valuation π < 1 ∧
    w.valuation x ≤ w.valuation π ^ A) → A * ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight₁ x
def finrankDef_7 : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] (κ : Type) [Fintype κ]
  (y : κ → k), (∀ φ : k →+* k', Height.logHeight (φ ∘ y) ≤ Module.finrank ℚ k' * Height.logHeight y) ∧
  (∀ i j, Height.logHeight₁ (y i / y j) ≤ Height.logHeight y) ∧
  (Height.logHeight fun o : Option κ => o.elim 1 y) ≤ ∑ i, Height.logHeight₁ (y i)

def auxDef_11581 : Prop := auxDef_11478 → auxDef_10081 → auxDef_12049 → intermediateFieldComplexCardDef → auxDef_12418 → auxDef_4493 → mvpolyCardDef_18 → complexDef_549 → mvpolyComplexDef_15 → auxDef_13858 → aevalDef_7 → auxDef_9132 → AuxNs5132 → subgroupDef_57 → iUnionDef_8 →
  auxDef_8036 → auxDef_6416 → subgroupPrimeDef_4 → aux_sym_5475.aux_sym_2033 → aux_sym_5475.complexAnalyticDef_5 → aux_sym_5475.auxDef_1825 → aux_sym_3085
def auxDef_12563 : Prop := aux_sym_3096.mvpolyRingHomAevalDef → aux_sym_3096.algHomCardDef_3 → aux_sym_3096.auxDef_13006 → complexDef_207 → aux_sym_3085 → intermediateFieldComplexCardDef → auxDef_13858 → mvpolyPrimeComplexDef_2 → auxDef_9282 → auxDef_663 → numberFieldFinrankRingHomDef_47 → auxDef_9964 → auxDef_6581
def auxDef_11616 : Prop := auxDef_6581 → primeComplexDef_9 → primeComplexDef_18 → complexDef_83 → auxDef_10264 → finrankDef_7 → aux_sym_8380 → aux_sym_3740 → auxDef_11178 → numberFieldFinrankLogDef_56
def auxDef_3133 : Prop := auxDef_7942 → auxDef_7294 → aux_sym_7320.auxDef_37 → aux_sym_7072 → auxDef_2625 → auxDef_3853 → numberFieldFinrankLogDef_56 → aux_sym_2859.aux_sym_10335 → AuxNs5713 → aux_sym_7320.aux_sym_6091
end aux_sym_9078.aux_sym_6091
