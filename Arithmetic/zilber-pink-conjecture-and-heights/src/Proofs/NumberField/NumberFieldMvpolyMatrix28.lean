import Proofs.Finset.ExpFinsetCardEq2
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly11
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6)
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 AuxNs163 aux_sym_305)
open aux_sym_9078.aux_sym_7320 (AuxStruct297 AuxStruct101 AuxNs211)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def auxDef_11346 : Prop := ∀ g M m n, AuxNs34 g M → ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → aux_sym_3620.AuxNs3916 g M R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 20 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (I : AuxStruct7 g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N (𝔥 : Lie g) N₀ v (K : ℕ),
  AuxStruct249 I c₀ t τ τ' S X Z T ξ ev N → X ^ c ≤ Z → auxDef_4041 𝔥 τ → AuxNs244 𝔥 N₀ v → N₀ ≤ 2 ^ X →
  aux_sym_270 τ (X ^ c) ∨ ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (aux_sym_2733 : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧
    0 < aux_sym_2733 ∧ aux_sym_2733 ≤ 2 ^ (X + K) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ aux_sym_2733 → X ^ c < l →
    ∃ (G : AuxStruct27 g L) (aux_sym_6025 : aux_sym_4464 T →+* ℂ) (O : ValuationSubring L), AuxStruct249 I c₀ t τ τ' S X Z T ξ aux_sym_6025 N ∧
      G.AuxNs149 I c₀ l ξ ∧ G.aux_sym_2406 c₀ l (val aux_sym_6025) τ τ' ∧ AuxNs163 T (G.K T ξ) (T 0 * MvPolynomial.aeval T J) ∧
      aux_sym_3096.Over (aux_sym_1037 T) (MvPolynomial.X 0) O ∧
      (t.isLeft → ∀ σ : L ≃ₐ[AuxNs187 T] L, O.valuation (σ (ξ I.z)) < 1 → aux_sym_9697 (ξ I.ζ) G.U G.U' (aux_sym_68 O σ)) ∧
      ∀ v', ∃ B : Finset (G.K T ξ →ₐ[AuxNs187 T] L), B.card * K ≤ c * Module.finrank (AuxNs187 T) (G.K T ξ) ∧ aux_sym_305 O B ∧
        ∀ σ : L ≃ₐ[AuxNs187 T] L, O.valuation (σ (ξ I.z)) < 1 →
          AuxStruct26 l v v' (ξ I.ζ) (ξ I.z) G.U G.U' (aux_sym_68 O σ) t → aux_sym_81 (G.K T ξ) σ ∈ B
def auxDef_12792 : Prop := ∀ g M m, AuxNs34 g M → ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → aux_sym_3620.AuxNs3916 g M R₀ → m ≤ R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 30 R₀ ∧
  ∀ (I : AuxStruct7 g M m) (c₀ : aux_sym_6119 g M) (t : aux_sym_6522 g M) (τ τ' : aux_sym_3628 g)
  (k : AuxStruct297) [NumberField k] (y : Fin m → k) (𝔥 : Lie g) (N P : ℕ) (v : aux_decl_822 g ℤ) (v' : ℕ → aux_decl_822 g ℤ) (𝒬 : Finset ℕ),
  aux_sym_6738 I c₀ τ τ' (fun i => y i) → Is I P y t → y I.z ≠ 0 → auxDef_4041 𝔥 τ → AuxNs244 𝔥 N v → 2 ≤ P →
  Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
  (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
    w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → P < l →
      l ≠ p → aux_sym_10006 l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (aux_decl_215 l c₀ τ) (aux_decl_215 l c₀ τ') O t) →
  aux_sym_270 τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / P + P ^ c
def auxDef_4151 : Prop := ∀ g M, AuxNs34 g M → ∀ R₀ : ℕ, aux_sym_3620.aux_sym_6058 R₀ → aux_sym_3620.AuxNs3916 g M R₀ → ∃ c : ℕ, c ≤ aux_sym_3620.E 34 R₀ ∧
  ∀ (τ : aux_sym_3628 g) (k : AuxStruct297) [NumberField k] (c₀ : aux_sym_6119 g M) (y : aux_sym_6119 g M → k)
  (𝔥 : Lie g) (N A P : ℕ) (𝒬 : Finset ℕ), AuxStruct101 M k τ → aux_sym_9136 M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = aux_sym_177 M c₀ τ c) →
  auxDef_4041 𝔥 τ → AuxNs313 (𝔥 : Set (AuxNs196 g ℚ)) N → 2 ≤ P → 0 < A → A ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
  (∀ p ∈ 𝒬, p.Prime ∧ ¬ p ∣ M ∧ ∃ O σ, O.valuation (p : ℂ) < 1 ∧ AuxNs3849 O σ ∧ ∃ c, σ (y c) ≠ y c) →
  aux_sym_270 τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight y / A + P ^ c

end aux_sym_9078.aux_sym_6091
