import Proofs.IntermediateField.IntermediateFieldMatrixTrace2
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly26
import Proofs.Valuation.ValuationMatrixRingHom
import Proofs.MvPolynomial.MvpolyMatrixSubmodule9
import Proofs.MvPolynomial.MvpolyMatrixSubmodule31
import Proofs.Scheme.SchemeMvpolyPoly
import Proofs.Matrix.MatrixDetLinIndep4
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6)
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 AuxNs163 aux_sym_305)
open aux_sym_9078.aux_sym_7320 (AuxStruct297 AuxStruct101 AuxNs211)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g M m : ℕ}

def AuxNs2220 (a : AuxStruct24 g) (c : aux_sym_6119 g M) : Prop := ∀ i, (2 * M : ℤ) ∣ 4 * ((c i : ℕ) : ℤ) - M * a i
def finsetCardDef_52 (T : Finset (aux_sym_6119 g M)) : Prop := T.card = 4 ^ g ∧ ∀ a : AuxStruct24 g, ∃ c ∈ T, AuxNs2220 a c
def AuxNs6837 (g M : ℕ) : Prop := ∃ c : ℕ, ∀ (τ : aux_sym_3628 g) k η, AuxStruct101 M k τ → AuxNs211 M k τ η →
  ∃ N, aux_sym_7320.AuxStruct232 τ N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def AuxNs34 (g M : ℕ) : Prop :=
  16 ∣ M ∧ (∃ 𝒯, AuxNs5727 g M 𝒯 ∧ ∀ T, T ∈ 𝒯 ↔ finsetCardDef_52 T) ∧ ringHomComplexDef_52 g M ∧ AuxNs6837 g M
structure AuxStruct7 (g M m : ℕ) where
  (z ζ χ χ' : Fin m)
  (u u' ρ ρ' : aux_sym_6119 g M → Fin m)
abbrev aux_sym_6522 (g M : ℕ) := (Finset (aux_sym_6119 g M) × aux_sym_6119 g M) ⊕ (Finset (aux_sym_6119 g M) × (aux_sym_6119 g M → ℕ) × aux_sym_6119 g M)
def Is {F : Type} [CommRing F] (I : AuxStruct7 g M m) (X : ℕ) (ξ : Fin m → F) : aux_sym_6522 g M → Prop
  | .inl (T, c₁) => finsetCardDef_52 T ∧ ξ I.χ * ∏ c ∈ T, ξ (I.u c) = 1 ∧ ξ I.χ' * ∏ c ∈ T, ξ (I.u' c) = 1 ∧
      ξ I.z = ξ (I.u c₁) - ξ (I.u' c₁) ∧ ∀ c, ξ (I.u c) - ξ (I.u' c) = ξ I.z * ξ (I.ρ c)
  | .inr (Z, a, c₁) => c₁ ∉ Z ∧ 0 < a c₁ ∧ (∀ c, a c ≤ X) ∧ ξ I.z = ξ (I.u c₁) ∧ (∀ c, ξ (I.u' c) = ξ (I.u c)) ∧
      (∀ c ∈ Z, ξ (I.u c) = 0) ∧
      (∀ c ∉ Z, ξ (I.u c) ^ a c₁ = ξ I.z ^ a c * ξ (I.ρ c) ∧ ξ (I.ρ c) * ξ (I.ρ' c) = 1) ∧
      (∃ T, finsetCardDef_52 T ∧ Disjoint T Z) ∧ ∃ b : AuxStruct24 g, ∀ c, AuxNs2220 b c → c ∈ Z ∨ 0 < a c
def aux_sym_6738 (I : AuxStruct7 g M m) (c₀ : aux_sym_6119 g M) (τ τ' : aux_sym_3628 g) (ξ : Fin m → ℂ) : Prop :=
  τ ∈ aux_sym_5808 g ∧ τ' ∈ aux_sym_5808 g ∧ aux_sym_9136 M τ c₀ ≠ 0 ∧ aux_sym_9136 M τ' c₀ ≠ 0 ∧ ξ I.ζ = ex (1 / (8 * M ^ 2)) ∧
    ∀ c, ξ (I.u c) = aux_sym_177 M c₀ τ c ∧ ξ (I.u' c) = aux_sym_177 M c₀ τ' c
def aux_decl_215 (l : ℕ) (c₀ : aux_sym_6119 g M) (τ : aux_sym_3628 g) (a : AuxStruct24 g) : ℂ := aux_sym_3191 (2 * l) τ a / aux_sym_9136 M τ c₀
def aux_sym_5904 (N : ℕ) (a : AuxNs196 g ℤ) : Prop := AuxNs1940 N a 1 ∨ AuxNs1940 N a (-1)

section
variable {F : Type} [Field F] (l : ℕ) (v v' : aux_decl_822 g ℤ) (ω z : F) (U U' : AuxStruct24 g → F) (O : ValuationSubring F)
def AuxNs297 (a : AuxNs196 g ℤ) : Prop := ∃ k : ℕ, ∀ x, O.valuation (U x - ω ^ k * U' (a *ᵥ x)) < 1
def aux_sym_9697 : Prop := ∃ γ : aux_sym_5458 g, aux_sym_5904 32 γ.1 ∧ AuxNs297 ω U U' O γ.1
def aux_sym_7762 (N : AuxNs196 g ℤ) : Prop := aux_sym_4569 l (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) ∧ aux_sym_4569 l (aux_decl_677 N * v - v * aux_decl_677 N)
def aux_sym_9112 (a η : AuxStruct24 g) (D k : ℕ) : Prop :=
  0 < D ∧ O.valuation (U ((4 : ℤ) • a + (2 * l : ℤ) • η)) ^ D = O.valuation z ^ k
def aux_sym_10966 (N : AuxNs196 g ℤ) (s : ℤ) (a : AuxStruct24 g) (D k : ℕ) : Prop :=
  ∃ b t : ℤ, ¬ (l : ℤ) ∣ t ∧ t * (s * l ^ 2 * k - D * aux_sym_251 (N *ᵥ a) a) = D * l * b
def AuxStruct26 : aux_sym_6522 g M → Prop
  | .inl _ => ∃ γ : aux_sym_5458 g, aux_sym_5904 32 γ.1 ∧ AuxNs297 ω U U' O γ.1 ∧ aux_sym_4569 l (auxDef_6169 γ * v - v' * auxDef_6169 γ)
  | .inr _ => ∃ N s, ¬ (l : ℤ) ∣ s ∧ aux_sym_7762 l v N ∧ ∀ a, ∃ η D k, aux_sym_9112 l z U O a η D k ∧ aux_sym_10966 l N s a D k
def aux_sym_10006 : aux_sym_6522 g M → Prop
  | .inl _ => ∀ γ : aux_sym_5458 g, aux_sym_5904 32 γ.1 → AuxNs297 ω U U' O γ.1 → aux_sym_4569 l (auxDef_6169 γ * v - v' * auxDef_6169 γ)
  | .inr _ => ∃ N s, ¬ (l : ℤ) ∣ s ∧ aux_sym_7762 l v N ∧ ∀ a η D k, aux_sym_9112 l z U O a η D k → aux_sym_10966 l N s a D k
end
def AuxNs3849 (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) : Prop :=
  ∀ a, IsAlgebraic ℚ a → a ∈ O → O.valuation (σ a - a) < 1

section
variable {n : ℕ} {L : Type} [Field L] [CharZero L]
structure AuxStruct27 (g : ℕ) (L : Type) [Field L] where
  ζ : ℤ → L
  (U U' : AuxStruct24 g → L)
  j : L →+* ℂ
  (τ τ' : aux_sym_3628 g)
structure AuxStruct27.AuxNs149 (G : AuxStruct27 g L) (I : AuxStruct7 g M m) (c₀ : aux_sym_6119 g M) (l : ℕ) (ξ : Fin m → L) : Prop where
  loc : aux_sym_6738 I c₀ G.τ G.τ' fun i => G.j (ξ i)
  root : ∀ k, G.j (G.ζ k) = aux_sym_10798 (2 * l) k
  sys : ∀ a, G.j (G.U a) = aux_decl_215 l c₀ G.τ a ∧ G.j (G.U' a) = aux_decl_215 l c₀ G.τ' a
def AuxStruct27.aux_sym_2406 (G : AuxStruct27 g L) (c₀ : aux_sym_6119 g M) (l : ℕ) (φ : L → ℂ) (τ τ' : aux_sym_3628 g) : Prop :=
  (∀ k, φ (G.ζ k) = aux_sym_10798 (2 * l) k) ∧ ∀ a, φ (G.U a) = aux_decl_215 l c₀ τ a ∧ φ (G.U' a) = aux_decl_215 l c₀ τ' a
def AuxStruct27.K (G : AuxStruct27 g L) (T : Fin (n + 1) → L) (ξ : Fin m → L) : IntermediateField (AuxNs187 T) L :=
  IntermediateField.adjoin (AuxNs187 T) (Set.range ξ ∪ Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
def aux_sym_81 {K : Type} [Field K] [Algebra K L] (E : IntermediateField K L) (σ : L ≃ₐ[K] L) : E →ₐ[K] L :=
  σ.toAlgHom.comp E.val
def aux_sym_68 {K : Type} [Field K] [Algebra K L] (O : ValuationSubring L) (σ : L ≃ₐ[K] L) : ValuationSubring L :=
  O.comap (σ : L →+* L)
def auxDef_9977 (T : Fin (n + 1) → L) (E : IntermediateField (AuxNs187 T) L) (ev : aux_sym_4464 T →+* ℂ) (w : ValuationSubring ℂ)
    (O : ValuationSubring L) : Prop :=
  ∀ a ∈ aux_decl_700 T, a ∈ E → O.valuation a < 1 → w.valuation (val ev a) < 1
structure AuxStruct249 (I : AuxStruct7 g M m) (c₀ : aux_sym_6119 g M) (t : aux_sym_6522 g M) (τ τ' : aux_sym_3628 g) (S : Fin m → ℂ) (X Z : ℕ)
    (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : aux_sym_4464 T →+* ℂ) (N : ℕ) : Prop where
  two : 2 ≤ X
  mod : AuxNs400 S X Z T ξ ev N
  div : ∃ Q : MvPolynomial (Fin m) ℤ, aux_sym_3096.aux_sym_4958 Q X (2 ^ X) ∧ T 0 = ξ I.z * MvPolynomial.aeval ξ Q
  loc : aux_sym_6738 I c₀ τ τ' S
  ty : Is I X ξ t
def aux_sym_4323 (w : Fin (n + 1) → ℂ) : Option (Fin n) → ℂ := fun o => w ((finSuccEquiv n).symm o)
def mvpolyOptionDef (J : MvPolynomial (Fin (n + 1)) ℤ) : MvPolynomial (Option (Fin n)) ℤ :=
  MvPolynomial.rename (finSuccEquiv n) (MvPolynomial.X 0 * J)
abbrev aux_sym_4230 (g n m : ℕ) := aux_sym_953 (g + g) (Option (Fin n)) (Fin m)
def aux_decl_162 (q : AuxNs473 (g + g) (Fin m)) : aux_sym_3628 g := sym (auxDef_10143 false q.1)
def aux_decl_177 (q : AuxNs473 (g + g) (Fin m)) : aux_sym_3628 g := sym (auxDef_10143 true q.1)
structure AuxNs2555 (I : AuxStruct7 g M m) (c₀ : aux_sym_6119 g M) (T : Fin (n + 1) → L) (ξ : Fin m → L) (Y : ℕ)
    (J : MvPolynomial (Fin (n + 1)) ℤ) (S : Set (aux_sym_4230 g n m)) (Γ : Subgroup (aux_sym_5458 (g + g)))
    (ρ : Bool → Γ →* aux_sym_5458 g) : Prop where
  nd : ¬ MvPolynomial.X 0 ∣ J
  size : AuxNs32 Y (mvpolyOptionDef J)
  deg : J.totalDegree ≤ Y
  aux_sym_5928 : MvpolySubgroupComplexStruct6 (mvpolyComplexDef_27 (mvpolyOptionDef J)) S Γ
  hs : ∀ p ∈ S, p.2.1 ∈ aux_sym_5475.aux_sym_7103 (g + g)
  aux_sym_2144 : ∀ γ : Γ, ∀ p ∈ S, aux_decl_162 (aux_sym_5475.aux_sym_5466 γ.1 p.2) = aux_sym_47 (ρ false γ).1 (aux_decl_162 p.2) ∧
    aux_decl_177 (aux_sym_5475.aux_sym_5466 γ.1 p.2) = aux_sym_47 (ρ true γ).1 (aux_decl_177 p.2)
  conn : IsConnected S
  aux_sym_7739 : aux_sym_788 S Γ ρ
  four : ∀ γ ∈ Γ, AuxNs1940 4 γ.1 1
  st : ∀ j γ, ρ j γ ∈ aux_sym_472 g M ∧ AuxNs1940 4 (ρ j γ).1 1
  fld_984 : subgroupFinsetCardDef Y S Γ
  aux_sym_8060 : ∀ p ∈ S, aux_sym_6738 I c₀ (aux_decl_162 p.2) (aux_decl_177 p.2) p.2.2 ∧ ∃ φ : aux_sym_4464 T →+* ℂ,
    p.1 = aux_sym_4323 (fun i => val φ (T i)) ∧ ∀ i, p.2.2 i = val φ (ξ i)
  sep : ∀ (σ : L ≃ₐ[AuxNs187 T] L) i, σ (ξ i) ≠ ξ i → ∃ b ∈ aux_sym_4464 T, ∃ k : ℕ, (σ (ξ i) - ξ i) * b = (T 0 * aux_sym_1037 T J) ^ k
end

def auxDef_7942 : Prop := ∀ g, AuxNs1460 fun M => ∃ 𝒯, AuxNs5727 g M 𝒯 ∧ ∀ T, T ∈ 𝒯 ↔ finsetCardDef_52 T
def aux_sym_7072 : Prop := ∀ g, AuxNs1460 fun M => ∃ A B : ℕ, ∀ (τ : aux_sym_3628 g) (k : AuxStruct297) [NumberField k] (c₀ : aux_sym_6119 g M) (y : aux_sym_6119 g M → k),
  AuxStruct101 M k τ → aux_sym_9136 M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = aux_sym_177 M c₀ τ c) →
    Height.logHeight y ≤ A * (Module.finrank ℚ k : ℝ) ^ B * (1 + Real.log |(NumberField.discr k : ℝ)|)
def numberFieldFinrankLogDef_56 : Prop := ∀ g M, AuxNs34 g M → ∃ c : ℕ, ∀ (τ : aux_sym_3628 g) (k : AuxStruct297) [NumberField k] (c₀ : aux_sym_6119 g M) (y : aux_sym_6119 g M → k)
  (𝔥 : Lie g) (N A P : ℕ) (𝒬 : Finset ℕ), AuxStruct101 M k τ → aux_sym_9136 M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = aux_sym_177 M c₀ τ c) →
  auxDef_4041 𝔥 τ → AuxNs313 (𝔥 : Set (AuxNs196 g ℚ)) N → 2 ≤ P → 0 < A → A ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
  (∀ p ∈ 𝒬, p.Prime ∧ ¬ p ∣ M ∧ ∃ O σ, O.valuation (p : ℂ) < 1 ∧ AuxNs3849 O σ ∧ ∃ c, σ (y c) ≠ y c) →
  aux_sym_270 τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight y / A + P ^ c
def auxDef_6581 : Prop := ∀ g M m, AuxNs34 g M → ∃ c : ℕ, ∀ (I : AuxStruct7 g M m) (c₀ : aux_sym_6119 g M) (t : aux_sym_6522 g M) (τ τ' : aux_sym_3628 g)
  (k : AuxStruct297) [NumberField k] (y : Fin m → k) (𝔥 : Lie g) (N P : ℕ) (v : aux_decl_822 g ℤ) (v' : ℕ → aux_decl_822 g ℤ) (𝒬 : Finset ℕ),
  aux_sym_6738 I c₀ τ τ' (fun i => y i) → Is I P y t → y I.z ≠ 0 → auxDef_4041 𝔥 τ → AuxNs244 𝔥 N v → 2 ≤ P →
  Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
  (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
    w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → P < l →
      l ≠ p → aux_sym_10006 l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (aux_decl_215 l c₀ τ) (aux_decl_215 l c₀ τ') O t) →
  aux_sym_270 τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / P + P ^ c
def aux_sym_3085 : Prop := ∀ g M m n, AuxNs34 g M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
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
end aux_sym_9078.aux_sym_6091
