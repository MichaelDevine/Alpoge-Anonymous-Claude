import Proofs.IntermediateField.IntermediateFieldSubmoduleLinIndep5

noncomputable section

namespace aux_sym_5167.AuxNs6291.Pair

open Module IntermediateField
open scoped NNReal Classical

set_option linter.unusedVariables false

def AuxNs164 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (E : AuxNs84 k F)
  (U : Submodule k F), U ≤ aux_sym_2217 k E → E.aux_sym_377 + 2 < 2 * finrank k U → 2 ≤ finrank k U →
    adjoin k {f | ∃ u ∈ U, ∃ u' ∈ U, f = u / u'} = ⊤

def auxDef_2983 : Prop := ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [AuxNs699 k F]
  [AuxNs699 k F'] (X : Frame k F) (X' : Frame k F') (g : ℕ) (U : Submodule k (F × F')), AuxNs4045 X X' g U →
  2 * g + 1 < finrank k U → ∃ n : ℕ, ∃ p ∈ U ^ n, p.1 ≠ 0 ∧ p.2 = 0

def AuxNs57 : Prop := ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [AuxNs699 k F]
  [AuxNs699 k F'] (X : Frame k F) (X' : Frame k F') (g : ℕ) (U : Submodule k (F × F')), AuxNs4045 X X' g U →
  2 * g + 1 < finrank k U → ∀ E E', U.map (.fst k F F') ≤ aux_sym_2217 k E → aux_sym_311 (U.map (.snd k F F')) E' →
    ∃ U₁ ≤ U, ∃ E₁ : AuxNs84 k F, finrank k U₁ + 1 = finrank k U ∧ E₁.aux_sym_377 + 1 = E.aux_sym_377 ∧
      U₁.map (.fst k F F') ≤ aux_sym_2217 k E₁ ∧ aux_sym_311 (U₁.map (.snd k F F')) E'

def finrankSubmoduleDef_4 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (X : Frame k F)
  (U : Submodule k F) (c : ℕ), U ≤ X.R 2 0 → 3 * aux_sym_2928 k F ≤ finrank k U + c + 3 → c + 4 ≤ aux_sym_2928 k F →
    ∃ E, aux_sym_311 U E ∧ 4 * (aux_sym_2928 k F : ℤ) - 4 - c ≤ E.aux_sym_377 ∧ E.aux_sym_377 ≤ 4 * (aux_sym_2928 k F : ℤ) - 4

def aux_sym_2892 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (U : Submodule k F)
  (E E₀ : AuxNs84 k F), aux_sym_311 U E → 2 ≤ finrank k U → ∃ s ∈ U, ∃ s' ∈ U, ∃ Γ : Finset (aux_sym_9762 k F), s ≠ 0 ∧ s' ≠ 0 ∧
    (Γ.card : ℤ) = E.aux_sym_377 ∧ ∀ P ∈ Γ, E₀ P = 0 ∧ P.aux_sym_61 s = 1 ∧ P.aux_sym_61 s' = 0

def AuxNs1944 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (X : Frame k F)
  (U : Submodule k F) (c : ℕ) (Γ : Finset (aux_sym_9762 k F)), U ≤ X.R 2 0 → 3 * aux_sym_2928 k F ≤ finrank k U + c + 3 →
  100 ≤ aux_sym_2928 k F → Γ.card ≤ 4 * aux_sym_2928 k F → (∀ P ∈ Γ, X.K P = 0) →
    ∃ W ≤ U ^ 5, Module.Finite k W ∧ Γ.card ≤ finrank k W + 25 * c ∧ ∀ w ∈ W, (∀ P ∈ Γ, P.aux_decl_218 0 w) ∧
      ((∀ P ∈ Γ, P.aux_decl_218 1 w) → w = 0)

def AuxStruct14 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (s s' : F)
  (Γ : Finset (aux_sym_9762 k F)) (W : Submodule k F) (n : ℕ), s ≠ 0 → s' ≠ 0 → (∀ P ∈ Γ, P.aux_sym_61 s = 1 ∧ P.aux_sym_61 s' = 0) →
  Module.Finite k W → (∀ w ∈ W, (∀ P ∈ Γ, P.aux_decl_218 0 w) ∧ ((∀ P ∈ Γ, P.aux_decl_218 1 w) → w = 0)) →
    (n + 1) * finrank k W ≤ finrank k (Submodule.span k {s, s'} ^ n * W : Submodule k F)

def auxDef_5626 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (X : Frame k F)
  (U U₁ : Submodule k F) (c : ℕ) (E : AuxNs84 k F), U ≤ X.R 2 0 → U₁ ≤ U → 3 * aux_sym_2928 k F ≤ finrank k U + c + 3 →
  100 ≤ aux_sym_2928 k F → aux_sym_311 U₁ E → 2 ≤ finrank k U₁ → 4 * (aux_sym_2928 k F : ℤ) - 4 - c ≤ E.aux_sym_377 →
  E.aux_sym_377 ≤ 4 * (aux_sym_2928 k F : ℤ) - 4 →
    96 * (4 * (aux_sym_2928 k F : ℤ) - 4 - 26 * c) ≤ finrank k (U₁ ^ 95 * U ^ 5 : Submodule k F)

def finrankSubmoduleDef_7 : Prop := ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [AuxNs699 k F]
  [AuxNs699 k F'] (X : Frame k F) (X' : Frame k F') (g : ℕ) (U : Submodule k (F × F')), AuxNs4045 X X' g U →
  ∀ c, 3 * g ≤ finrank k U + c + 3 → 100 * c ≤ g → 1000 ≤ g → 400 * g ≤ finrank k (U ^ 100 : Submodule k _)

def AuxNs3 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (X : Frame k F) (σ : k ≃+* k),
  ∃ (F' : Type) (_ : Field F') (_ : Algebra k F') (_ : AuxNs699 k F') (X' : Frame k F') (j : F ≃+* F'),
    (∀ c, j (algebraMap k F c) = algebraMap k F' (σ c)) ∧ aux_sym_2928 k F' = aux_sym_2928 k F ∧
      ∀ n q, q ∈ X.R n 0 ↔ j q ∈ X'.R n 0

def AuxStruct2 : Prop := ∀ (Ω V V' V'' : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  [AddCommGroup V''] [Module Ω V''] (b : Valuation Ω ℝ≥0) (A : Set V),
  (∀ (ν : V' → ℝ≥0) (W' : Submodule Ω V') (f : V →ₗ[Ω] V') (s : ℝ≥0), AuxNs420 b ν W' → (∀ v ∈ A, f v ∈ W' ∧ ν (f v) ≤ s) →
    ∀ v ∈ Submodule.span Ω A, ν (f v) ≤ s * aux_sym_156 b A v) ∧
  (∀ (r : ℕ) (e : Fin r → V), LinearIndependent Ω e → (∀ i, e i ∈ A) →
    (∀ v ∈ A, ∃ c : Fin r → Ω, (∀ i, b (c i) ≤ 1) ∧ v = ∑ i, c i • e i) → AuxNs3290 b (aux_sym_156 b A) e) ∧
  (∀ A₁ : Set V, A ⊆ A₁ → ∀ v ∈ Submodule.span Ω A, aux_sym_156 b A₁ v ≤ aux_sym_156 b A v) ∧
  ∀ (A' : Set V') (A'' : Set V'') (f : V →ₗ[Ω] V' →ₗ[Ω] V''), (∀ v ∈ A, ∀ v' ∈ A', f v v' ∈ A'') →
    ∀ v ∈ Submodule.span Ω A, ∀ v' ∈ Submodule.span Ω A', aux_sym_156 b A'' (f v v') ≤ aux_sym_156 b A v * aux_sym_156 b A' v'

def auxDef_204 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t → ∀ N : AuxNs345 L t,
  (∀ σ : Ω ≃ₐ[L⟮t⟯] Ω, (∃ c ∈ N.1, σ c ≠ c) → AuxNs46 (auxDef_11864 N σ)) ∧ (finrank L⟮t⟯ N.1 = 1 → N.aux_decl_336 = -2) ∧
  (finrank L⟮t⟯ N.1 ≠ 1 →
    ∃ σ : Ω ≃ₐ[L⟮t⟯] Ω, (∃ c ∈ N.1, σ c ≠ c) ∧ N.aux_decl_336 + 2 ≤ finrank L⟮t⟯ N.1 * aux_sym_181 (auxDef_11864 N σ))

def AuxNs200 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t → ∀ (V : Type) [AddCommGroup V]
  [Module Ω V] (ν : aux_sym_3292 L t → V → ℝ≥0) (W : Submodule Ω V), AuxNs1126 ν W →
  (∀ a ε : ℝ, 0 < ε → 0 ≤ a → (∀ W' ≤ W, aux_sym_2348 ν W' ≤ 0) →
    ∃ U ≤ W, a * (finrank Ω W - finrank Ω U : ℝ) ≤ ε - aux_sym_2348 ν W ∧ finrankSubmoduleNnrealDef_4 ν U (a + ε)) ∧
  (∀ ν' a, AuxNs1126 ν' W → (∀ b, ∀ v ∈ W, ν' b v ≤ ν b v) → finrankSubmoduleNnrealDef_4 ν W a → finrankSubmoduleNnrealDef_4 ν' W a) ∧
  (∀ a : ℝ, (∀ v ∈ W, v ≠ 0 → aux_sym_6081 ν v ≤ a) → aux_sym_2348 ν W ≤ finrank Ω W * a) ∧ aux_sym_2348 ν (⊥ : Submodule Ω V) = 0

def AuxNs39 : Prop := algHomNnrealDef_9 fun L Ω _ _ _ t N σ V V' _ _ _ _ r j ν ν' e =>
  LinearIndependent Ω (j ∘ e) ∧ AuxNs1126 ν' (.span Ω (Set.range (j ∘ e))) ∧
  aux_sym_2348 ν' (.span Ω (Set.range (j ∘ e))) = aux_sym_2348 ν (.span Ω (Set.range e)) ∧
  (∀ v, v ∈ Submodule.span Ω (Set.range e) ↔ j v ∈ Submodule.span Ω (Set.range (j ∘ e))) ∧
  (∀ v ∈ Submodule.span Ω (Set.range e), v ≠ 0 → aux_sym_6081 ν' (j v) = aux_sym_6081 ν v) ∧
  ∀ N' : AuxNs345 L t, N.1 ≤ N'.1 → IsGalois L⟮t⟯ N'.1 → aux_sym_309 N' ν e ∧ aux_sym_309 N' ν' (j ∘ e)

def submoduleExpNnrealDef : Prop := algHomNnrealDef_9 fun L Ω _ _ _ t N σ V V' _ _ _ _ r j ν ν' e => ∀ b,
  Submodule.span Ω (aux_decl_353 N σ j ν ν' e b) = both Ω j e ∧ AuxNs420 b.1 (aux_sym_1470 N σ j ν ν' e b) (both Ω j e) ∧
  drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (aux_sym_1470 N σ j ν ν' e b) (both Ω j e) = r * auxDef_11864 N σ b ∧
  ∀ p ∈ both Ω j e, ν b p.1 ⊔ ν' b p.2 ≤ aux_sym_1470 N σ j ν ν' e b p ∧
    Real.exp (-auxDef_11864 N σ b) * aux_sym_1470 N σ j ν ν' e b p ≤ (ν b p.1 ⊔ ν' b p.2 : ℝ≥0)

def finrankSubmoduleDef_8 : Prop := algHomNnrealDef_9 fun L Ω _ _ _ t N σ V V' _ _ _ _ r j ν ν' e =>
  AuxNs1126 (aux_sym_1470 N σ j ν ν' e) (both Ω j e) ∧
  aux_sym_2348 (aux_sym_1470 N σ j ν ν' e) (both Ω j e) = 2 * aux_sym_2348 ν (.span Ω (Set.range e)) - r * aux_sym_181 (auxDef_11864 N σ) ∧
  ∀ J ≤ both Ω j e, ∀ a : ℝ, (∀ v ∈ Submodule.span Ω (Set.range e), v ≠ 0 → aux_sym_6081 ν v ≤ a) →
    aux_sym_2348 (aux_sym_1470 N σ j ν ν' e) J + (finrank Ω J - r : ℝ) * aux_sym_181 (auxDef_11864 N σ) ≤ finrank Ω J * a

def AuxNs385 : Prop := algHomNnrealDef_9 fun L Ω _ _ _ t N σ V V' _ _ _ _ r j ν ν' e =>
  (∀ b (a : Fin r → Ω) i, b.1 (a i) ≤ ν b (∑ l, a l • e l)) →
  2 * aux_sym_2348 ν (.span Ω (Set.range e)) ≤ aux_sym_2348 (aux_sym_1470 N σ j ν ν' e) (.span Ω (Set.range fun i => (e i, j (e i)))) ∧
  ∀ W' ≤ Submodule.span Ω (Set.range fun i => (e i, j (e i))), aux_sym_2348 (aux_sym_1470 N σ j ν ν' e) W' ≤ 0

def Dual : Prop := auxDef_6787 fun _ Ω F _ _ _ _ _ _ _ C => ∀ (r : ℕ) d₀ (d : Fin r → _) a₀ a, DerivationAlgHomCardStruct C d₀ d a₀ a →
  ∃ e : Fin r → F, LinearIndependent Ω e ∧
    Submodule.span Ω (Set.range e) = .span Ω {q | q ∈ C.X.R 2 0 ∧ aux_sym_1211 C.X a₀ q = 0} ∧ (∀ γ i, C.ρ γ (e i) = e i) ∧
    ∀ c : Fin r → Ω, ∑ l, c l • e l ∈ C.X.R 2 0 ∧ aux_sym_1211 C.X a₀ (∑ l, c l • e l) = 0 ∧
      ∀ i, aux_sym_1211 C.X (a i) (∑ l, c l • e l) = c i

def submoduleLinIndepRingHomDef : Prop := auxDef_6787 fun L Ω F _ _ _ _ _ _ t C => ∀ (σ : Ω ≃ₐ[L⟮t⟯] Ω) (F' : Type) [Field F'] [Algebra Ω F']
  (j : F ≃+* F'), (∃ c ∈ C.N.1, σ c ≠ c) → (∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) →
  ∃ ν' : ℤ → aux_sym_3292 L t → F' → ℝ≥0,
  (∀ n ≥ (2 : ℤ), ∀ (r : ℕ) (e : Fin r → F), LinearIndependent Ω e → (∀ i, e i ∈ C.X.R n 0) →
    (∀ γ i, C.ρ γ (e i) = e i) → AuxNs6310 C.N σ j.toAddEquiv (C.hat n) (ν' n) e ∧
      ∀ q, q ∈ aux_sym_138 C.N e ↔ q ∈ Submodule.span Ω (Set.range e) ∧ ∀ γ, C.ρ γ q = q) ∧
  ∀ (r : ℕ) (e : Fin r → F) (U : Submodule Ω (F × F')) (a : ℝ), LinearIndependent Ω e → (∀ i, e i ∈ C.X.R 2 0) →
    (∀ γ i, C.ρ γ (e i) = e i) → U ≤ both Ω j.toAddEquiv e → finrankSubmoduleNnrealDef_4 (aux_sym_1470 C.N σ j.toAddEquiv (C.hat 2) (ν' 2) e) U a →
    ∀ n : ℕ, ∃ (s : ℕ) (f : Fin s → F), LinearIndependent Ω f ∧
      Submodule.span Ω (Set.range f) = C.X.R (2 * (n + 1)) 0 ∧ (∀ γ i, C.ρ γ (f i) = f i) ∧
      U ^ (n + 1) ≤ both Ω j.toAddEquiv f ∧
      finrankSubmoduleNnrealDef_4 (aux_sym_1470 C.N σ j.toAddEquiv (C.hat (2 * (n + 1))) (ν' (2 * (n + 1))) f) (U ^ (n + 1)) ((n + 1) * a)

def auxDef_3131 : Prop := AuxNs2638 → AuxNs164
def AuxNs5005 : Prop := AuxNs2638 → AuxNs164 → auxDef_2983
def AuxNs6565 : Prop := AuxNs2638 → auxDef_2983 → AuxNs57
def auxDef_8185 : Prop := AuxNs2638 → finrankSubmoduleDef_4
def auxDef_4377 : Prop := AuxNs2638 → aux_sym_2892
def auxDef_3450 : Prop := AuxNs2638 → AuxNs1944
def auxDef_3401 : Prop := AuxNs2638 → AuxStruct14
def AuxNs5639 : Prop := AuxNs2638 → aux_sym_2892 → AuxNs1944 → AuxStruct14 → auxDef_5626
def auxDef_10862 : Prop := AuxNs2638 → AuxNs57 → finrankSubmoduleDef_4 → auxDef_5626 → finrankSubmoduleDef_7
def auxDef_2981 : Prop := AuxNs2638 → AuxNs3
def auxDef_3941 : Prop := AuxStruct2
def auxDef_11819 : Prop := AuxNs2638 → ValuationNormNnrealStruct → auxDef_204
def auxDef_8370 : Prop := ValuationNormNnrealStruct → AuxNs200
def auxDef_8110 : Prop := ValuationNormNnrealStruct → AuxNs39
def auxDef_6196 : Prop := ValuationNormNnrealStruct → AuxStruct2 → AuxNs39 → submoduleExpNnrealDef
def auxDef_3689 : Prop := ValuationNormNnrealStruct → auxDef_204 → AuxNs200 → AuxNs39 → submoduleExpNnrealDef → finrankSubmoduleDef_8
def auxDef_2755 : Prop := ValuationNormNnrealStruct → AuxStruct2 → auxDef_204 → AuxNs200 → AuxNs39 → submoduleExpNnrealDef → finrankSubmoduleDef_8 → AuxNs385
def auxDef_1311 : Prop := AuxNs2638 → auxDef_126 → Dual
def auxDef_722 : Prop := AuxNs2638 → ValuationNormNnrealStruct → submoduleLinIndepDef_2 → AuxStruct2 → AuxNs200 → AuxNs39 → submoduleExpNnrealDef → finrankSubmoduleDef_8 → submoduleLinIndepRingHomDef
def auxDef_3559 : Prop := AuxNs2638 → ValuationNormNnrealStruct → submoduleLinIndepDef_2 → AuxNs80 → AuxNs20 → finrankSubmoduleDef_7 → AuxNs3 → auxDef_204 → AuxNs200 →
  AuxNs39 → finrankSubmoduleDef_8 → AuxNs385 → Dual → submoduleLinIndepRingHomDef → Core

end aux_sym_5167.AuxNs6291.Pair
