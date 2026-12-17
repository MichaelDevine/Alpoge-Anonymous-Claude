module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldKaehler6
public import Proofs.Derivation.DerivationMvpolyPolyDefs3

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
open Module Polynomial IntermediateField aux_sym_5167.V Finset AuxNs3019.AuxNs6255

structure AuxNs143 (k K : Type) [Field k] [Field K] [Algebra k K] where
  t : K
  transcendental : Transcendental k t
  m : ℕ
  ω : Basis (Fin (m + 1)) k⟮t⟯ K
  d : Fin (m + 1) → ℕ
  fld_2087 : ω 0 = 1
  d_zero : d 0 = 0
  d_pos : ∀ l, l ≠ 0 → 0 < d l
  aux_sym_4869 : ∀ l, l ≠ 0 → Algebra.trace k⟮t⟯ K (ω l) = 0
  table : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → k[X]
  mul_eq : ∀ l l', ω l * ω l' = ∑ a, aeval t (table l l' a) * ω a
  poly_fld_10 : ∀ l l' a, table l l' a ≠ 0 → (table l l' a).natDegree + d a ≤ d l + d l'
  dual : Fin (m + 1) → K
  aux_sym_1202 : ∀ l l', Algebra.trace k⟮t⟯ K (ω l * dual l') = if l = l' then 1 else 0
  D : Derivation k K K
  fld_969 : D t = 1

section Defs
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def AuxNs19 (k : Type) [Field k] [Algebra k K] (t s : K) : Prop :=
  s • KaehlerDifferential.D k K t ∈ aux_decl_512 k K

abbrev AuxNs143.AuxNs73 (𝓑 : AuxNs143 k K) : Type := (l : Fin (𝓑.m + 1)) × Fin (𝓑.d l - 1)

def AuxNs143.aux_sym_198 (𝓑 : AuxNs143 k K) (a : 𝓑.AuxNs73) : K := 𝓑.t ^ (a.2 : ℕ) * 𝓑.dual a.1

def AuxNs143.auxDef_101 (𝓑 : AuxNs143 k K) : Prop := ∀ a, AuxNs19 k 𝓑.t (𝓑.aux_sym_198 a)

structure AuxNs216 (D : Derivation k K K) (ι : Type) [DecidableEq ι] : Type 1 where
  L : Type
  [field : Field L]
  [charZero : CharZero L]
  [algebra : Algebra k L]
  x : ι → K →ₐ[k] L
  independent : ∀ i (n : ℕ) (f : Fin n → K), LinearIndependent k f →
    LinearIndependent (adjoin k (⋃ j ∈ ({i}ᶜ : Set ι), Set.range (x j))) (x i ∘ f)
  adjoin_eq : adjoin k (⋃ j, Set.range (x j)) = ⊤
  pd : ι → Derivation k L L
  fld_2950 : ∀ i j f, pd i (x j f) = if i = j then x i (D f) else 0

attribute [instance] AuxNs216.field AuxNs216.charZero AuxNs216.algebra

def AuxNs216.aux_decl_864 {D : Derivation k K K} {ι : Type} [DecidableEq ι] (P : AuxNs216 D ι) (I : Set ι) :
    IntermediateField k P.L :=
  adjoin k (⋃ j ∈ I, Set.range (P.x j))

def aux_sym_8458 {𝓑 : AuxNs143 k K} {ι : Type} [DecidableEq ι] (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)) (j : 𝓑.AuxNs73 ⊕ ι)
    (a : 𝓑.AuxNs73) : P.L :=
  P.x j (𝓑.aux_sym_198 a)

end Defs

def AuxNs6020 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], AuxNs699 k K →
  ∀ t : K, Transcendental k t → ∃ 𝓑 : AuxNs143 k K, 𝓑.t = t ∧
    (∀ f : K, IsIntegral (Algebra.adjoin k {t}) f → ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval t (c l) * 𝓑.ω l) ∧
    ∀ f : K, IsIntegral (Algebra.adjoin k {t⁻¹}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval t⁻¹ (c l) * (𝓑.ω l / t ^ 𝓑.d l)

def AuxNs1765 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t s : K), Transcendental k t →
  FiniteDimensional k⟮t⟯ K →
    ((∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → t ∈ O → s • KaehlerDifferential.D k K t ∈
        Submodule.span k {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u}) ↔
      ∀ f : K, IsIntegral (Algebra.adjoin k {t}) f → (Algebra.trace k⟮t⟯ K (s * f) : K) ∈ Algebra.adjoin k {t})

def kaehlerSubmoduleLinIndepDef_2 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : AuxNs143 k K),
  LinearIndependent k 𝓑.aux_sym_198 ∧ (∀ s, AuxNs19 k 𝓑.t s → s ∈ Submodule.span k (Set.range 𝓑.aux_sym_198)) ∧
    AuxNs3019.AuxNs6255.aux_sym_2928 k K ≤ Fintype.card 𝓑.AuxNs73 ∧
      (𝓑.auxDef_101 → AuxNs3019.AuxNs6255.aux_sym_2928 k K = Fintype.card 𝓑.AuxNs73) ∧
        Function.Bijective fun s : K => s • KaehlerDifferential.D k K 𝓑.t

def auxDef_5886 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], AuxNs699 k K →
  ∀ t : K, Transcendental k t → ∃ 𝓑 : AuxNs143 k K, 𝓑.t = t ∧ 𝓑.auxDef_101

def aux_decl_755 (n : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], AuxNs699 k K →
  ∀ (t s : K), Transcendental k t → s ≠ 0 → AuxNs19 k t s → AuxNs19 k t (t * s) →
    ∀ σ : Fin (AuxNs3019.AuxNs6255.aux_sym_2928 k K) → K, LinearIndependent k σ → (∀ a, AuxNs19 k t (σ a)) →
      ∃ (e : ℕ) (G : k[X][X]), e ≤ n (AuxNs3019.AuxNs6255.aux_sym_2928 k K) ∧
        AuxNs6188 G t (∑ a : Fin (AuxNs3019.AuxNs6255.aux_sym_2928 k K), (e : K) ^ (a : ℕ) * σ a) ∧
        auxDef_682 G (n (AuxNs3019.AuxNs6255.aux_sym_2928 k K)) ∧ G.IsPrimitive

def aux_sym_280 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], AuxNs699 k K →
  ∀ (D : Derivation k K K) (t : K), D t = 1 → ∀ (A : Type) [Fintype A] (s : A → K), (∀ a, AuxNs19 k t (s a)) →
    ∃ (Ξ Γ : Finset K) (S : Finset k) (N : ℕ), (∀ u ∈ Ξ, D u ≠ 0) ∧
      ∀ (F : Type) [Field F] (z : AuxStruct13 K F), (∀ g ∈ Γ, g ∈ z.A) →
        (∀ (w : AbsoluteValue F ℝ) (ν : ℝ), 1 ≤ ν → (∀ c ∈ S, w (z.val (algebraMap k K c)) ≤ ν) →
          ∃ u ∈ Ξ, ∀ a, w (z.val (s a)) ≤ N * ν ^ N * w (z.val (D u / u))) ∧
        ∀ O : ValuationSubring F, (∀ c ∈ S, z.val (algebraMap k K c) ∈ O) → ∃ u ∈ Ξ, O.valuation (z.val u) = 1 ∧
          (∀ a, z.val (s a / D u) ∈ O) ∧ ∀ a b, z.val ((s a * D (s b) - s b * D (s a)) / D u ^ 3) ∈ O

def derivationLinIndepAlgHomDef : Prop := ∀ (k K L : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra k L],
  AuxNs699 k K → ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (_ : Algebra L E) (_ : IsScalarTower k L E)
    (y : K →ₐ[k] E), AuxNs699 L E ∧ adjoin L (Set.range y) = ⊤ ∧
    (∀ (n : ℕ) (f : Fin n → K), LinearIndependent k f → LinearIndependent L (y ∘ f)) ∧
    ∀ (D₁ : Derivation k L L) (D₂ : Derivation k K K), ∃ D : Derivation k E E,
      (∀ c, D (algebraMap L E c) = algebraMap L E (D₁ c)) ∧ ∀ f, D (y f) = y (D₂ f)

def derivationDef_99 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], AuxNs699 k K →
  ∀ (D : Derivation k K K) (ι : Type) [Fintype ι] [DecidableEq ι], Nonempty (AuxNs216 D ι)

def AuxNs6083 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (D : Derivation k K K) (ι ι' : Type)
  [Fintype ι] [DecidableEq ι] [DecidableEq ι'] (P : AuxNs216 D ι) (P' : AuxNs216 D ι') (e : ι ↪ ι'),
    ∃ ψ : P.L →ₐ[k] P'.L, (∀ i f, ψ (P.x i f) = P'.x (e i) f) ∧ (∀ i g, P'.pd (e i) (ψ g) = ψ (P.pd i g)) ∧
      ∀ j, j ∉ Set.range e → ∀ g, P'.pd j (ψ g) = 0

def derivationMatrixDetDef_22 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (D : Derivation k K K) (ι A : Type)
  [DecidableEq ι] [Fintype A] [DecidableEq A] (P : AuxNs216 D ι) (e : A ↪ ι) (f : A → K), LinearIndependent k f →
    (Matrix.of fun j b => P.x (e j) (f b)).det ≠ 0

def AuxNs2195 : Prop := AuxNs1765 → kaehlerSubmoduleLinIndepDef_2
def AuxNs3696 : Prop := AuxNs6020 → AuxNs1765 → auxDef_5886
def auxDef_11249 : Prop := auxDef_5886 → kaehlerSubmoduleLinIndepDef_2 → ∃ n, aux_decl_755 n
def AuxNs3244 : Prop := derivationLinIndepAlgHomDef → derivationDef_99
def AuxNs636 : Prop := AuxNs6020 → AuxNs1765 → kaehlerSubmoduleLinIndepDef_2 → polyDef_115 ∧ finrankSubmoduleAlgHomDef

end aux_sym_5167.aux_sym_9420
