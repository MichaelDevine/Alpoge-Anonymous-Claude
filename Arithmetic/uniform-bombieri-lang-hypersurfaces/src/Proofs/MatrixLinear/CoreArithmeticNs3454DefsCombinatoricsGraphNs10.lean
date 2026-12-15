module
public import Proofs.ArtinGalois.CurvesDefsMatrixLinearNs232
public import Proofs.MatrixLinear.CurvesDefsMatrixLinearDefs

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
open Module Polynomial IntermediateField Arithmetic2.V Finset Corollaries.Curves

structure CombinatoricsGraphNs10 (k K : Type) [Field k] [Field K] [Algebra k K] where
  t : K
  transcendental : Transcendental k t
  m : ℕ
  ω : Basis (Fin (m + 1)) k⟮t⟯ K
  d : Fin (m + 1) → ℕ
  prop_fld_1652 : ω 0 = 1
  d_zero : d 0 = 0
  d_pos : ∀ l, l ≠ 0 → 0 < d l
  prod_mem_lem_156 : ∀ l, l ≠ 0 → Algebra.trace k⟮t⟯ K (ω l) = 0
  table : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → k[X]
  mul_eq : ∀ l l', ω l * ω l' = ∑ a, aeval t (table l l' a) * ω a
  nat_deg_ne_zero_fld : ∀ l l' a, table l l' a ≠ 0 → (table l l' a).natDegree + d a ≤ d l + d l'
  dual : Fin (m + 1) → K
  artin_galois_eq_lem_924 : ∀ l l', Algebra.trace k⟮t⟯ K (ω l * dual l') = if l = l' then 1 else 0
  D : Derivation k K K
  prop_fld_716 : D t = 1

section Defs
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def LinearRecurrenceNs (k : Type) [Field k] [Algebra k K] (t s : K) : Prop :=
  s • KaehlerDifferential.D k K t ∈ core_arithmetic_eq_lem_2900 k K

abbrev CombinatoricsGraphNs10.WittSubspaceNs16 (𝓑 : CombinatoricsGraphNs10 k K) : Type := (l : Fin (𝓑.m + 1)) × Fin (𝓑.d l - 1)

def CombinatoricsGraphNs10.sum_eq_lem_32 (𝓑 : CombinatoricsGraphNs10 k K) (a : 𝓑.WittSubspaceNs16) : K := 𝓑.t ^ (a.2 : ℕ) * 𝓑.dual a.1

def CombinatoricsGraphNs10.Smooth2 (𝓑 : CombinatoricsGraphNs10 k K) : Prop := ∀ a, LinearRecurrenceNs k 𝓑.t (𝓑.sum_eq_lem_32 a)

structure MatrixLinearDefsNs2 (D : Derivation k K K) (ι : Type) [DecidableEq ι] : Type 1 where
  L : Type
  [field : Field L]
  [charZero : CharZero L]
  [algebra : Algebra k L]
  x : ι → K →ₐ[k] L
  independent : ∀ i (n : ℕ) (f : Fin n → K), LinearIndependent k f →
    LinearIndependent (adjoin k (⋃ j ∈ ({i}ᶜ : Set ι), Set.range (x j))) (x i ∘ f)
  adjoin_eq : adjoin k (⋃ j, Set.range (x j)) = ⊤
  pd : ι → Derivation k L L
  prop_fld_2364 : ∀ i j f, pd i (x j f) = if i = j then x i (D f) else 0

attribute [instance] MatrixLinearDefsNs2.field MatrixLinearDefsNs2.charZero MatrixLinearDefsNs2.algebra

def MatrixLinearDefsNs2.matrixLinearDef_1236 {D : Derivation k K K} {ι : Type} [DecidableEq ι] (P : MatrixLinearDefsNs2 D ι) (I : Set ι) :
    IntermediateField k P.L :=
  adjoin k (⋃ j ∈ I, Set.range (P.x j))

def mvpolyPolyMatrixDef_112 {𝓑 : CombinatoricsGraphNs10 k K} {ι : Type} [DecidableEq ι] (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)) (j : 𝓑.WittSubspaceNs16 ⊕ ι)
    (a : 𝓑.WittSubspaceNs16) : P.L :=
  P.x j (𝓑.sum_eq_lem_32 a)

end Defs

def ArtinGaloisNs2778 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], MatrixLinearNs232 k K →
  ∀ t : K, Transcendental k t → ∃ 𝓑 : CombinatoricsGraphNs10 k K, 𝓑.t = t ∧
    (∀ f : K, IsIntegral (Algebra.adjoin k {t}) f → ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval t (c l) * 𝓑.ω l) ∧
    ∀ f : K, IsIntegral (Algebra.adjoin k {t⁻¹}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval t⁻¹ (c l) * (𝓑.ω l / t ^ 𝓑.d l)

def WittSubspaceNs276 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t s : K), Transcendental k t →
  FiniteDimensional k⟮t⟯ K →
    ((∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → t ∈ O → s • KaehlerDifferential.D k K t ∈
        Submodule.span k {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u}) ↔
      ∀ f : K, IsIntegral (Algebra.adjoin k {t}) f → (Algebra.trace k⟮t⟯ K (s * f) : K) ∈ Algebra.adjoin k {t})

def LinIndepSubmoduleBijStruct : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : CombinatoricsGraphNs10 k K),
  LinearIndependent k 𝓑.sum_eq_lem_32 ∧ (∀ s, LinearRecurrenceNs k 𝓑.t s → s ∈ Submodule.span k (Set.range 𝓑.sum_eq_lem_32)) ∧
    Corollaries.Curves.genus k K ≤ Fintype.card 𝓑.WittSubspaceNs16 ∧
      (𝓑.Smooth2 → Corollaries.Curves.genus k K = Fintype.card 𝓑.WittSubspaceNs16) ∧
        Function.Bijective fun s : K => s • KaehlerDifferential.D k K 𝓑.t

def MatrixLinearStruct164 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], MatrixLinearNs232 k K →
  ∀ t : K, Transcendental k t → ∃ 𝓑 : CombinatoricsGraphNs10 k K, 𝓑.t = t ∧ 𝓑.Smooth2

def ArtinGaloisStruct368 (n : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], MatrixLinearNs232 k K →
  ∀ (t s : K), Transcendental k t → s ≠ 0 → LinearRecurrenceNs k t s → LinearRecurrenceNs k t (t * s) →
    ∀ σ : Fin (Corollaries.Curves.genus k K) → K, LinearIndependent k σ → (∀ a, LinearRecurrenceNs k t (σ a)) →
      ∃ (e : ℕ) (G : k[X][X]), e ≤ n (Corollaries.Curves.genus k K) ∧
        IsModel G t (∑ a : Fin (Corollaries.Curves.genus k K), (e : K) ^ (a : ℕ) * σ a) ∧
        DegreeLe G (n (Corollaries.Curves.genus k K)) ∧ G.IsPrimitive

def CombinatoricsGraphNs30 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], MatrixLinearNs232 k K →
  ∀ (D : Derivation k K K) (t : K), D t = 1 → ∀ (A : Type) [Fintype A] (s : A → K), (∀ a, LinearRecurrenceNs k t (s a)) →
    ∃ (Ξ Γ : Finset K) (S : Finset k) (N : ℕ), (∀ u ∈ Ξ, D u ≠ 0) ∧
      ∀ (F : Type) [Field F] (z : CoreArithmeticNs62 K F), (∀ g ∈ Γ, g ∈ z.A) →
        (∀ (w : AbsoluteValue F ℝ) (ν : ℝ), 1 ≤ ν → (∀ c ∈ S, w (z.val (algebraMap k K c)) ≤ ν) →
          ∃ u ∈ Ξ, ∀ a, w (z.val (s a)) ≤ N * ν ^ N * w (z.val (D u / u))) ∧
        ∀ O : ValuationSubring F, (∀ c ∈ S, z.val (algebraMap k K c) ∈ O) → ∃ u ∈ Ξ, O.valuation (z.val u) = 1 ∧
          (∀ a, z.val (s a / D u) ∈ O) ∧ ∀ a b, z.val ((s a * D (s b) - s b * D (s a)) / D u ^ 3) ∈ O

def LinIndepStruct14 : Prop := ∀ (k K L : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra k L],
  MatrixLinearNs232 k K → ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (_ : Algebra L E) (_ : IsScalarTower k L E)
    (y : K →ₐ[k] E), MatrixLinearNs232 L E ∧ adjoin L (Set.range y) = ⊤ ∧
    (∀ (n : ℕ) (f : Fin n → K), LinearIndependent k f → LinearIndependent L (y ∘ f)) ∧
    ∀ (D₁ : Derivation k L L) (D₂ : Derivation k K K), ∃ D : Derivation k E E,
      (∀ c, D (algebraMap L E c) = algebraMap L E (D₁ c)) ∧ ∀ f, D (y f) = y (D₂ f)

def MatrixLinearStruct262 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], MatrixLinearNs232 k K →
  ∀ (D : Derivation k K K) (ι : Type) [Fintype ι] [DecidableEq ι], Nonempty (MatrixLinearDefsNs2 D ι)

def ArtinGaloisInjectiveNs2 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (D : Derivation k K K) (ι ι' : Type)
  [Fintype ι] [DecidableEq ι] [DecidableEq ι'] (P : MatrixLinearDefsNs2 D ι) (P' : MatrixLinearDefsNs2 D ι') (e : ι ↪ ι'),
    ∃ ψ : P.L →ₐ[k] P'.L, (∀ i f, ψ (P.x i f) = P'.x (e i) f) ∧ (∀ i g, P'.pd (e i) (ψ g) = ψ (P.pd i g)) ∧
      ∀ j, j ∉ Set.range e → ∀ g, P'.pd j (ψ g) = 0

def LinIndepMatrixDetStruct6 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (D : Derivation k K K) (ι A : Type)
  [DecidableEq ι] [Fintype A] [DecidableEq A] (P : MatrixLinearDefsNs2 D ι) (e : A ↪ ι) (f : A → K), LinearIndependent k f →
    (Matrix.of fun j b => P.x (e j) (f b)).det ≠ 0

def MatrixLinearNs868 : Prop := WittSubspaceNs276 → LinIndepSubmoduleBijStruct
def ArtinGaloisNs1660 : Prop := ArtinGaloisNs2778 → WittSubspaceNs276 → MatrixLinearStruct164
def IsMatrixLinearExistsPred492 : Prop := MatrixLinearStruct164 → LinIndepSubmoduleBijStruct → ∃ n, ArtinGaloisStruct368 n
def MatrixLinearDisjointNs : Prop := LinIndepStruct14 → MatrixLinearStruct262
def MatrixLinearNs204 : Prop := ArtinGaloisNs2778 → WittSubspaceNs276 → LinIndepSubmoduleBijStruct → NatDegStruct12 ∧ FinrankSubmoduleStruct4

end Arithmetic2.CoreArithmeticNs3454
