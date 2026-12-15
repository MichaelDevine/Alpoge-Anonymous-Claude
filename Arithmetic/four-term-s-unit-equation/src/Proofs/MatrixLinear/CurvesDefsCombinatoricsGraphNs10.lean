module
public import Proofs.MatrixLinear.CurvesDefsMatrixLinearDefs
public import Proofs.ArtinGalois.CoreArithmeticNs144DefsLePred10

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Module Polynomial IntermediateField Arithmetic2.V Finset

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

def LinearRecurrenceNs (k : Type) [Field k] [Algebra k K] (t s : K) : Prop := s • KaehlerDifferential.D k K t ∈ core_arithmetic_eq_lem_2900 k K

abbrev CombinatoricsGraphNs10.WittSubspaceNs16 (𝓑 : CombinatoricsGraphNs10 k K) : Type := (l : Fin (𝓑.m + 1)) × Fin (𝓑.d l - 1)

def CombinatoricsGraphNs10.s (𝓑 : CombinatoricsGraphNs10 k K) (a : 𝓑.WittSubspaceNs16) : K := 𝓑.t ^ (a.2 : ℕ) * 𝓑.dual a.1

def CombinatoricsGraphNs10.Smooth2 (𝓑 : CombinatoricsGraphNs10 k K) : Prop := ∀ a, LinearRecurrenceNs k 𝓑.t (𝓑.s a)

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

def MatrixLinearDefsNs2.core_arithmetic_prop_lem_12 {D : Derivation k K K} {ι : Type} [DecidableEq ι] (P : MatrixLinearDefsNs2 D ι) (I : Set ι) : IntermediateField k P.L :=
  adjoin k (⋃ j ∈ I, Set.range (P.x j))

variable {𝓑 : CombinatoricsGraphNs10 k K} {ι : Type} [DecidableEq ι] (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι))

def suppCoeffDef (j : 𝓑.WittSubspaceNs16 ⊕ ι) (a : 𝓑.WittSubspaceNs16) : P.L := P.x j (𝓑.s a)

def cont_has_deriv_mem_of_compact_lem (a : 𝓑.WittSubspaceNs16) : Derivation k P.L P.L :=
  ∑ j, (Matrix.of fun j b => suppCoeffDef P (.inl j) b)⁻¹ a j • P.pd (.inl j)

def mvpolyPolySuppDef_22 (p : MvPolynomial 𝓑.WittSubspaceNs16 P.L) : MvPolynomial 𝓑.WittSubspaceNs16 P.L :=
  ∑ a, MvPolynomial.X a * ∑ β ∈ p.support, MvPolynomial.monomial β (cont_has_deriv_mem_of_compact_lem P a (p.coeff β))

def absDef_358 (f : P.L) (m : ℕ) : MvPolynomial 𝓑.WittSubspaceNs16 P.L :=
  ((m.factorial : P.L)⁻¹) • (mvpolyPolySuppDef_22 P)^[m] (MvPolynomial.C f)

def deriv_eq_lem_12 (e : ℕ) : P.L := ∏ j, ((e : P.L) - P.x (.inl j) 𝓑.t)

def mvpolyPolyDef_744 (e D : ℕ) : MvPolynomial 𝓑.WittSubspaceNs16 P.L := matrixDetDef_28 (absDef_358 P (deriv_eq_lem_12 P e / deriv_eq_lem_12 P 0)) D

def mvpolyPolyDef_1348 {M : Type} [Fintype M] (p : M → ι) (f : P.L) : PowerSeries (MvPolynomial M P.L) :=
  PowerSeries.mk fun m => mvpolyPolyDerivDef_50 (fun i => suppCoeffDef P (.inr (p i))) (absDef_358 P f m)

structure MatrixLinearStruct220 {M : Type} [DecidableEq M] (p : M → ι) (Γ : Finset P.L) (S : MatrixLinearDefsNs4 P.L M) : Prop where
  sumDef_256 : ∀ g ∈ Γ, g ∈ S.V 0 1
  primeDef_174 : ∀ i, ∀ f ∈ P.core_arithmetic_prop_lem_12 (insert (.inr (p i)) (Set.range Sum.inl)), P.pd (.inr (p i)) f / f ∈ S.V (Pi.single i 1) 0
  diff : ∀ i l, (P.x (.inr (p i)) 𝓑.t - P.x (.inr (p l)) 𝓑.t)⁻¹ ∈ S.V (Pi.single i 1) 0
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
  LinearIndependent k 𝓑.s ∧ (∀ s, LinearRecurrenceNs k 𝓑.t s → s ∈ Submodule.span k (Set.range 𝓑.s)) ∧
    genus k K ≤ Fintype.card 𝓑.WittSubspaceNs16 ∧ (𝓑.Smooth2 → genus k K = Fintype.card 𝓑.WittSubspaceNs16) ∧
      Function.Bijective fun s : K => s • KaehlerDifferential.D k K 𝓑.t

def MatrixLinearStruct164 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], MatrixLinearNs232 k K →
  ∀ t : K, Transcendental k t → ∃ 𝓑 : CombinatoricsGraphNs10 k K, 𝓑.t = t ∧ 𝓑.Smooth2

def ArtinGaloisStruct368 (n : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], MatrixLinearNs232 k K →
  ∀ (t s : K), Transcendental k t → s ≠ 0 → LinearRecurrenceNs k t s → LinearRecurrenceNs k t (t * s) →
    ∀ σ : Fin (genus k K) → K, LinearIndependent k σ → (∀ a, LinearRecurrenceNs k t (σ a)) →
      ∃ (e : ℕ) (G : k[X][X]), e ≤ n (genus k K) ∧ IsModel G t (∑ a, σ a * (e : K) ^ a.val) ∧
        DegreeLe G (n (genus k K)) ∧ G.IsPrimitive

def CombinatoricsGraphNs30 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (t : K),
  MatrixLinearNs232 k K → D t = 1 → ∀ (A : Type) [Fintype A] (s : A → K), (∀ a, LinearRecurrenceNs k t (s a)) →
    ∃ (Ξ Γ : Finset K) (S : Finset k) (N : ℕ), (∀ u ∈ Ξ, D u ≠ 0) ∧
      ∀ (F : Type) [Field F] (z : CoreArithmeticNs62 K F), (∀ g ∈ Γ, g ∈ z.A) →
        (∀ (w : AbsoluteValue F ℝ) (ν : ℝ), 1 ≤ ν → (∀ c ∈ S, w (z.val (algebraMap k K c)) ≤ ν) →
          ∃ u ∈ Ξ, ∀ a, w (z.val (s a)) ≤ N * ν ^ N * w (z.val (D u / u))) ∧
        ∀ O : ValuationSubring F, (∀ c ∈ S, z.val (algebraMap k K c) ∈ O) → ∃ u ∈ Ξ, O.valuation (z.val u) = 1 ∧
          (∀ a, z.val (s a / D u) ∈ O) ∧ ∀ a b, z.val ((s a * D (s b) - s b * D (s a)) / D u ^ 3) ∈ O

def LinIndepStruct14 : Prop := ∀ (k K L : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra k L],
  MatrixLinearNs232 k K → ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (_ : Algebra L E) (_ : IsScalarTower k L E) (y : K →ₐ[k] E),
    MatrixLinearNs232 L E ∧ adjoin L (Set.range y) = ⊤ ∧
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

def MatrixLinearFlowNs : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (𝓑 : CombinatoricsGraphNs10 k K) (ι : Type) [DecidableEq ι]
  (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)),
    (∃ T : P.L →+* PowerSeries (MvPolynomial 𝓑.WittSubspaceNs16 P.L), (∀ f m, PowerSeries.coeff m (T f) = absDef_358 P f m) ∧
      ∀ f, PowerSeries.derivativeFun (T f) = ∑ a, PowerSeries.C (MvPolynomial.X a) * T (cont_has_deriv_mem_of_compact_lem P a f)) ∧
    ∀ e D, (mvpolyPolyDef_744 P e D).IsHomogeneous (D ^ 2) ∧ ∀ β, (mvpolyPolyDef_744 P e D).coeff β ∈ P.core_arithmetic_prop_lem_12 (Set.range Sum.inl)

def MvpolyPolyCardStruct22 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : CombinatoricsGraphNs10 k K),
  𝓑.Smooth2 → ∀ (ι : Type) [DecidableEq ι] (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)) (D₀ : ℕ) (y : 𝓑.WittSubspaceNs16 → AlgebraicClosure P.L),
    (∀ e ≤ Fintype.card 𝓑.WittSubspaceNs16, ∀ D, D₀ ≤ D → MvPolynomial.aeval y (mvpolyPolyDef_744 P e D) = 0) → y = 0

def MvpolyPolyMatrixStruct2 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], MatrixLinearNs232 k K →
  ∀ (𝓑 : CombinatoricsGraphNs10 k K) (ι M : Type) [DecidableEq ι] [Fintype M] [DecidableEq M] (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι))
    (p : M ↪ ι) (e₀ : ℕ), ∃ (Γ : Finset P.L) (A : M → ℕ → M → ℕ → P.L)
      (W : ℕ → M → ℕ → Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) P.L) (κ : PowerSeries (MvPolynomial M P.L))
      (γ χ : M → ℕ → PowerSeries (MvPolynomial M P.L)),
      MatrixLinearStruct350 MvPolynomial.X (fun l j i j' => MvPolynomial.C (A l j i j')) κ γ χ ∧
      (∀ e n : ℕ, PowerSeries.X ^ n ∣ PowerSeries.C (MvPolynomial.C (deriv_eq_lem_12 P e)) *
          (κ • (1 : Matrix _ _ _) + ∑ l, ∑ j ∈ range n,
            γ l j • (W e l j).map fun a => PowerSeries.C (MvPolynomial.C a)).det -
        matrixLinearDef_1572 (∑ i, MvPolynomial.C ((e : P.L) - P.x (.inr (p i)) 𝓑.t)⁻¹ * MvPolynomial.X i) *
          mvpolyPolyDef_1348 P p (deriv_eq_lem_12 P e)) ∧
      ∀ S, MatrixLinearStruct220 P p Γ S →
        (∀ (l : M) (j : ℕ) (i : M) (j' : ℕ), A l j i j' ∈ S.V (Pi.single l (j + 1 : ℤ) + Pi.single i (j' : ℤ)) 3) ∧
        ∀ e ≤ e₀, ∀ (l : M) (j : ℕ) a b, W e l j a b ∈ S.V (Pi.single l (j + 1 : ℤ)) 3

def CardStruct88 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], MatrixLinearNs232 k K →
  ∀ (𝓑 : CombinatoricsGraphNs10 k K) (ι M : Type) [DecidableEq ι] [Fintype M] [DecidableEq M] (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι))
    (p : M ↪ ι), ∃ Γ : Finset P.L, ∀ η > (0 : ℝ), ∃ D₀ : ℕ, ∀ e ≤ Fintype.card 𝓑.WittSubspaceNs16, ∀ D : ℕ, D₀ ≤ D →
      ∀ S, MatrixLinearStruct220 P p Γ S → S.Poly (fun i => Pi.single i 1)
        (mvpolyPolyDerivDef_50 (fun i => suppCoeffDef P (.inr (p i))) (mvpolyPolyDef_744 P e D)) 0 (η * D ^ 2)

def MatrixLinearNs868 : Prop := WittSubspaceNs276 → LinIndepSubmoduleBijStruct
def ArtinGaloisNs1660 : Prop := ArtinGaloisNs2778 → WittSubspaceNs276 → MatrixLinearStruct164
def IsMatrixLinearExistsPred492 : Prop := MatrixLinearStruct164 → LinIndepSubmoduleBijStruct → ∃ n, ArtinGaloisStruct368 n
def MatrixLinearDisjointNs : Prop := LinIndepStruct14 → MatrixLinearStruct262
def SchemesCurvesValuationNs : Prop := PolyMatrixDetStruct → CoreArithmeticNs144.ArtinGaloisStruct72 → LinIndepSubmoduleBijStruct → LinIndepMatrixDetStruct6 → MatrixLinearFlowNs → MvpolyPolyCardStruct22
def IsMatrixLinearEqPred1204 : Prop := LinIndepStruct14 → LinIndepSubmoduleBijStruct → LinIndepMatrixDetStruct6 → MatrixLinearFlowNs → MatrixLinearNs2888 → MvpolyPolyMatrixStruct2
def MatrixLinearPolyNs6 : Prop :=
  MvpolyPolyMatrixStruct2 → MatrixLinearFlowNs → MatrixDetSumStruct12 → CoeffStruct26 → MatrixLinearStruct332 → SurjNormStruct → CoeffStruct12 → CardStruct88
def MatrixLinearNs204 : Prop := ArtinGaloisNs2778 → WittSubspaceNs276 → LinIndepSubmoduleBijStruct → NatDegStruct12 ∧ FinrankSubmoduleStruct4

end Corollaries.Curves
