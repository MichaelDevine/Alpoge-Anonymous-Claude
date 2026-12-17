import Proofs.Measure.MeasureIntermediateFieldValuationDefs

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

variable (L Ω : Type) {K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]

def aux_decl_53 (D : AuxNs190 K) (V : ValuationSubring K) : V.ValueGroup := V.valuation (Classical.epsilon (AuxStruct27 D V))

def aux_sym_7859 (D D' : AuxNs190 K) : Prop := ∀ V, Over L Ω V → aux_decl_53 D V = aux_decl_53 D' V

def aux_sym_9993 (D D' : AuxNs190 K) : Prop := ∃ s : K, s ≠ 0 ∧ ∀ V, Over L Ω V → aux_decl_53 D V = V.valuation s * aux_decl_53 D' V

def aux_sym_6166 (S : Finset F) : Prop := ∃ s ∈ S, s ≠ 0

abbrev aux_sym_1238 (σ : Type) := MonomialOrder.{0, 0} σ

section Lattice

variable {W σ : Type} [AddCommGroup W] [Module K W]

def aux_sym_208 (V : ValuationSubring K) (γ : V.ValueGroup) (G : Set W) : AddSubgroup W :=
  .closure {w | ∃ c : K, ∃ g ∈ G, V.valuation c ≤ γ ∧ w = c • g}

def AuxNs57 (G : Finset W) (A : Submodule K W) (w : W) (M : AuxNs190 K) : Prop := w ∉ A ∧ ∀ V, Over L Ω V → ∀ a : K,
  (∃ z ∈ A, a • w + z ∈ aux_sym_208 V 1 (G : Set W)) ↔ V.valuation a ≤ aux_decl_53 M V

def aux_sym_8865 (o : aux_sym_1238 σ) (i j : σ) : Prop := Finsupp.single i 1 ≺[o] Finsupp.single j 1

def AuxNs423 (o : aux_sym_1238 σ) (G : Finset W) (e : Basis σ K W) (M : σ → AuxNs190 K) : Prop :=
  ∀ i, AuxNs57 L Ω G (.span K (e '' {j | aux_sym_8865 o j i})) (e i) (M i)

structure aux_sym_995 (B : AuxNs190 K →ₗ[ℚ] AuxNs190 K →ₗ[ℚ] ℝ) (G : Finset W) (D : AuxNs190 K) (c : Submodule K W → AuxNs190 K)
    (ch : Submodule K W → ℝ) : Prop where
  span : Submodule.span K (G : Set W) = ⊤
  bot : c ⊥ = 0 ∧ ch ⊥ = 0
  step : ∀ A w M, AuxNs57 L Ω G A w M →
    aux_sym_9993 L Ω (c (A ⊔ K ∙ w) - c A) (M - D) ∧ ch (A ⊔ K ∙ w) - ch A = B (M - D) (M - D)

def aux_sym_378 (e : Basis σ K W) : W →ₗ[K] MvPolynomial σ K := e.constr K X

def auxDef_200 (G : Finset W) (e : Basis σ K W) (m : ℕ) (D : AuxNs190 K) (V : ValuationSubring K) (φ : MvPolynomial σ K) : Prop :=
  φ ∈ aux_sym_208 V (aux_decl_53 D V) ((aux_sym_378 e '' (G : Set W)) ^ m)

def mono [Fintype σ] (M : σ → AuxNs190 K) (α : σ →₀ ℕ) : AuxNs190 K := ∑ i, (α i : ℚ) • M i

def auxDef_11444 [Fintype σ] (o : aux_sym_1238 σ) (m : ℕ) (I : Finset (σ →₀ ℕ)) : Prop :=
  ∀ α ∈ I, ∑ i, α i = m ∧ ∀ β : σ →₀ ℕ, ∑ i, β i = m → β ≺[o] α → β ∈ I

end Lattice

variable (K) in
def aux_decl_224 [Algebra F K] (S : Finset F) : AuxNs190 K := aux_sym_205 (algebraMap F K ∘ fun s : S => (s : F))

variable (K) in
def listSumDef_10 [Algebra F K] (l : List F) : AuxNs190 K := (l.map fun u => aux_decl_224 K {1, u}).sum

def AuxNs2755 [Algebra Ω F] (l : List F) : Prop := ∀ u ∈ l, ∀ c : Ω, u ≠ algebraMap Ω F c

def AuxNs4599 {W σ : Type} [AddCommGroup W] [Module K W] [Algebra F K] (o : aux_sym_1238 σ) (G : Finset W)
    (e : Basis σ K W) (M : σ → AuxNs190 K) (E : AuxNs190 K) (H : σ → Finset (σ →₀ F)) : Prop := ∀ i,
  (∀ h ∈ H i, (∀ j, aux_sym_8865 o i j → h j = 0) ∧ ∀ V, Over L Ω V →
    h.sum (fun j a => algebraMap F K a • e j) ∈ aux_sym_208 V (aux_decl_53 E V) (G : Set W)) ∧
  aux_sym_6166 ((H i).image (· i)) ∧ aux_sym_7859 L Ω (aux_decl_224 K ((H i).image (· i))) (M i + E)

variable (F) in
def AuxNs111 [Algebra F K] (N : AuxNs190 K) : Prop := ∃ S T : Finset F, aux_sym_6166 S ∧ aux_sym_6166 T ∧ aux_sym_7859 L Ω N (aux_decl_224 K S - aux_decl_224 K T)

variable (F) in
def aux_sym_215 [Algebra F K] (N : AuxNs190 K) (V : ValuationSubring K) : Set F := {a | V.valuation (algebraMap F K a) ≤ aux_decl_53 N V}

variable {L Ω}

def AuxNs6750 (b : Valuation Ω ℝ≥0) (V : ValuationSubring K) : Prop := ∀ a, b a ≤ 1 → algebraMap Ω K a ∈ V

variable {t : Ω} {Y : Type} [AddCommGroup Y] [Module Ω Y]

def AuxNs29 (Λ : ValuationSubring K → Set Y) (ν : aux_sym_3292 L t → Y → ℝ≥0) (U : Submodule Ω Y) : Prop :=
  AuxNs1126 ν U ∧ ∀ (b : aux_sym_3292 L t) V, AuxNs6750 b.1 V → ∀ φ ∈ U, ν b φ ≤ 1 → φ ∈ Λ V

def AuxNs1608 (ν : aux_sym_3292 L t → Y → ℝ≥0) (U : Submodule Ω Y) (S : Set Y) : Prop := ∀ s ∈ S, s ∈ U ∧ ∀ b, ν b s ≤ 1

variable (Ω) in
def aux_sym_223 (Λ : ValuationSubring K → Set Y) : Prop := ∀ V, 0 ∈ Λ V ∧ (∀ φ ∈ Λ V, ∀ ψ ∈ Λ V, φ + ψ ∈ Λ V) ∧
  ∀ c : Ω, algebraMap Ω K c ∈ V → ∀ φ ∈ Λ V, c • φ ∈ Λ V

def aux_decl_431 {J : Type} [Fintype J] (l : J → aux_sym_3292 L t → ℝ≥0) (b : aux_sym_3292 L t) (z : J → Ω) : ℝ≥0 :=
  Finset.univ.sup fun j => b.1 (z j) / l j b

def AuxNs32 (l : aux_sym_3292 L t → ℝ≥0) : Prop := (∀ b, ∃ c : Ω, c ≠ 0 ∧ b.1 c = l b) ∧ AuxNs46 fun b => aux_sym_6360 (l b)

variable [Algebra Ω F] [Algebra F K]

variable (L) in
def AuxNs427 {ι : Type} [LinearOrder ι] (Λ : ValuationSubring K → Set Y) (p : ι → Y →ₗ[Ω] F) (N : ι → AuxNs190 K) : Prop :=
  ∀ V, Over L Ω V → ∀ φ ∈ Λ V, ((∀ i, p i φ = 0) → φ = 0) ∧ ∀ i, (∀ j, i < j → p j φ = 0) → p i φ ∈ aux_sym_215 F (N i) V

variable (L Ω F) in
structure AuxNs3 [Module F Y] {ι : Type} (Λ : AuxNs190 K → ValuationSubring K → Set Y) (N : ι → AuxNs190 K) : Prop where
  aux_sym_1626 : ∀ D D', aux_sym_7859 L Ω D D' → ∀ V, Over L Ω V → Λ D V = Λ D' V
  down : ∀ D (u : F) V φ, φ ∈ Λ (D + aux_decl_224 K {1, u}) V → u • φ ∈ Λ (D + aux_decl_224 K {1, u}) V → φ ∈ Λ D V
  up : ∀ D (u : F) V, ∀ φ ∈ Λ D V, ∀ ψ ∈ Λ D V, φ + u • ψ ∈ Λ (D + aux_decl_224 K {1, u}) V
  aux_sym_6678 : ∃ (_ : LinearOrder ι) (p : ι → Y →ₗ[Ω] F), ∀ D, AuxNs427 L (Λ D) p fun i => N i + D

variable (F) in
def aux_decl_349 {W σ : Type} [AddCommGroup W] [Module K W] (G : Finset W) (e : Basis σ K W) (m : ℕ) (I : Finset (σ →₀ ℕ))
    (D : AuxNs190 K) (V : ValuationSubring K) : Set (MvPolynomial σ F) :=
  {φ | φ.support ⊆ I ∧ auxDef_200 G e m D V (map (algebraMap F K) φ)}

@[reducible] def finsetDef_410 {σ : Type} (o : aux_sym_1238 σ) (I : Finset (σ →₀ ℕ)) : LinearOrder I :=
  LinearOrder.lift' (fun α => o.toSyn α.1) fun _ _ h => Subtype.ext (o.toSyn.injective h)

variable (K) in
def aux_sym_5807 {J : Type} [Fintype J] (S₀ : Finset F) (S : J → Finset F) (α : J →₀ ℕ) : AuxNs190 K :=
  aux_decl_224 K S₀ + mono (fun j => aux_decl_224 K (S j)) α

def aux_decl_144 {J : Type} [Fintype J] (S₀ : Finset F) (S : J → Finset F) (α : J →₀ ℕ) : Finset F := S₀ * ∏ j, S j ^ α j

variable (Ω) in
def aux_sym_3308 (S : Finset F) : AuxNs84 Ω F := aux_sym_6598 Ω fun s : S => (s : F)

variable (L) in
def AuxNs200 (S : Finset F) (a : F) (Z : Finset (aux_sym_9762 Ω F)) : Prop := a ≠ 0 ∧
  (∃ l : S → L, a = ∑ s : S, aux_sym_2745 Ω (l s) * (s : F)) ∧ aux_decl_448 Ω a + aux_sym_3308 Ω S = ∑ P ∈ Z, Finsupp.single P 1

variable (Ω) in
def aux_sym_4585 (S₀ S : Finset F) : Prop := aux_sym_6166 S₀ ∧ aux_sym_6166 S ∧ Submodule.span Ω (S₀ : Set F) = aux_sym_2217 Ω (aux_sym_3308 Ω S₀) ∧
  0 < (aux_sym_3308 Ω S).aux_sym_377 ∧ 2 * (aux_sym_2928 Ω F : ℤ) + (aux_sym_3308 Ω S).aux_sym_377 ≤ (aux_sym_3308 Ω S₀).aux_sym_377

variable (t) (y : F) (B : AuxNs190 K →ₗ[ℚ] AuxNs190 K →ₗ[ℚ] ℝ)

variable (Ω) in
def aux_decl_262 (N N' : AuxNs190 K) : ℝ := finrank Ω⟮y⟯ F * B N N'

def aux_sym_74 (N : AuxNs190 K) : ℝ := aux_decl_262 Ω y B (aux_sym_347 K t) N + 1 - aux_sym_2928 Ω F

variable (L)

def AuxNs11 (N : AuxNs190 K) : Prop := AuxNs111 L Ω F N ∧ 2 * (aux_sym_2928 Ω F : ℝ) ≤ aux_decl_262 Ω y B (aux_sym_347 K t) N

def AuxNs346 {ι : Type} [Fintype ι] (Λ : ValuationSubring K → Set Y) (N : ι → AuxNs190 K) (a : ℝ) : Prop :=
  ∃ (ν : aux_sym_3292 L t → Y → ℝ≥0) (U : Submodule Ω Y), AuxNs29 Λ ν U ∧ (finrank Ω U : ℝ) = ∑ i, aux_sym_74 t y B (N i) ∧
    ∑ i, aux_decl_262 Ω y B (N i) (N i) / 2 - a ≤ aux_sym_2348 ν U

variable {L t}

structure Loc (E : AuxNs190 K → AuxNs84 Ω F) (l : AuxNs190 K → aux_sym_9762 Ω F → aux_sym_3292 L t → ℝ≥0) : Prop where
  add : ∀ N N' N'', AuxNs111 L Ω F N → AuxNs111 L Ω F N' → aux_sym_7859 L Ω N'' (N + N') → E N'' = E N + E N' ∧ l N'' = l N * l N'
  cl : ∀ S, aux_sym_6166 S → E (aux_decl_224 K S) = aux_sym_3308 Ω S ∧ ∀ P b, l (aux_decl_224 K S) P b = aux_decl_367 (fun s : S => (s : F)) P b.1
  size : ∀ N, AuxNs111 L Ω F N → ∀ P, AuxNs32 (l N P)
  deg : ∀ N, AuxNs111 L Ω F N → aux_decl_262 Ω y B (aux_sym_347 K t) N = (E N).aux_sym_377
  val : ∀ N, AuxNs111 L Ω F N → ∀ (b : aux_sym_3292 L t) a, (∀ V, AuxNs6750 b.1 V → a ∈ aux_sym_215 F N V) →
    a ∈ aux_sym_2217 Ω (E N) ∧ ∀ P, b.1 (P.val (a * P.aux_sym_350 ^ E N P)) ≤ l N P b

def Base : Prop := AuxNs2638 ∧ ValuationNormNnrealStruct

def auxDef_1818 (p : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω], Ω → Prop) : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t → p L Ω t

def linearMapDef_71 (p : ∀ (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K], Ω → K →
    (AuxNs190 K →ₗ[ℚ] AuxNs190 K →ₗ[ℚ] ℝ) → Prop) : Prop :=
  auxDef_6339 fun L Ω K _ _ _ _ _ t x => ∀ B, AlgHomFinsuppStruct L t x B → p L Ω K t x B

def aux_sym_9420 (p : ∀ (L Ω K F : Type) [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]
    [Algebra Ω F] [Algebra F K], Ω → F → (AuxNs190 K →ₗ[ℚ] AuxNs190 K →ₗ[ℚ] ℝ) → Prop) : Prop :=
  linearMapDef_71 fun L Ω K _ _ _ _ _ t x B => ∀ (F : Type) [Field F] [Algebra Ω F] [Algebra F K] [IsScalarTower Ω F K]
    [AuxNs699 Ω F] (y : F), algebraMap F K y = x → p L Ω K F t y B

end aux_sym_5167.AuxNs6225.AuxNs4727
