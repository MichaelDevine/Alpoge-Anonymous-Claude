import Proofs.ArtinGalois.ParshinBundleArtinGaloisNs206

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

variable (L Ω : Type) {K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]

def matrix_linear_le_lem_4 (D : ArtinGaloisNs28 K) (V : ValuationSubring K) : V.ValueGroup := V.valuation (Classical.epsilon (GeneralPosition D V))

def CombinatoricsGraphNs772 (D D' : ArtinGaloisNs28 K) : Prop := ∀ V, Over L Ω V → matrix_linear_le_lem_4 D V = matrix_linear_le_lem_4 D' V

def PolynomialRingsChainNs4 (D D' : ArtinGaloisNs28 K) : Prop := ∃ s : K, s ≠ 0 ∧ ∀ V, Over L Ω V → matrix_linear_le_lem_4 D V = V.valuation s * matrix_linear_le_lem_4 D' V

def ArtinGaloisMemNs (S : Finset F) : Prop := ∃ s ∈ S, s ≠ 0

abbrev artinGaloisDef_192 (σ : Type) := MonomialOrder.{0, 0} σ

section Lattice

variable {W σ : Type} [AddCommGroup W] [Module K W]

def convex_measure_mem_lem_12 (V : ValuationSubring K) (γ : V.ValueGroup) (G : Set W) : AddSubgroup W :=
  .closure {w | ∃ c : K, ∃ g ∈ G, V.valuation c ≤ γ ∧ w = c • g}

def CoreArithmeticNs24 (G : Finset W) (A : Submodule K W) (w : W) (M : ArtinGaloisNs28 K) : Prop := w ∉ A ∧ ∀ V, Over L Ω V → ∀ a : K,
  (∃ z ∈ A, a • w + z ∈ convex_measure_mem_lem_12 V 1 (G : Set W)) ↔ V.valuation a ≤ matrix_linear_le_lem_4 M V

def ArtinGaloisNormNs2 (o : artinGaloisDef_192 σ) (i j : σ) : Prop := Finsupp.single i 1 ≺[o] Finsupp.single j 1

def Chain2 (o : artinGaloisDef_192 σ) (G : Finset W) (e : Basis σ K W) (M : σ → ArtinGaloisNs28 K) : Prop :=
  ∀ i, CoreArithmeticNs24 L Ω G (.span K (e '' {j | ArtinGaloisNormNs2 o j i})) (e i) (M i)

structure ConvexMeasureGenNs (B : ArtinGaloisNs28 K →ₗ[ℚ] ArtinGaloisNs28 K →ₗ[ℚ] ℝ) (G : Finset W) (D : ArtinGaloisNs28 K) (c : Submodule K W → ArtinGaloisNs28 K)
    (ch : Submodule K W → ℝ) : Prop where
  span : Submodule.span K (G : Set W) = ⊤
  bot : c ⊥ = 0 ∧ ch ⊥ = 0
  step : ∀ A w M, CoreArithmeticNs24 L Ω G A w M →
    PolynomialRingsChainNs4 L Ω (c (A ⊔ K ∙ w) - c A) (M - D) ∧ ch (A ⊔ K ∙ w) - ch A = B (M - D) (M - D)

def matrix_linear_prop_of_mvpoly_poly_lem_16 (e : Basis σ K W) : W →ₗ[K] MvPolynomial σ K := e.constr K X

def IsCoreArithmeticExistsPred16 (G : Finset W) (e : Basis σ K W) (m : ℕ) (D : ArtinGaloisNs28 K) (V : ValuationSubring K) (φ : MvPolynomial σ K) : Prop :=
  φ ∈ convex_measure_mem_lem_12 V (matrix_linear_le_lem_4 D V) ((matrix_linear_prop_of_mvpoly_poly_lem_16 e '' (G : Set W)) ^ m)

def mono [Fintype σ] (M : σ → ArtinGaloisNs28 K) (α : σ →₀ ℕ) : ArtinGaloisNs28 K := ∑ i, (α i : ℚ) • M i

def IsMvpolyPolyFinrankExistsPred102 [Fintype σ] (o : artinGaloisDef_192 σ) (m : ℕ) (I : Finset (σ →₀ ℕ)) : Prop :=
  ∀ α ∈ I, ∑ i, α i = m ∧ ∀ β : σ →₀ ℕ, ∑ i, β i = m → β ≺[o] α → β ∈ I

end Lattice

variable (K) in
def core_arithmetic_eq_lem_154 [Algebra F K] (S : Finset F) : ArtinGaloisNs28 K := IsSubmoduleIffPred (algebraMap F K ∘ fun s : S => (s : F))

variable (K) in
def artinGaloisDef_1180 [Algebra F K] (l : List F) : ArtinGaloisNs28 K := (l.map fun u => core_arithmetic_eq_lem_154 K {1, u}).sum

def PolynomialRingsNs910 [Algebra Ω F] (l : List F) : Prop := ∀ u ∈ l, ∀ c : Ω, u ≠ algebraMap Ω F c

def ArtinGaloisNs2124 {W σ : Type} [AddCommGroup W] [Module K W] [Algebra F K] (o : artinGaloisDef_192 σ) (G : Finset W)
    (e : Basis σ K W) (M : σ → ArtinGaloisNs28 K) (E : ArtinGaloisNs28 K) (H : σ → Finset (σ →₀ F)) : Prop := ∀ i,
  (∀ h ∈ H i, (∀ j, ArtinGaloisNormNs2 o i j → h j = 0) ∧ ∀ V, Over L Ω V →
    h.sum (fun j a => algebraMap F K a • e j) ∈ convex_measure_mem_lem_12 V (matrix_linear_le_lem_4 E V) (G : Set W)) ∧
  ArtinGaloisMemNs ((H i).image (· i)) ∧ CombinatoricsGraphNs772 L Ω (core_arithmetic_eq_lem_154 K ((H i).image (· i))) (M i + E)

variable (F) in
def PolynomialRingsNs30 [Algebra F K] (N : ArtinGaloisNs28 K) : Prop := ∃ S T : Finset F, ArtinGaloisMemNs S ∧ ArtinGaloisMemNs T ∧ CombinatoricsGraphNs772 L Ω N (core_arithmetic_eq_lem_154 K S - core_arithmetic_eq_lem_154 K T)

variable (F) in
def poly_eq_lem_2 [Algebra F K] (N : ArtinGaloisNs28 K) (V : ValuationSubring K) : Set F := {a | V.valuation (algebraMap F K a) ≤ matrix_linear_le_lem_4 N V}

variable {L Ω}

def ArtinGaloisMemNs2 (b : Valuation Ω ℝ≥0) (V : ValuationSubring K) : Prop := ∀ a, b a ≤ 1 → algebraMap Ω K a ∈ V

variable {t : Ω} {Y : Type} [AddCommGroup Y] [Module Ω Y]

def ArtinGaloisDegreeNs (Λ : ValuationSubring K → Set Y) (ν : ArtinGaloisDefsNs6 L t → Y → ℝ≥0) (U : Submodule Ω Y) : Prop :=
  MatrixLinearLocalNs ν U ∧ ∀ (b : ArtinGaloisDefsNs6 L t) V, ArtinGaloisMemNs2 b.1 V → ∀ φ ∈ U, ν b φ ≤ 1 → φ ∈ Λ V

def MatrixLinearNs622 (ν : ArtinGaloisDefsNs6 L t → Y → ℝ≥0) (U : Submodule Ω Y) (S : Set Y) : Prop := ∀ s ∈ S, s ∈ U ∧ ∀ b, ν b s ≤ 1

variable (Ω) in
def Closed2 (Λ : ValuationSubring K → Set Y) : Prop := ∀ V, 0 ∈ Λ V ∧ (∀ φ ∈ Λ V, ∀ ψ ∈ Λ V, φ + ψ ∈ Λ V) ∧
  ∀ c : Ω, algebraMap Ω K c ∈ V → ∀ φ ∈ Λ V, c • φ ∈ Λ V

def prod_eq_lem_8 {J : Type} [Fintype J] (l : J → ArtinGaloisDefsNs6 L t → ℝ≥0) (b : ArtinGaloisDefsNs6 L t) (z : J → Ω) : ℝ≥0 :=
  Finset.univ.sup fun j => b.1 (z j) / l j b

def PolynomialRingsNs10 (l : ArtinGaloisDefsNs6 L t → ℝ≥0) : Prop := (∀ b, ∃ c : Ω, c ≠ 0 ∧ b.1 c = l b) ∧ ConvexMeasureNs18 fun b => matrixLinearDef_900 (l b)

variable [Algebra Ω F] [Algebra F K]

variable (L) in
def MatrixLinearNs130 {ι : Type} [LinearOrder ι] (Λ : ValuationSubring K → Set Y) (p : ι → Y →ₗ[Ω] F) (N : ι → ArtinGaloisNs28 K) : Prop :=
  ∀ V, Over L Ω V → ∀ φ ∈ Λ V, ((∀ i, p i φ = 0) → φ = 0) ∧ ∀ i, (∀ j, i < j → p j φ = 0) → p i φ ∈ poly_eq_lem_2 F (N i) V

variable (L Ω F) in
structure ConvexMeasureNs [Module F Y] {ι : Type} (Λ : ArtinGaloisNs28 K → ValuationSubring K → Set Y) (N : ι → ArtinGaloisNs28 K) : Prop where
  statement_type_bridge : ∀ D D', CombinatoricsGraphNs772 L Ω D D' → ∀ V, Over L Ω V → Λ D V = Λ D' V
  down : ∀ D (u : F) V φ, φ ∈ Λ (D + core_arithmetic_eq_lem_154 K {1, u}) V → u • φ ∈ Λ (D + core_arithmetic_eq_lem_154 K {1, u}) V → φ ∈ Λ D V
  up : ∀ D (u : F) V, ∀ φ ∈ Λ D V, ∀ ψ ∈ Λ D V, φ + u • ψ ∈ Λ (D + core_arithmetic_eq_lem_154 K {1, u}) V
  IsMatrixLinearIffPred80 : ∃ (_ : LinearOrder ι) (p : ι → Y →ₗ[Ω] F), ∀ D, MatrixLinearNs130 L (Λ D) p fun i => N i + D

variable (F) in
def coeffSumDef_2 {W σ : Type} [AddCommGroup W] [Module K W] (G : Finset W) (e : Basis σ K W) (m : ℕ) (I : Finset (σ →₀ ℕ))
    (D : ArtinGaloisNs28 K) (V : ValuationSubring K) : Set (MvPolynomial σ F) :=
  {φ | φ.support ⊆ I ∧ IsCoreArithmeticExistsPred16 G e m D V (map (algebraMap F K) φ)}

@[reducible] def idealDef_278 {σ : Type} (o : artinGaloisDef_192 σ) (I : Finset (σ →₀ ℕ)) : LinearOrder I :=
  LinearOrder.lift' (fun α => o.toSyn α.1) fun _ _ h => Subtype.ext (o.toSyn.injective h)

variable (K) in
def core_arithmetic_eq_of_matrix_lem_476 {J : Type} [Fintype J] (S₀ : Finset F) (S : J → Finset F) (α : J →₀ ℕ) : ArtinGaloisNs28 K :=
  core_arithmetic_eq_lem_154 K S₀ + mono (fun j => core_arithmetic_eq_lem_154 K (S j)) α

def prods_2 {J : Type} [Fintype J] (S₀ : Finset F) (S : J → Finset F) (α : J →₀ ℕ) : Finset F := S₀ * ∏ j, S j ^ α j

variable (Ω) in
def val_iff_lem_160 (S : Finset F) : SchemesCurvesNs8 Ω F := matrix_eq_of_mvpoly_poly_lem_14 Ω fun s : S => (s : F)

variable (L) in
def CutOutInWeight (S : Finset F) (a : F) (Z : Finset (Place Ω F)) : Prop := a ≠ 0 ∧
  (∃ l : S → L, a = ∑ s : S, IsAbelianHeightsLePred24 Ω (l s) * (s : F)) ∧ core_arithmetic_eq_lem_300 Ω a + val_iff_lem_160 Ω S = ∑ P ∈ Z, Finsupp.single P 1

variable (Ω) in
def ArtinGaloisNs1314 (S₀ S : Finset F) : Prop := ArtinGaloisMemNs S₀ ∧ ArtinGaloisMemNs S ∧ Submodule.span Ω (S₀ : Set F) = matrixDef_200 Ω (val_iff_lem_160 Ω S₀) ∧
  0 < (val_iff_lem_160 Ω S).deg_ne_lem ∧ 2 * (genus Ω F : ℤ) + (val_iff_lem_160 Ω S).deg_ne_lem ≤ (val_iff_lem_160 Ω S₀).deg_ne_lem

variable (t) (y : F) (B : ArtinGaloisNs28 K →ₗ[ℚ] ArtinGaloisNs28 K →ₗ[ℚ] ℝ)

variable (Ω) in
def sum_eq_lem_42 (N N' : ArtinGaloisNs28 K) : ℝ := finrank Ω⟮y⟯ F * B N N'

def core_arithmetic_le_lem_14 (N : ArtinGaloisNs28 K) : ℝ := sum_eq_lem_42 Ω y B (convex_measure_eq_lem_120 K t) N + 1 - genus Ω F

variable (L)

def MatrixLinearProductsNs (N : ArtinGaloisNs28 K) : Prop := PolynomialRingsNs30 L Ω F N ∧ 2 * (genus Ω F : ℝ) ≤ sum_eq_lem_42 Ω y B (convex_measure_eq_lem_120 K t) N

def ConvexMeasureNs74 {ι : Type} [Fintype ι] (Λ : ValuationSubring K → Set Y) (N : ι → ArtinGaloisNs28 K) (a : ℝ) : Prop :=
  ∃ (ν : ArtinGaloisDefsNs6 L t → Y → ℝ≥0) (U : Submodule Ω Y), ArtinGaloisDegreeNs Λ ν U ∧ (finrank Ω U : ℝ) = ∑ i, core_arithmetic_le_lem_14 t y B (N i) ∧
    ∑ i, sum_eq_lem_42 Ω y B (N i) (N i) / 2 - a ≤ submoduleDef_78 ν U

variable {L t}

structure Loc (E : ArtinGaloisNs28 K → SchemesCurvesNs8 Ω F) (l : ArtinGaloisNs28 K → Place Ω F → ArtinGaloisDefsNs6 L t → ℝ≥0) : Prop where
  add : ∀ N N' N'', PolynomialRingsNs30 L Ω F N → PolynomialRingsNs30 L Ω F N' → CombinatoricsGraphNs772 L Ω N'' (N + N') → E N'' = E N + E N' ∧ l N'' = l N * l N'
  cl : ∀ S, ArtinGaloisMemNs S → E (core_arithmetic_eq_lem_154 K S) = val_iff_lem_160 Ω S ∧ ∀ P b, l (core_arithmetic_eq_lem_154 K S) P b = core_arithmetic_eq_lem_236 (fun s : S => (s : F)) P b.1
  size : ∀ N, PolynomialRingsNs30 L Ω F N → ∀ P, PolynomialRingsNs10 (l N P)
  deg : ∀ N, PolynomialRingsNs30 L Ω F N → sum_eq_lem_42 Ω y B (convex_measure_eq_lem_120 K t) N = (E N).deg_ne_lem
  val : ∀ N, PolynomialRingsNs30 L Ω F N → ∀ (b : ArtinGaloisDefsNs6 L t) a, (∀ V, ArtinGaloisMemNs2 b.1 V → a ∈ poly_eq_lem_2 F N V) →
    a ∈ matrixDef_200 Ω (E N) ∧ ∀ P, b.1 (P.val (a * P.polynomial_rings_exists_lem_18 ^ E N P)) ≤ l N P b

def Base : Prop := LinearRecurrenceNs64 ∧ DegStruct10

def ArtinGaloisStruct86 (p : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω], Ω → Prop) : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), CoreArithmeticValuesNs L t → p L Ω t

def IsArtinGaloisPropPred96 (p : ∀ (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K], Ω → K →
    (ArtinGaloisNs28 K →ₗ[ℚ] ArtinGaloisNs28 K →ₗ[ℚ] ℝ) → Prop) : Prop :=
  IsArtinGaloisPropPred84 fun L Ω K _ _ _ _ _ t x => ∀ B, ArtinGaloisStruct472 L t x B → p L Ω K t x B

def CoreArithmeticNs3454 (p : ∀ (L Ω K F : Type) [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]
    [Algebra Ω F] [Algebra F K], Ω → F → (ArtinGaloisNs28 K →ₗ[ℚ] ArtinGaloisNs28 K →ₗ[ℚ] ℝ) → Prop) : Prop :=
  IsArtinGaloisPropPred96 fun L Ω K _ _ _ _ _ t x B => ∀ (F : Type) [Field F] [Algebra Ω F] [Algebra F K] [IsScalarTower Ω F K]
    [MatrixLinearNs232 Ω F] (y : F), algebraMap F K y = x → p L Ω K F t y B

end Arithmetic2.Parshin.MatrixLinearNs1896
