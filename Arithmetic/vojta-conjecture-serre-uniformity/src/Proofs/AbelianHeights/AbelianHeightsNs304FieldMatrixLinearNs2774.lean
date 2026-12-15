module
public import Proofs.AbelianHeights.GaloisImagesExplicitBounds
public import Proofs.CombinatoricsGraph.CorollariesMatrixZmod32Part2
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2

@[expose] public section

open Corollaries AbcStatement UpperHalfPlane Matrix Real NumberField IsDedekindDomain Module Filter Topology
open scoped MatrixGroups Classical

namespace AbelianHeightsNs304
noncomputable section

abbrev MatrixLinearNs2774 := Matrix (Fin 2) (Fin 2) ℤ
abbrev zmodZmodDef (N : ℕ) (X : MatrixLinearNs2774) : matrixZmodDef_32 N := X.map ((↑) : ℤ → ZMod N)
abbrev Sub (p : ℕ) := Submodule (ZMod p) (matrixZmodDef_32 p)

section h_step_hyp_16074
variable {p : ℕ} [Fact p.Prime]

def ConvexMeasureNs724 (U : Sub p) (X : matrixZmodDef_32 p) : Prop := ∀ Y ∈ U, matrixZmodMatrixDef_16 X Y = 0
def matrix_linear_eq_lem_120 (g h : matrixZmodDef_32 p) (U : Sub p) : Sub p := U.map (LinearMap.mulLeftRight (ZMod p) (g, h))
def ArtinGaloisNs950 (i : ℕ) (U : Sub p) : Prop := finrank (ZMod p) U = i ∧
  (i = 3 ∧ (∀ X, ConvexMeasureNs724 U X → X.det = 0) ∨ i = 2 ∧ ∃ X ∈ U, X.det ≠ 0)
def wt (i y : ℕ) (U : Sub p) (X : matrixZmodDef_32 p) (m : ℝ) : ℝ :=
  (if X ∈ U then exp (-2 * π * m / √y) else 0) +
    if ConvexMeasureNs724 U X then y / p ^ (4 - i) * exp (-2 * π * m * √y / p ^ 2) else 0

structure DetSumStruct (i y N m₀ : ℕ) (c : Sub p → ℤ → matrixZmodDef_32 p → ℤ) (F : Sub p → matrixZmodDef_32 p → ℍ → ℂ) (U : Sub p) : Prop where
  expansion : ∀ X, PolynomialRingsNs2194 p m₀ (F U X) fun k => (c U ((k : ℤ) - m₀) X : ℂ)
  inversion : ∀ X τ, F U X (ModularGroup.S • τ) = ((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (matrixZmodMatrixDef_16 X Y) * F U Y τ
  dvd : ∀ m X, (2 * p : ℤ) ∣ c U m X
  low : ∀ m X, m < -(m₀ : ℤ) → c U m X = 0
  off : ∀ (m : ℤ) X, (m : ZMod p) ≠ -X.det → c U m X = 0
  const : ∀ X, X.det = 0 → X ≠ 0 → c U 0 X = N * wt i y U X 0
  polar : ∀ (m : ℕ) X, 0 < m → m ≤ m₀ → (m : ZMod p) = X.det →
    N * wt i y U X m / 2 ≤ c U (-(m : ℤ)) X ∧ c U (-(m : ℤ)) X ≤ 2 * N * wt i y U X m
  move : ∀ g h : matrixZmodDef_32 p, g.det * h.det = 1 → ∀ m X, c (matrix_linear_eq_lem_120 g h U) m (g * X * h) = c U m X
  adj : ∀ U' : Sub p, (∀ X, X.adjugate ∈ U' ↔ X ∈ U) → ∀ m X, c U' m X.adjugate = c U m X

def nat_deg_exists_lem (f : ℍ → ℂ) (τ : ℍ) : ℕ∞ := analyticOrderAt (fun z => f (ofComplex z)) τ
def sumDef_10 (i y : ℕ) (U : Sub p) (τ₁ τ₂ : ℍ) : ℝ := ∑' X : {X // CoreArithmeticNs3616 X τ₁ τ₂}, wt i y U (zmodZmodDef p X.1) X.1.det
def IsCardLtPred4 (y : ℕ) (U : Sub p) (X : MatrixLinearNs2774) : Prop := zmodZmodDef p X ≠ 0 ∧ zmodZmodDef p X ∈ U ∧ X.det ^ 2 ≤ y
def lo (y : ℕ) (U : Sub p) (τ₁ τ₂ : ℍ) : ℕ := {X | CoreArithmeticNs3616 X τ₁ τ₂ ∧ IsCardLtPred4 y U X}.ncard

structure Core (i N A r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → matrixZmodPrimeDef p) (n : ℕ)
    (m : Sub p → Fin r → Fin r → matrixZmodPrimeDef p) (R : Sub p → ℍ → ℍ → ℂ) : Prop where
  pos : 0 < N ∧ 0 < n
  pole : A ≤ 10 ^ 8 * p * N
  expansion : ∀ k, PolynomialRingsNs2194 p A (b k) fun e => β k e
  prop_fld_472 : ∀ (g : SL(2, ℤ)) k, ∃ k', ∀ τ, b k (g • τ) = b k' τ
  level : ∀ (g : SL(2, ℤ)) k, zmodZmodDef p g.1 = 1 → ∀ τ, b k (g • τ) = b k τ
  tensor : ∀ U τ₁ τ₂, ArtinGaloisNs950 i U → n * R U τ₁ τ₂ = ∑ k, ∑ k', m U k k' * b k τ₁ * b k' τ₂
  twist : ∀ σ : matrixZmodPrimeDef p ≃+* matrixZmodPrimeDef p, ∃ u : Equiv.Perm (Fin r),
    (∀ k e, σ (β k e) = β (u k) e) ∧ ∀ U, ArtinGaloisNs950 i U → ∃ U', ArtinGaloisNs950 i U' ∧ ∀ τ₁ τ₂,
      n * R U' τ₁ τ₂ = ∑ k, ∑ k', (σ (m U k k') : ℂ) * b (u k) τ₁ * b (u k') τ₂
  convex_measure_eq_of_cont_lem_46 : ∀ U (g h : SL(2, ℤ)) τ₁ τ₂, ArtinGaloisNs950 i U →
    R (matrix_linear_eq_lem_120 (zmodZmodDef p g.1) (zmodZmodDef p h.1) U) τ₁ (g • τ₂) = R U (h • τ₁) τ₂
  integral : ∀ U, ArtinGaloisNs950 i U → ∀ e e', (n : matrixZmodPrimeDef p) ∣ ∑ k, ∑ k', m U k k' * β k e * β k' e'

structure Lift (i y N A r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → matrixZmodPrimeDef p) (n : ℕ)
    (m : Sub p → Fin r → Fin r → matrixZmodPrimeDef p) (R : Sub p → ℍ → ℍ → ℂ) : Prop
    extends Core i N A r b β n m R where
  order : ∀ U τ₁ τ₂, ArtinGaloisNs950 i U → ∃ μ : ℕ, nat_deg_exists_lem (R U τ₁) τ₂ = μ ∧ N * lo y U τ₁ τ₂ ≤ 100 * μ ∧
    μ ≤ 100 * N * sumDef_10 i y U τ₁ τ₂
  size : ∀ U τ₁ τ₂, ArtinGaloisNs950 i U → log ‖R U τ₁ τ₂‖ ≤ 10 ^ 30 * N * (log⁺ ‖discrMatrixDef τ₁‖ + log⁺ ‖discrMatrixDef τ₂‖ + log p ^ 3)
end h_step_hyp_16074

def ArtinGaloisHomogenizeNs : Prop := ∀ (p : ℕ) [Fact p.Prime] (i y : ℕ), 37 ≤ p → 1 ≤ y → y ≤ p ^ (4 - i) →
  ∃ N m₀ c F, 0 < N ∧ p ^ 2 ≤ m₀ ∧ ∀ U : Sub p, ArtinGaloisNs950 i U → DetSumStruct i y N m₀ c F U
def SchemesCurvesNs854 : Prop := ∀ (p : ℕ) [Fact p.Prime] (i y : ℕ), 37 ≤ p → 1 ≤ y → y ≤ p ^ (4 - i) →
  ∃ N A r b β n m R, Lift (p := p) i y N A r b β n m R

structure MatrixLinearNs718 where
  τ : ℍ
  u : ℂ
  matrix_linear_eq_lem_10600 : u ^ 6 = abelianHeightsDef_74 τ

def MatrixLinearNs718.c₄ (P : MatrixLinearNs718) : ℂ := abelianHeightsDef_246 P.τ / P.u ^ 2
def MatrixLinearNs718.c₆ (P : MatrixLinearNs718) : ℂ := abelianHeightsDef_328 P.τ / P.u ^ 3
def MatrixLinearNs718.x (P : MatrixLinearNs718) (N : ℕ) (a : Fin 2 → ZMod N) : ℂ := zmodZmodDef_50 N a P.τ / P.u
def WithoutComplexMultiplication (τ : ℍ) : Prop := ∀ X, CoreArithmeticNs3616 X τ τ → ∃ k : ℤ, X = k • 1
def MatrixLinearNs120 (X : MatrixLinearNs2774) : Prop := ∀ (k : ℤ) (Y : MatrixLinearNs2774), X = k • Y → IsUnit k
def MatrixLinearNs100 (σ : ℂ ≃+* ℂ) (P P' : MatrixLinearNs718) (N : ℕ) (M : matrixZmodDef_32 N) : Prop :=
  σ P.c₄ = P'.c₄ ∧ σ P.c₆ = P'.c₆ ∧ IsUnit M.det ∧ ∀ a, a ≠ 0 → σ (P.x N a) = P'.x N (M *ᵥ a)
def MatrixLinearExpansionNs (O : ValuationSubring ℂ) (N : ℕ) (P P' : MatrixLinearNs718) : Prop :=
  P.c₄ - P'.c₄ ∈ O.nonunits ∧ P.c₆ - P'.c₆ ∈ O.nonunits ∧ ∀ a, a ≠ 0 → P.x N a - P'.x N a ∈ O.nonunits

def CoreArithmeticNs82 : Prop := ∀ (O : ValuationSubring ℂ) (N : ℕ) (P : MatrixLinearNs718), 1 < N → (6 * N : ℂ)⁻¹ ∈ O → P.c₄ ∈ O →
  ∀ a, a ≠ 0 → P.x N a ∈ O ∧ ∀ a', a' ≠ 0 → P.x N a - P.x N a' ∈ O.nonunits → a = a' ∨ a = -a'
def Loc : Prop := ∀ (O : ValuationSubring ℂ) (p A : ℕ) [Fact p.Prime] (f : ℍ → ℂ), 37 ≤ p → (6 * p : ℂ)⁻¹ ∈ O →
  (∀ g : SL(2, ℤ), (zmodZmodDef p g.1 = 1 → ∀ τ, f (g • τ) = f τ) ∧
    ∃ β, (∀ e, β e ∈ O) ∧ PolynomialRingsNs2194 p A (fun τ => f (g • τ)) β) →
  ∀ (P : MatrixLinearNs718) (s : Finset MatrixLinearNs718) (m : MatrixLinearNs718 → ℕ) (δ : MatrixLinearNs718 → ℂ) (μ : ℕ) (ρ : ℂ), P.c₄ ∈ O → P ∉ s →
  (∀ Q ∈ insert P s, WithoutComplexMultiplication Q.τ) → Set.InjOn (fun Q : MatrixLinearNs718 => (Q.c₄, Q.c₆)) (insert P s : Finset MatrixLinearNs718) →
  (∀ Q ∈ s, MatrixLinearExpansionNs O p Q P ∧ m Q ≤ nat_deg_exists_lem f Q.τ ∧ δ Q ≠ 0 ∧ (Q.c₄ - P.c₄) / δ Q ∈ O ∧ (Q.c₆ - P.c₆) / δ Q ∈ O) →
  Tendsto (fun τ => f τ / (discrMatrixDef τ - discrMatrixDef P.τ) ^ μ) (𝓝[≠] P.τ) (𝓝 ρ) →
  ρ * (discrMatrixDef P.τ * (discrMatrixDef P.τ - 1728)) ^ μ / ∏ Q ∈ s, δ Q ^ m Q ∈ O

section Field
variable {L : Type} [Field L] [NumberField L]
def primeSpectrumIdealPrimeSpectrumDef_10 (w : HeightOneSpectrum (𝓞 L)) : ℤ := valPrimeSpectrumDef_6 w (ringChar (𝓞 L ⧸ w.asIdeal) : L)
def card_le_lem_14 (b : HeightOneSpectrum (𝓞 L) → ℝ) : ℝ := (∑ᶠ w, b w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L
def matrix_linear_eq_of_mvpoly_poly_lem_274 (p : ℕ) (j : L) : ℝ := card_le_lem_14 fun w => if valPrimeSpectrumDef_6 w j < 0 ∧ valPrimeSpectrumDef_6 w (6 * p : L) = 0 then primeSpectrumIdealPrimeSpectrumDef_10 w else 0
def IsCoreArithmeticLePred428 (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[ℚ] L) : Prop :=
  ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (σ x - x) < 1
variable (L) in
def discrFinrankLogDef_6 : ℝ := log |(discr L : ℝ)| / finrank ℚ L
def TensorLiouvilleNs68 (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)) (k : ℕ) (z z' : ℂ) : Prop :=
  ∃ a, ι a = z - z' ∧ w.valuation L a ≤ WithZero.exp (-k : ℤ)
end Field

def MatrixLinearAlgebraNs2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (i y : ℕ) (U : Sub p), 37 ≤ p → 1 ≤ y → y ≤ p ^ (4 - i) → ArtinGaloisNs950 i U →
  ∀ (L : Type) [Field L] [NumberField L] (ι : L →+* ℂ) (τ : ℍ) (P : MatrixLinearNs718) (j j' : L), ι j = discrMatrixDef τ → ι j' = discrMatrixDef P.τ →
  WithoutComplexMultiplication τ → WithoutComplexMultiplication P.τ → ∀ (s : HeightOneSpectrum (𝓞 L) → Finset MatrixLinearNs718) (k : HeightOneSpectrum (𝓞 L) → MatrixLinearNs718 → ℕ),
  (∀ w, P ∉ s w ∧ Set.InjOn (fun Q : MatrixLinearNs718 => (Q.c₄, Q.c₆)) (insert P (s w) : Finset MatrixLinearNs718) ∧ ∀ Q ∈ s w,
    valPrimeSpectrumDef_6 w (6 * p : L) = 0 ∧ 0 ≤ valPrimeSpectrumDef_6 w j ∧ 0 ≤ valPrimeSpectrumDef_6 w j' ∧ 1 ≤ k w Q ∧ TensorLiouvilleNs68 ι w (k w Q) Q.c₄ P.c₄ ∧
      TensorLiouvilleNs68 ι w (k w Q) Q.c₆ P.c₆ ∧ ∀ a, a ≠ 0 → TensorLiouvilleNs68 ι w 1 (Q.x p a) (P.x p a)) →
  card_le_lem_14 (fun w => ∑ Q ∈ s w, lo y U τ Q.τ * k w Q) ≤
    10 ^ 40 * (1 + sumDef_10 i y U τ P.τ) * (ht j + ht j' + log p ^ 3 + matrix_linear_eq_of_mvpoly_poly_lem_274 p j + matrix_linear_eq_of_mvpoly_poly_lem_274 p j')

def ArtinGaloisNs4 : Prop := ∀ (σ : ℂ ≃+* ℂ) (P : MatrixLinearNs718), (∃ P' : MatrixLinearNs718, σ P.c₄ = P'.c₄ ∧ σ P.c₆ = P'.c₆) ∧
  ∀ P' : MatrixLinearNs718, WithoutComplexMultiplication P.τ → σ P.c₄ = P'.c₄ → σ P.c₆ = P'.c₆ → WithoutComplexMultiplication P'.τ ∧ ∀ (N : ℕ) [NeZero N], 1 < N →
    ∃ M, MatrixLinearNs100 σ P P' N M ∧ σ (zmodDef_408 N) = zmodDef_408 N ^ M.det.val
def IsDetExistsPred22 : Prop := ∀ (σ : ℂ ≃+* ℂ) (P Q P' Q' : MatrixLinearNs718) (X : MatrixLinearNs2774), WithoutComplexMultiplication P.τ → CoreArithmeticNs3616 X P.τ Q.τ →
  σ (discrMatrixDef P.τ) = discrMatrixDef P'.τ → σ (discrMatrixDef Q.τ) = discrMatrixDef Q'.τ → ∃ X', CoreArithmeticNs3616 X' P'.τ Q'.τ ∧ X'.det = X.det ∧
    (MatrixLinearNs120 X → MatrixLinearNs120 X') ∧ ∀ N M M', 1 < N → MatrixLinearNs100 σ P P' N M → MatrixLinearNs100 σ Q Q' N M' →
      zmodZmodDef N X' * M = M' * zmodZmodDef N X ∨ zmodZmodDef N X' * M = -(M' * zmodZmodDef N X)

def Ext : Prop := ∀ (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ),
  (∀ ι' : K →+* ℂ, ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (ι x) = ι' x) ∧
    ∀ z, (∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) → σ z = z) → z ∈ ι.range

def ConvexMeasureFixedNs {p : ℕ} (σ : ℂ ≃+* ℂ) (τ : ℍ) (φ : matrixZmodDef_32 p) : Prop :=
  ∃ (P P' : MatrixLinearNs718) (M : matrixZmodDef_32 p) (c : ZMod p), P.τ = τ ∧ P'.τ = τ ∧ MatrixLinearNs100 σ P P' p M ∧ M * φ = c • (φ * M)
structure CoreArithmeticNs1754 {p : ℕ} {K : Type} [Field K] (ι : K →+* ℂ) (τ : ℍ) (φ : matrixZmodDef_32 p) : Prop where
  cm : WithoutComplexMultiplication τ
  ne : φ ≠ 0
  tr : φ.trace = 0
  fix : ∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) → ConvexMeasureFixedNs σ τ φ
def matrix_linear_le_lem_12 (p : ℕ) (X : MatrixLinearNs2774) : ℕ := ordCompl[p] X.det.natAbs
def IsCardLePred12 (p : ℕ) (τ : ℍ) : Prop := ∀ (t : Fin 3 → ℍ) (X Y Z : MatrixLinearNs2774), (∀ k, ∃ σ : ℂ ≃+* ℂ, σ (discrMatrixDef τ) = discrMatrixDef (t k)) →
  MatrixLinearNs120 X → MatrixLinearNs120 Y → MatrixLinearNs120 Z → CoreArithmeticNs3616 X (t 0) (t 1) → CoreArithmeticNs3616 Y (t 1) (t 2) → CoreArithmeticNs3616 Z (t 0) (t 2) →
  Squarefree (matrix_linear_le_lem_12 p X) ∧ matrix_linear_le_lem_12 p Z * (matrix_linear_le_lem_12 p X).gcd (matrix_linear_le_lem_12 p Y) ^ 2 = matrix_linear_le_lem_12 p X * matrix_linear_le_lem_12 p Y

def CoreArithmeticNs2600 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) τ (φ : matrixZmodDef_32 p),
  37 ≤ p → CoreArithmeticNs1754 ι τ φ → ∃ (τ' : ℍ) (φ' : matrixZmodDef_32 p), CoreArithmeticNs1754 ι τ' φ' ∧ φ'.det = φ.det ∧ IsCardLePred12 p τ'
def IsCardSumLePred4 : Prop := ∀ s : Finset ℕ, (∀ a ∈ s, Squarefree a ∧ ∀ b ∈ s, a * b / a.gcd b ^ 2 ∈ s) →
  ∑ a ∈ s, (a : ℝ) ^ (-1 / 4 : ℝ) ≤ exp (2 * (1 + log s.card) ^ (3 / 4 : ℝ))
def Dual : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) τ (φ : matrixZmodDef_32 p),
  37 ≤ p → CoreArithmeticNs1754 ι τ φ → φ.det = 0 → IsCardLePred12 p τ → ∃ (τ' : ℍ) (φ' : matrixZmodDef_32 p) (X : MatrixLinearNs2774), CoreArithmeticNs1754 ι τ' φ' ∧ φ'.det = 0 ∧
    IsCardLePred12 p τ' ∧ CoreArithmeticNs3616 X τ τ' ∧ X.det = p

def MatrixLinearStruct : Prop := ∀ (L K : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field K] [NumberField K] [Algebra K L]
  (b : HeightOneSpectrum (𝓞 L) → ℝ), b.support.Finite →
  (∀ w, primeSpectrumIdealPrimeSpectrumDef_10 w * (1 + Nat.log (ringChar (𝓞 L ⧸ w.asIdeal)) (finrank ℚ K)) ≤ b w ∨ ∃ t : L, w.valuation L t ≤ 1 ∧
    (∀ σ, IsCoreArithmeticLePred428 w σ → σ t = t → ∀ x : K, σ (algebraMap K L x) = algebraMap K L x) ∧
    ∑ᶠ t' ∈ {t' | ∃ σ, IsCoreArithmeticLePred428 w σ ∧ σ t = t'}, (valPrimeSpectrumDef_6 w (t' - t) : ℝ) ≤ b w) → discrFinrankLogDef_6 K ≤ card_le_lem_14 b
def IsArtinGaloisEqPred166 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field K] [NumberField K] [Algebra K L],
  {w : HeightOneSpectrum (𝓞 L) | ∃ σ, IsCoreArithmeticLePred428 w σ ∧ σ ≠ 1}.Finite ∧
  card_le_lem_14 (fun w : HeightOneSpectrum (𝓞 L) => if ∃ σ, IsCoreArithmeticLePred428 w σ ∧ ∃ x : K, σ (algebraMap K L x) ≠ algebraMap K L x
    then primeSpectrumIdealPrimeSpectrumDef_10 w else 0) ≤ 2 * discrFinrankLogDef_6 K
def TensorLiouvilleNs200 : Prop := ∀ (L : Type) [Field L] [NumberField L], (∀ w : HeightOneSpectrum (𝓞 L), 1 ≤ primeSpectrumIdealPrimeSpectrumDef_10 w ∧ primeSpectrumIdealPrimeSpectrumDef_10 w ≤ finrank ℚ L) ∧
  (∀ l : ℕ, l.Prime → card_le_lem_14 (fun w : HeightOneSpectrum (𝓞 L) => if valPrimeSpectrumDef_6 w (l : L) = 0 then 0 else primeSpectrumIdealPrimeSpectrumDef_10 w) = log l) ∧
  (∀ (K : Type) [Field K] [NumberField K] (f : K →+* L) (p : ℕ) (j : K), matrix_linear_eq_of_mvpoly_poly_lem_274 p (f j) = matrix_linear_eq_of_mvpoly_poly_lem_274 p j) ∧
  ∀ (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)), ∃ O : ValuationSubring ℂ, ∀ x,
    (ι x ∈ O ↔ w.valuation L x ≤ 1) ∧ (ι x ∈ O.nonunits ↔ w.valuation L x < 1)
def MatrixLinearNs1182 : Prop := ∀ l : ℕ, l.Prime → ∃ Ψ : MvPolynomial (Fin 2) ℤ, (∀ k, Ψ.degreeOf k ≤ l) ∧ Ψ.totalDegree < 2 * l ∧
  ∀ (τ : ℍ) (z : ℂ), ∏ B, (z - discrMatrixDef (mvpolyPolyAbsDef_84 l B τ)) =
    (z - discrMatrixDef τ ^ l) * (z ^ l - discrMatrixDef τ) + l * MvPolynomial.aeval ![discrMatrixDef τ, z] Ψ
def ArtinGaloisNs2818 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) τ (j : K), 37 ≤ p →
  ι j = discrMatrixDef τ → (∀ φ : matrixZmodDef_32 p, CoreArithmeticNs1754 ι τ φ → φ.det ≠ 0 → p * matrix_linear_eq_of_mvpoly_poly_lem_274 p j ≤ finrank ℚ K * ht j) ∧
    ∀ τ' (j' : K) (X : MatrixLinearNs2774), ι j' = discrMatrixDef τ' → CoreArithmeticNs3616 X τ τ' → X.det = p → p * matrix_linear_eq_of_mvpoly_poly_lem_274 p j ≤ finrank ℚ K * (ht j + ht j')

def core_arithmetic_ne_zero_lem_632 {p : ℕ} (φ : matrixZmodDef_32 p) : ℝ := (p : ℝ) ^ (if φ.det = 0 then 1 / 4 else 1 / 2 : ℝ)
def IsFinrankPrimeIffPred2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) (P : MatrixLinearNs718) (φ : matrixZmodDef_32 p)
  (j : K), 37 ≤ p → ι j = discrMatrixDef P.τ → CoreArithmeticNs1754 ι P.τ φ → IsCardLePred12 p P.τ → finrank ℚ K ≤ p →
  (∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) ↔ ConvexMeasureFixedNs σ P.τ φ ∧ σ P.c₄ = P.c₄ ∧ σ P.c₆ = P.c₆) →
  discrFinrankLogDef_6 K ≤ 10 ^ 50 * (finrank ℚ K / core_arithmetic_ne_zero_lem_632 φ + exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) / p ^ (1 / 80 : ℝ)) *
    (ht j + log p ^ 3 + matrix_linear_eq_of_mvpoly_poly_lem_274 p j) + 10 * log p * (1 + matrix_linear_eq_of_mvpoly_poly_lem_274 p j)
def TensorLiouvilleTellNs : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) τ (φ : matrixZmodDef_32 p)
  (j : K), 37 ≤ p → ι j = discrMatrixDef τ → CoreArithmeticNs1754 ι τ φ → IsCardLePred12 p τ →
  core_arithmetic_ne_zero_lem_632 φ ^ 2 ≤ 10 ^ 50 * (finrank ℚ K + core_arithmetic_ne_zero_lem_632 φ * √(finrank ℚ K)) * (ht j + log p ^ 3 + matrix_linear_eq_of_mvpoly_poly_lem_274 p j) + 100 * discrFinrankLogDef_6 K
def IsMatrixLinearExistsPred472 : Prop := ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic] (p : ℕ)
  [Fact p.Prime], 37 ≤ p → GaloisImages.WithoutComplexMultiplication W → (GaloisImages.ContainsSpecialLinear W p → ¬(p : ℤ) ∣ discr F → GaloisImages.Full W p) ∧
  (¬GaloisImages.ContainsSpecialLinear W p ∨ GaloisImages.MatrixLinearNs12 W p → ∃ (K : Type) (_ : Field K) (_ : NumberField K) (ι : K →+* ℂ) (τ : ℍ) (φ : matrixZmodDef_32 p),
    finrank ℚ K ≤ 60 * finrank ℚ F ∧ CoreArithmeticNs1754 ι τ φ ∧ (φ.det = 0 → GaloisImages.IsAbelianHeightsExistsPred W p ∧ ¬GaloisImages.MatrixLinearNs12 W p))
def CoreArithmeticNs202 : Prop := TensorLiouvilleNs200 → Ext → ArtinGaloisNs4 → IsMatrixLinearExistsPred472 → CoreArithmeticNs2600 → Dual → ArtinGaloisNs2818 → IsFinrankPrimeIffPred2 → TensorLiouvilleTellNs → GaloisImages.PrimeStruct

end
end AbelianHeightsNs304
