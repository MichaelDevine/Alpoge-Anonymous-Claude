import Proofs.MatrixLinear.ArtinGaloisNs2BaseMultiplicativeSpectrumPoint

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

def IsMatrixLinearPropPred16 (p : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω) (r : ℕ),
    (ArtinGaloisDefsNs6 L t → (Fin r → Ω) → ℝ≥0) → Prop) : Prop := ArtinGaloisStruct86 fun L Ω _ _ _ t => ∀ (r : ℕ)
  (ν : ArtinGaloisDefsNs6 L t → (Fin r → Ω) → ℝ≥0), MatrixLinearLocalNs ν (⊤ : Submodule Ω (Fin r → Ω)) → p L Ω t r ν

def MatrixLinearNs2880 : Prop := ArtinGaloisStruct86 fun L Ω _ _ _ t => ∀ (F : Type) (ρ : ℕ) (d : Finset (MatrixLinearBaseNs Ω F ρ)),
  (∃ i ∈ d, i.c ≠ 0) → Submodule.span Ω (sum_eq_lem_1098 d : Set (Fin ρ → Ω)) = ⊤ → ∃ ν : ArtinGaloisDefsNs6 L t → (Fin ρ → Ω) → ℝ≥0,
    MatrixLinearLocalNs ν (⊤ : Submodule Ω (Fin ρ → Ω)) ∧ ∀ b v, ν b v ≤ 1 ↔ v ∈ core_arithmetic_mem_lem_4 b.1 d

def ConvexMeasureNs1732 : Prop := IsMatrixLinearPropPred16 fun L Ω _ _ _ t r ν => ∀ κ : Fin r → Ω,
  (∀ b, ∃ c : L, ∀ v, ν b v ≤ 1 → b.1 (κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1) → IsMatrixExistsPred56 ν κ

def MatrixLinearNs2612 : Prop := IsMatrixLinearPropPred16 fun L Ω _ _ _ t r ν => ∀ (s : ℕ) (Ξ : Matrix (Fin s) (Fin r) Ω),
  MatrixLinearLocalNs (fun b => ν b ⊔ fun v => Finset.univ.sup fun a => b.1 ((Ξ *ᵥ v) a)) (⊤ : Submodule Ω (Fin r → Ω)) ∧
  ConvexMeasureNs18 (IsLogPrimeEqPred ν Ξ) ∧ ∀ b (m m' : Matrix (Fin r) (Fin r) Ω),
    (∀ v, ν b v ≤ 1 → v ∈ Submodule.span b.1.integer (Set.range m)) →
    (∀ j, ν b (m' j) ≤ 1 ∧ ∀ a, b.1 ((Ξ *ᵥ m' j) a) ≤ 1) → m'.det ≠ 0 →
      IsLogPrimeEqPred ν Ξ b ≤ matrixLinearDef_900 (b.1 m'.det) - matrixLinearDef_900 (b.1 m.det)

def PolynomialRingsLiftNs4 : Prop := IsMatrixLinearPropPred16 fun L Ω _ _ _ t r ν => ∀ (s : ℕ) (Ξ : Matrix (Fin s) (Fin r) Ω),
  ∀ U ≤ (⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin, submoduleDef_78 (fun b => coreArithmeticDef_68 (ν b) Ξ.mulVecLin ⊤) U ≤ integrable_integral_eq_of_tendsto_lem (IsLogPrimeEqPred ν Ξ)

def MatrixLinearNs2910 : Prop := ArtinGaloisStruct86 fun L Ω _ _ _ t => ∀ (V : Type) [AddCommGroup V] [Module Ω V]
  (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) (W : Submodule Ω V) (k ε : ℝ), MatrixLinearLocalNs ν W → (∀ U ≤ W, submoduleDef_78 ν U ≤ k) → 0 < ε →
    ∃ (n : ℕ) (e : Fin n → V), LinearIndependent Ω e ∧ Submodule.span Ω (Set.range e) = W ∧
      ∑ i, max 0 (matrix_linear_eq_lem_192 (Ω := Ω) ν e i) ≤ k + ε

def MatrixLinearLocalNs2 : Prop := IsMatrixLinearPropPred16 fun L Ω _ _ _ t r ν => ∀ ε : Matrix (Fin r) (Fin r) Ω, ε.det ≠ 0 →
  (∃ m, CoreArithmeticNs1322 ν ε m) ∧ ∑ i, matrix_linear_eq_lem_192 (Ω := Ω) ν ε i = submoduleDef_78 ν (⊤ : Submodule Ω (Fin r → Ω)) ∧ ∀ m, CoreArithmeticNs1322 ν ε m → ∀ i,
    (∀ b, m b i i ≠ 0) ∧ ConvexMeasureNs18 (fun b => -matrixLinearDef_900 (b.1 (m b i i))) ∧
      integrable_integral_eq_of_tendsto_lem (fun b => -matrixLinearDef_900 (b.1 (m b i i))) = matrix_linear_eq_lem_192 (Ω := Ω) ν ε i

def MatrixLinearNs1826 : Prop := IsMatrixLinearPropPred16 fun L Ω _ _ _ t r ν => ∀ (κ : Fin r → Ω) (ε : ℝ), IsMatrixExistsPred56 ν κ → 0 < ε →
  ∃ ν' : ArtinGaloisDefsNs6 L t → (Fin r → Ω) → ℝ≥0, MatrixLinearLocalNs ν' (⊤ : Submodule Ω (Fin r → Ω)) ∧ ν' ≤ ν ∧ IsMatrixExistsPred56 ν' κ ∧
    (∀ i, 0 ≤ matrix_linear_eq_lem_192 (Ω := Ω) ν' (1 : Matrix (Fin r) (Fin r) Ω) i) ∧
    submoduleDef_78 ν' (⊤ : Submodule Ω (Fin r → Ω)) ≤ ∑ i, max 0 (matrix_linear_eq_lem_192 (Ω := Ω) ν (1 : Matrix (Fin r) (Fin r) Ω) i) + ε

def MatrixLinearTransportNs : Prop := IsMatrixLinearPropPred16 fun L Ω _ _ _ t r ν => ∀ (s : ℕ) (Ξ : Matrix (Fin s) (Fin r) Ω) (κ : Fin r → Ω) (ε : ℝ),
  (∀ v, Ξ *ᵥ v = 0 → κ ⬝ᵥ v = 0) → IsMatrixExistsPred56 ν κ → 0 < ε → ∃ (n : ℕ) (π : Matrix (Fin (n + 1)) (Fin r) Ω)
    (κ' : Fin (n + 1) → Ω) (ν' : ArtinGaloisDefsNs6 L t → (Fin (n + 1) → Ω) → ℝ≥0), MatrixLinearLocalNs ν' (⊤ : Submodule Ω (Fin (n + 1) → Ω)) ∧
      (∀ b v, ν' b (π *ᵥ v) ≤ ν b v) ∧ κ' ᵥ* π = κ ∧ IsMatrixExistsPred56 ν' κ' ∧
      (∀ i, 0 ≤ matrix_linear_eq_lem_192 (Ω := Ω) ν' (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Ω) i) ∧
      submoduleDef_78 ν' (⊤ : Submodule Ω (Fin (n + 1) → Ω)) ≤ integrable_integral_eq_of_tendsto_lem (IsLogPrimeEqPred ν Ξ) + ε

def ArtinGaloisNs1554 : Prop := ArtinGaloisStruct86 fun L Ω _ _ _ t => ∀ (r : ℕ) (ν : ArtinGaloisDefsNs6 L t → (Fin (r + 1) → Ω) → ℝ≥0)
  (P : Finset (Fin (r + 1) → Ω)) (a : Ω), MatrixLinearLocalNs ν (⊤ : Submodule Ω (Fin (r + 1) → Ω)) → a ≠ 0 →
    ∃ ε, ε.det ≠ 0 ∧ General ν P a ε

def IsAbelianHeightsExistsPred240 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (V : ValuationSubring K), (∀ D, ∃ u, GeneralPosition D V u) ∧
  (∀ D u, GeneralPosition D V u → u ≠ 0 ∧ GeneralPosition (-D) V u⁻¹ ∧ (∀ u', GeneralPosition D V u' ↔ V.valuation u' = V.valuation u) ∧
    ∀ D' u', GeneralPosition D' V u' → GeneralPosition (D + D') V (u * u') ∧ GeneralPosition (D - D') V (u / u')) ∧
  (∀ D u (n : ℕ), (GeneralPosition D V u → GeneralPosition ((n : ℚ) • D) V (u ^ n)) ∧ (0 < n → GeneralPosition ((n : ℚ) • D) V (u ^ n) → GeneralPosition D V u)) ∧
  ∀ (ι : Type) [Fintype ι] (s : ι → K) u, s ≠ 0 →
    (GeneralPosition (IsSubmoduleIffPred s) V u ↔ V.valuation u = Finset.univ.sup fun i => V.valuation (s i))

def ArtinGaloisNs1784 : Prop := IsArtinGaloisPropPred84 fun L Ω K _ _ _ _ _ t x => ∀ (B : ArtinGaloisNs28 K →ₗ[ℚ] ArtinGaloisNs28 K →ₗ[ℚ] ℝ) (H N : ArtinGaloisNs28 K)
  (c : ArtinGaloisDefsNs6 L t → Ω), IsMatrixLinearLePred8 L Ω B H → (∀ b, c b ≠ 0) → ConvexMeasureNs18 (fun b => -matrixLinearDef_900 (b.1 (c b))) →
  (∀ b V, MatrixLinearNs622 b.1 V → ∀ u, GeneralPosition N V u → algebraMap Ω K (c b) / u ∈ V) →
    integrable_integral_eq_of_tendsto_lem (fun b => -matrixLinearDef_900 (b.1 (c b))) * B H (convex_measure_eq_lem_120 K t) ≤ B H N

def MatrixLinearNs2390 : Prop := IsArtinGaloisPropPred84 fun L Ω K _ _ _ _ _ t x => ∀ B, ArtinGaloisStruct472 L t x B → ∀ (W : Type) [AddCommGroup W]
  [Module K W] (r : ℕ) (G : Finset W) (e : Basis (Fin (r + 2)) K W) (M : Fin (r + 2) → ArtinGaloisNs28 K), CoreArithmeticNs908 L Ω G e M →
    IsMatrixLinearLePred8 L Ω B (M (.last _)) ∧ IsMatrixLinearLePred8 L Ω B (M (.last _) + M (Fin.last r).castSucc)

def ArtinGaloisNs960 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t x : K),
  Algebra.IsAlgebraic k⟮t, x⟯ K → Submodule.span K {KaehlerDifferential.D k K t, KaehlerDifferential.D k K x} = ⊤

def MatrixLinearNs2346 : Prop := ∀ (K₀ K : Type) [Field K₀] [Field K] [Algebra K₀ K] (V₀ : ValuationSubring K₀),
  ∃ V : ValuationSubring K, V.comap (algebraMap K₀ K) = V₀ ∧ ∀ (Ψ : Finset (K₀ × K₀)) (ω : K₀ × K₀) (c : K),
    ω ≠ 0 → c ≠ 0 → c⁻¹ • Prod.map (algebraMap K₀ K) (algebraMap K₀ K) ω ∈
      Submodule.span V (Prod.map (algebraMap K₀ K) (algebraMap K₀ K) '' Ψ) →
        ∃ c₀ : K₀, c₀ ≠ 0 ∧ algebraMap K₀ K c₀ / c ∈ V ∧ c₀⁻¹ • ω ∈ Submodule.span V₀ (Ψ : Set (K₀ × K₀))

def MatrixLinearNs2732 : Prop := IsArtinGaloisPropPred84 fun L Ω K _ _ _ _ _ t x => ∀ A A', MatrixLinearStruct40 L t x A A' → ∀ (Ψ : Finset K) (ω : K × K)
  (m : ℕ) (s : K), ω ≠ 0 → 0 < m → s ≠ 0 → ¬∀ V, Over L Ω V → ∃ c : K, c ≠ 0 ∧
    c⁻¹ • ω ∈ Submodule.span V (matrixDef_2 A A' '' Ψ) ∧ s * c ^ m ∈ V ∧ s * c ^ m * algebraMap Ω K t ∈ V ∧ s * c ^ m * x ∈ V

def IsMatrixLinearPropPred96 (p : ∀ (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] (t : Ω) (_ : K) (r : ℕ),
    (ArtinGaloisDefsNs6 L t → (Fin (r + 1) → Ω) → ℝ≥0) → Finset (Fin (r + 1) → Ω) → Finset (IsMultiplicativeSpectrumPoint K (r + 1)) → ArtinGaloisNs28 K → ArtinGaloisNs28 K → ArtinGaloisNs28 K →
      Prop) : Prop := IsArtinGaloisPropPred84 fun L Ω K _ _ _ _ _ t x => ∀ A A', MatrixLinearStruct40 L t x A A' → ∀ r κ ν P G D PolynomialRingsNs2010 PolynomialRingsNs1076,
  PolynomialRingsNs1658 A A' κ ν P G D PolynomialRingsNs2010 PolynomialRingsNs1076 → p L Ω K t x r ν P G D PolynomialRingsNs2010 PolynomialRingsNs1076

def MatrixLinearMapsNs2 : Prop := IsArtinGaloisPropPred84 fun L Ω K _ _ _ _ _ t x => ∀ A A', MatrixLinearStruct40 L t x A A' → ∀ (r n : ℕ) κ
  (ν : ArtinGaloisDefsNs6 L t → (Fin r → Ω) → ℝ≥0) P G (ι : Type) [Fintype ι] (s : ι → K) PolynomialRingsNs2010 PolynomialRingsNs1076, s ≠ 0 →
  PolynomialRingsNs1658 A A' κ ν P G (IsSubmoduleIffPred s) PolynomialRingsNs2010 PolynomialRingsNs1076 → ∀ (π : Matrix (Fin n) (Fin r) Ω) κ' (ν' : ArtinGaloisDefsNs6 L t → (Fin n → Ω) → ℝ≥0),
  MatrixLinearLocalNs ν' (⊤ : Submodule Ω (Fin n → Ω)) → (∀ b v, ν' b (π *ᵥ v) ≤ ν b v) → κ' ᵥ* π = κ → IsMatrixExistsPred56 ν' κ' →
    ∃ (P' : _) (G' : _) (k : ℕ), PolynomialRingsNs1658 A A' κ' ν' P' G' (IsSubmoduleIffPred s + (k : ℚ) • convex_measure_eq_lem_120 K t) PolynomialRingsNs2010 PolynomialRingsNs1076

def ArtinGaloisNs2064 : Prop := IsMatrixLinearPropPred96 fun L Ω K _ _ _ _ _ t x r ν P G D PolynomialRingsNs2010 PolynomialRingsNs1076 => CoreArithmeticNs198 L t x G D

def MatrixLinearNs566 : Prop := IsMatrixLinearPropPred96 fun L Ω K _ _ _ _ _ t x r ν P G D PolynomialRingsNs2010 PolynomialRingsNs1076 =>
  Submodule.span K (G : Set (IsMultiplicativeSpectrumPoint K (r + 1))) = ⊤ ∧ ∀ ε : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω, ε.det ≠ 0 →
    ∃ e : Basis (Fin (r + 2)) K (IsMultiplicativeSpectrumPoint K (r + 1)), IsMatrixEqPred64 ε e

def MatrixLinearNs820 : Prop := IsMatrixLinearPropPred96 fun L Ω K _ _ _ _ _ t x r ν P G D PolynomialRingsNs2010 PolynomialRingsNs1076 => ∀ ε e m M, IsMatrixEqPred64 ε e → CoreArithmeticNs1322 ν ε m →
  CoreArithmeticNs908 L Ω G e M → ∀ b V, MatrixLinearNs622 b.1 V → (∀ u, GeneralPosition (M (.last _) - D) V u ↔ GeneralPosition (PolynomialRingsNs2010 - PolynomialRingsNs1076) V u) ∧
    (∀ (i : Fin (r + 1)) u, (GeneralPosition (M i.castSucc - D) V u → algebraMap Ω K (m b i i) / u ∈ V) ∧
      (GeneralPosition (PolynomialRingsNs1076 - (M i.castSucc - D)) V u → algebraMap Ω K (m b i i)⁻¹ / u ∈ V)) ∧
    ∀ a, General ν P a ε → (b.1 a = 1 → GeneralPosition PolynomialRingsNs1076 V 1) → ∀ i : Fin r,
      GeneralPosition (M i.castSucc.castSucc - D) V (algebraMap Ω K (m b i.castSucc i.castSucc))

def PolynomialRingsNs1300 : Prop := IsMatrixLinearPropPred96 fun L Ω K _ _ _ _ _ t x r ν P G D PolynomialRingsNs2010 PolynomialRingsNs1076 => ∀ B z, ArtinGaloisStruct472 L t x B → CoreArithmeticNs1444 L t B D PolynomialRingsNs2010 PolynomialRingsNs1076 z →
  ∀ ε e M, ε.det ≠ 0 → IsMatrixEqPred64 ε e → CoreArithmeticNs908 L Ω G e M →
    B PolynomialRingsNs2010 (M (.last _) - D) = B PolynomialRingsNs2010 PolynomialRingsNs2010 ∧ B (convex_measure_eq_lem_120 K t) (M (.last _) - D) = B (convex_measure_eq_lem_120 K t) PolynomialRingsNs2010 ∧
    (∀ i : Fin (r + 1), B PolynomialRingsNs2010 (M i.castSucc - D) = matrix_linear_eq_lem_192 (Ω := Ω) ν ε i * B (convex_measure_eq_lem_120 K t) PolynomialRingsNs2010 ∧
      B (convex_measure_eq_lem_120 K t) (M i.castSucc - D) = 0) ∧
    ∀ a, General ν P a ε → (∀ b : ArtinGaloisDefsNs6 L t, b.1 a = 1 → ∀ V, MatrixLinearNs622 b.1 V → GeneralPosition PolynomialRingsNs1076 V 1) →
      B PolynomialRingsNs2010 PolynomialRingsNs2010 - 2 * z ≤ ∑ i, B (M i - D) (M i - D)

def CoreArithmeticNs2342 : Prop := IsMatrixLinearPropPred96 fun L Ω K _ _ _ _ _ t x r ν P G D PolynomialRingsNs2010 PolynomialRingsNs1076 => ∀ B z, ArtinGaloisStruct472 L t x B → CoreArithmeticNs1444 L t B D PolynomialRingsNs2010 PolynomialRingsNs1076 z →
  (∀ i, 0 ≤ matrix_linear_eq_lem_192 (Ω := Ω) ν (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω) i) →
    B PolynomialRingsNs2010 PolynomialRingsNs2010 ≤ submoduleDef_78 ν (⊤ : Submodule Ω (Fin (r + 1) → Ω)) * B (convex_measure_eq_lem_120 K t) PolynomialRingsNs2010 + 3 * z

def IsMatrixLinearEqPred1726 : Prop := ArtinGaloisNs206 → MatrixLinearNs2880
def IsMatrixLinearEqPred1532 : Prop := ArtinGaloisNs206 → ConvexMeasureNs1732
def IsCoreArithmeticEqPred592 : Prop := ArtinGaloisNs206 → MatrixLinearNs2612
def IsMatrixLinearEqPred1378 : Prop := ArtinGaloisNs206 → MatrixLinearNs2612 → PolynomialRingsLiftNs4
def IsMatrixLinearEqPred1550 : Prop := ArtinGaloisNs206 → MatrixLinearNs2910
def IsMatrixLinearEqPred396 : Prop := ArtinGaloisNs206 → MatrixLinearLocalNs2
def IsMatrixLinearEqPred1418 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → MatrixLinearLocalNs2 → MatrixLinearNs1826
def IsMatrixLinearEqPred734 : Prop := ArtinGaloisNs206 → PolynomialRingsLiftNs4 → MatrixLinearNs2910 → MatrixLinearNs1826 → MatrixLinearTransportNs
def IsMatrixLinearEqPred440 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → ArtinGaloisNs1554
def IsMatrixLinearEqPred1870 : Prop := IsAbelianHeightsExistsPred240
def IsMatrixLinearEqPred1592 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → IsAbelianHeightsExistsPred240 → ArtinGaloisNs1784
def IsMatrixLinearEqPred1820 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → IsAbelianHeightsExistsPred240 → MatrixLinearNs2390
def IsWittSubspaceEqPred886 : Prop := ArtinGaloisNs960
def IsMatrixLinearEqPred870 : Prop := MatrixLinearNs2346
def IsMatrixLinearEqPred794 : Prop := MatrixLinearNs1334.LinIndepProdStruct → ArtinGaloisNs960 → MatrixLinearNs2346 → MatrixLinearNs2732
def IsMatrixLinearEqPred934 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → IsAbelianHeightsExistsPred240 → MatrixLinearMapsNs2
def IsMatrixLinearEqPred714 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → IsAbelianHeightsExistsPred240 → MatrixLinearNs2732 → ArtinGaloisNs2064
def IsMatrixLinearEqPred1882 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → IsAbelianHeightsExistsPred240 → MatrixLinearNs566
def IsMatrixLinearEqPred1296 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → IsAbelianHeightsExistsPred240 → MatrixLinearNs820
def IsMatrixLinearEqPred924 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → IsAbelianHeightsExistsPred240 → MatrixLinearLocalNs2 → ArtinGaloisNs1784 → MatrixLinearNs2390 → MatrixLinearNs820 → PolynomialRingsNs1300
def WittSubspaceNs1142 : Prop := ArtinGaloisNs206 → MatrixLinearStruct228 → IsAbelianHeightsExistsPred240 → IsSubmoduleExistsPred50 → IsSumLePred102 → MatrixLinearLocalNs2 → ArtinGaloisNs1554 → ArtinGaloisNs2064 → MatrixLinearNs566 →
  PolynomialRingsNs1300 → CoreArithmeticNs2342

end Arithmetic2.Parshin.ArtinGaloisNs2
