module
public import Proofs.WittSubspace.Arithmetic2ArtinGalois
public import Proofs.AbelianHeights.AbcStatementNaturalRadical
public import Proofs.MatrixLinear.WittSubspaceNs1048ArtinGaloisNePart2
public import Proofs.PolynomialRings.PolynomialRingsNs1436SubmoduleIffPart2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceNs70
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex)

abbrev ArtinGaloisFramesNs (r : ℕ) : Type := Fin 11 ⊕ Fin 3 ⊕ Fin 3 × Fin (r ^ 2 + 1)
namespace ArtinGaloisFramesNs
variable {r : ℕ}
abbrev polynomial_rings_exists_lem_10 : ArtinGaloisFramesNs r := .inl 0
abbrev artinGaloisDef_44 : ArtinGaloisFramesNs r := .inl 1
abbrev absDef_20 : ArtinGaloisFramesNs r := .inl 2
abbrev matrix_linear_eq_lem_4104 : ArtinGaloisFramesNs r := .inl 3
abbrev a : ArtinGaloisFramesNs r := .inl 4
abbrev b : ArtinGaloisFramesNs r := .inl 5
abbrev c : ArtinGaloisFramesNs r := .inl 6
abbrev m : ArtinGaloisFramesNs r := .inl 7
abbrev s : ArtinGaloisFramesNs r := .inl 8
abbrev t : ArtinGaloisFramesNs r := .inl 9
abbrev IsSuppAbsLePred : ArtinGaloisFramesNs r := .inl 10
abbrev q (i : Fin 3) : ArtinGaloisFramesNs r := .inr (.inl i)
abbrev u (v : Fin 3) (j : Fin (r ^ 2 + 1)) : ArtinGaloisFramesNs r := .inr (.inr (v, j))
end ArtinGaloisFramesNs

def tensorPower (r : ℕ) (v : Fin 3) : MvPolynomial (ArtinGaloisFramesNs r) ℤ := ∏ j, X (ArtinGaloisFramesNs.u v j) ^ ex r j
def wittSubspaceDef_534 (r : ℕ) : MvPolynomial (ArtinGaloisFramesNs r) ℤ := ∏ v, ∏ j, X (ArtinGaloisFramesNs.u v j) ^ (ex r j - 1)
def rel (r : ℕ) : Fin 7 → MvPolynomial (ArtinGaloisFramesNs r) ℤ :=
  ![X ArtinGaloisFramesNs.absDef_20 - tensorPower r 0 * (tensorPower r 2 * X (ArtinGaloisFramesNs.q 1) + X ArtinGaloisFramesNs.artinGaloisDef_44 ^ r * tensorPower r 1 * X (ArtinGaloisFramesNs.q 2)),
    X ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 - tensorPower r 1 * (tensorPower r 2 * X (ArtinGaloisFramesNs.q 0) - X ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 ^ r * tensorPower r 0 * X (ArtinGaloisFramesNs.q 2)),
    X ArtinGaloisFramesNs.a - X ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 ^ r * X ArtinGaloisFramesNs.absDef_20,
    X ArtinGaloisFramesNs.b - X ArtinGaloisFramesNs.artinGaloisDef_44 ^ r * X ArtinGaloisFramesNs.matrix_linear_eq_lem_4104,
    X ArtinGaloisFramesNs.c - (X ArtinGaloisFramesNs.a + X ArtinGaloisFramesNs.b),
    X ArtinGaloisFramesNs.m - (X ArtinGaloisFramesNs.s * X ArtinGaloisFramesNs.b + X ArtinGaloisFramesNs.t * X ArtinGaloisFramesNs.a),
    X ArtinGaloisFramesNs.IsSuppAbsLePred - wittSubspaceDef_534 r]
def norm_lt_of_prime_lem (r : ℕ) : ℕ → ArtinGaloisFramesNs r
  | 0 => ArtinGaloisFramesNs.IsSuppAbsLePred
  | _ + 1 => ArtinGaloisFramesNs.c

def MatrixLinearNs1090 (m : ℕ) : ℕ := 8 * (m + 1) ^ 2
def SchemesCurvesNs400 (d κ j : ℕ) : ℕ := (8 * d) ^ j * (κ + 1)
def absSumAbsDef (d s l m κ : ℕ) : ℕ → ℕ
  | 0 => MatrixLinearNs1090 m * (l - (2 * s + 1))
  | j + 1 => SchemesCurvesNs400 d κ (j + 1)
def artinGaloisDef_1432 (d r s l m κ : ℕ) (τ : ArtinGaloisFramesNs r → ℝ) : ℕ → ℝ
  | 0 => d * MatrixLinearNs1090 m * ((τ ArtinGaloisFramesNs.absDef_20 + τ ArtinGaloisFramesNs.matrix_linear_eq_lem_4104) * (l + s) + (τ ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 + τ ArtinGaloisFramesNs.artinGaloisDef_44) * (l + 2 * s * r))
  | j + 1 => d * κ * max (τ ArtinGaloisFramesNs.a) (max (τ ArtinGaloisFramesNs.b) (τ ArtinGaloisFramesNs.c)) +
      ((d - 1) * τ ArtinGaloisFramesNs.c + τ ArtinGaloisFramesNs.m) * ∑ i ∈ Finset.range (j + 1), (SchemesCurvesNs400 d κ (i + 1) : ℝ)
def polynomial_rings_eq_lem_3802 (d r s l m κ : ℕ) : ℕ := 100 * d * r ^ 4 * (MatrixLinearNs1090 m * (l + s + 1) + SchemesCurvesNs400 d κ (d + 1))

def IsArtinGaloisPropPred28 (s l m κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r : ℕ), r < p → κ < p →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      IsPolynomialRingsExistsPred102 p _ K h ∈ IsSubmoduleAbsIffPred14 p K m r l (8 * (m + 1) ^ 2 : ℕ) s δ

def submodulePrimeDef_8 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m k : ℕ) (τ : ArtinGaloisFramesNs r → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule K (CoreArithmeticNs16 K fun _ : ArtinGaloisFramesNs r × Fin d => m + 1) :=
  null (κ := Fin 7 × Fin d) (φ := Unit) p K (m + 1) k
    (fun x => aeval (fun y => threeSiteGhzOrWittVar p (fun _ : ArtinGaloisFramesNs r × Fin d => m + 1) K (y, x.2)) (rel r x.1)) (fun x => τ x.1) γ
    fun j _ => (∏ i, IsPolynomialRingsExistsPred102 p _ K (X (norm_lt_of_prime_lem r j, i))) ^ g j

def MvpolyPolyPrimeStruct16 : Prop :=
  ∀ s l m κ d r k : ℕ, IsArtinGaloisPropPred28 s l m κ → 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → polynomial_rings_eq_lem_3802 d r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ τ : ArtinGaloisFramesNs r → ℝ, (∀ x, 0 ≤ τ x) → ∃ e e' : Fin d → ℕ,
      IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (∏ i, X (ArtinGaloisFramesNs.c, i) ^ e i * X (ArtinGaloisFramesNs.m, i) ^ e' i) ∈
        submodulePrimeDef_8 p (MatrixLinearNs370.AlgClosureLoc6 p) d r m k τ (artinGaloisDef_1432 d r s l m κ τ) (absSumAbsDef d s l m κ) (d + 1)

section Field
variable {F : Type} [Field F] [NumberField F]
def logHeightFinrankDef_2 (x : 𝓞 F) : ℝ := Real.log (max 1 (house (x : F)))
def discrLogAbsDef_6 (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log |(discr F : ℝ)|

structure MatrixLinearNs1232 (d r : ℕ) (δ h o : ℝ) (z : ArtinGaloisFramesNs r → 𝓞 F) : Prop where
  rel : ∀ i, aeval z (rel r i) = 0
  ne : z ArtinGaloisFramesNs.c ≠ 0 ∧ z ArtinGaloisFramesNs.m ≠ 0
  all : ∀ x, logHeightFinrankDef_2 (z x) ≤ 10 * d * h
  matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ x ∈ ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, ArtinGaloisFramesNs.a, ArtinGaloisFramesNs.b, ArtinGaloisFramesNs.c} : Set (ArtinGaloisFramesNs r)), logHeightFinrankDef_2 (z x) ≤ h + o
  unit : logHeightFinrankDef_2 (z ArtinGaloisFramesNs.polynomial_rings_exists_lem_10) ≤ h / r + o ∧ logHeightFinrankDef_2 (z ArtinGaloisFramesNs.artinGaloisDef_44) ≤ h / r + o
  small : logHeightFinrankDef_2 (z ArtinGaloisFramesNs.m) ≤ o
  core_arithmetic_le_lem_4224 : d * (h - o) ≤ artinGaloisDef (Algebra.norm ℤ (z ArtinGaloisFramesNs.c))
  lo : d * (logHeightFinrankDef_2 (z ArtinGaloisFramesNs.absDef_20) + logHeightFinrankDef_2 (z ArtinGaloisFramesNs.matrix_linear_eq_lem_4104) + h * (δ - 6 / r) - o) ≤ artinGaloisDef (Algebra.norm ℤ (z ArtinGaloisFramesNs.IsSuppAbsLePred))
  hi : artinGaloisDef (Algebra.norm ℤ (z ArtinGaloisFramesNs.IsSuppAbsLePred)) ≤ 10 * d * h
end Field

def IsFinrankLePred54 (cF : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d r : ℕ), Module.finrank ℚ F = d → 2 ≤ r →
    ∀ (δ : ℝ) (x : F), 0 < δ → δ ≤ 1 → x ≠ 0 → x ≠ 1 → AbcStatement.logarithmicRadical x ≤ (1 - δ) * AbcStatement.ht x →
      cF d r * discrLogAbsDef_6 F ≤ AbcStatement.ht x →
      ∃ (h : ℝ) (z : ArtinGaloisFramesNs r → 𝓞 F), AbcStatement.ht x ≤ h ∧ MatrixLinearNs1232 d r (δ / 2 ^ (d + 2)) h (cF d r * discrLogAbsDef_6 F) z

def matrixLinearDef_1332 (d t : ℕ) : ℕ := 22 * (t + 2) * 2 ^ (d + 2)
def idealNormIdealDiscrDef_2 (s d t : ℕ) : ℕ := 40 * (s + 1) * (t + 2) * 2 ^ (d + 2)
def coreArithmeticDef_1432 (cF : ℕ → ℕ → ℕ) (d t J₀ Q : ℕ) : ℕ := matrixLinearDef_1332 d t * cF d (matrixLinearDef_1332 d t) + J₀ + Q + 1

def ArtinGaloisNs760 : Prop :=
  ∀ (cF : ℕ → ℕ → ℕ), IsFinrankLePred54 cF → MvpolyPolyPrimeStruct16 → ∀ s m κ d t J₀ Q : ℕ, 1 ≤ d → IsArtinGaloisPropPred28 s (idealNormIdealDiscrDef_2 s d t) m κ →
    MvpolyPolyDiscrStruct4 d (ArtinGaloisFramesNs (matrixLinearDef_1332 d t)) (Fin 7) (m + 1) (d + 1) (polynomial_rings_eq_lem_3802 d (matrixLinearDef_1332 d t) s (idealNormIdealDiscrDef_2 s d t) m κ) J₀ Q →
    AbcStatement.ArtinGaloisNs1958 d (1 / (t + 1)) (coreArithmeticDef_1432 cF d t J₀ Q)

end Arithmetic2.WittSubspaceNs70
