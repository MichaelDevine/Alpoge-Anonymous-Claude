import Proofs.MatrixLinear.WittSubspaceNs70FieldArtinGaloisFramesPart3

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Arithmetic2.WittSubspaceNs70 IsDedekindDomain
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex)

section Target
variable {F : Type} [Field F] [NumberField F]

def coeffSumDef_4 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (a b : R) : R := eval ![a, b] G

def IsPrimeSpectrumIdealNormIdealLtPred10 (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (a b : 𝓞 F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
      (_ : v.intValuation (coeffSumDef_4 G a b) < max (v.intValuation a) (v.intValuation b) ^ q),
    Real.log (Ideal.absNorm v.asIdeal)) / Module.finrank ℚ F

end Target

abbrev CoreArithmeticNs2806 (r : ℕ) : Type := Fin 9 ⊕ Fin (r ^ 2 + 1)

namespace CoreArithmeticNs2806
variable {r : ℕ}
abbrev coreArithmeticDef_472 : CoreArithmeticNs2806 r := .inl 0
abbrev mvpolyPolyDerivDef : CoreArithmeticNs2806 r := .inl 1
abbrev beta : CoreArithmeticNs2806 r := .inl 2
abbrev matrix_linear_prop_of_matrix_lem : CoreArithmeticNs2806 r := .inl 3
abbrev wittSubspaceDef_140 : CoreArithmeticNs2806 r := .inl 7
abbrev wittSubspaceDef_288 : CoreArithmeticNs2806 r := .inl 8
end CoreArithmeticNs2806

def IsCoeffNatDegTotDegLePred (s l m : ℕ) : ℕ := 2 * MatrixLinearNs1090 m * (l + s)
def wittSubspaceDef_852 (s l m : ℕ) : ℕ := MatrixLinearNs1090 m * (l - (2 * s + 1))
def wittSubspaceDef_568 (r s l m : ℕ) : ℕ := MatrixLinearNs1090 m * ((r - 1) * l - (s + 1) * r)
def wittSubspaceDef_902 (s l m : ℕ) : ℕ := (m + 1) * IsCoeffNatDegTotDegLePred s l m
def wittSubspaceDef_242 (q m : ℕ) : ℕ := 4 * q * (m + 1)
def wittSubspaceDef_772 (q s l m : ℕ) : ℕ := wittSubspaceDef_242 q m * wittSubspaceDef_852 s l m
def absDef_384 (q s l m κ : ℕ) : ℕ := wittSubspaceDef_772 q s l m + κ + 1
def absDef_218 (d q s l m κ : ℕ) : ℕ → ℕ
  | 0 => wittSubspaceDef_852 s l m
  | j + 1 => (8 * d) ^ (j + 1) * absDef_384 q s l m κ
def wittSubspaceDef_260 (q r : ℕ) (τ : CoreArithmeticNs2806 r → ℝ) : ℝ :=
  max (τ CoreArithmeticNs2806.coreArithmeticDef_472) (max (τ CoreArithmeticNs2806.mvpolyPolyDerivDef) ((r * τ CoreArithmeticNs2806.beta + τ CoreArithmeticNs2806.matrix_linear_prop_of_matrix_lem) / q))
def absDef_528 (d q r s l m κ : ℕ) (τ : CoreArithmeticNs2806 r → ℝ) : ℕ → ℝ
  | 0 => d * ((wittSubspaceDef_772 q s l m + IsCoeffNatDegTotDegLePred s l m) * wittSubspaceDef_260 q r τ - wittSubspaceDef_568 r s l m * τ CoreArithmeticNs2806.beta)
  | j + 1 => (d * (wittSubspaceDef_772 q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1),
               (absDef_218 d q s l m κ (i + 1) : ℝ)) *
      wittSubspaceDef_260 q r τ
def IsCardLePred44 (d q r s l m κ : ℕ) : ℕ :=
  100 * d * q * r ^ 4 * (wittSubspaceDef_242 q m + wittSubspaceDef_902 s l m + wittSubspaceDef_772 q s l m + absDef_218 d q s l m κ (d + 1))

section ArtinGaloisNs2698
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

def coreArithmeticDef_2142 (θ : WittVector p K) (e : ℕ) : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) :=
  ![threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 0,
    WittVector.map (C : K →+* CoreArithmeticNs16 K (primeDef_54 3 (m + 1))) θ * threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 0 +
      threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 1 ^ e * threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K 2]

def wittSubmoduleWittDef (θ : WittVector p K) (e : ℕ) (g : ℝ) : Submodule K (CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) :=
  ⨅ I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1)), (IsSubmoduleAbsLePred14 p K m (g - (e + m + 1) * deg_ne_lem p 1 I)).comap
    ((ev K _ (coreArithmeticDef_2142 p K m θ e)).toLinearMap ∘ₗ D p K I)

def IsWittSubmoduleWittLePred2 {q : ℕ} (θ : Fin q → WittVector p K) (r : ℕ) (l T s : ℝ) :
    Submodule K (CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) :=
  IsSubmoduleAbsLePred p _ K 1 (2 * (T * (l + s))) ⊓
    ⨅ (v : Fin q) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r),
        wittSubmoduleWittDef p K m (θ v) e (T * ((e - 1) * l - s * e))

def IsSubmoduleAbsWittExistsPred {q : ℕ} (θ : Fin q → WittVector p K) (r : ℕ) (l T s δ : ℝ) :
    Submodule K (CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) :=
  Submodule.span K {x | ∃ P ∈ IsWittSubmoduleWittLePred2 p K m θ r l T s, ∃ A ∈ IsSubmoduleAbsLePred p _ K 1 δ, x = P * A}

end ArtinGaloisNs2698

def IsWittMvpolyPolyExistsPred10 (q s l m κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p]
      (θ : Fin q → WittVector p K) (r : ℕ),
    Function.Injective (fun v => (θ v).coeff 0) → r < p → κ < p →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      IsPolynomialRingsExistsPred102 p _ K h ∈ IsSubmoduleAbsWittExistsPred p K m θ r l (8 * (m + 1) ^ 2 : ℕ) s δ

def IsPrimeEqPred40 (q s : ℕ) (supp_coeff_eq_lem_2 kf : ℕ → ℕ) : Prop := ∀ l, IsWittMvpolyPolyExistsPred10 q s l (supp_coeff_eq_lem_2 l) (kf l)

end Arithmetic2.WittSubspaceNs82
