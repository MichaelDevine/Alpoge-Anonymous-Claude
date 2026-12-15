module
public import Proofs.MatrixLinear.WittSubspaceNs70FieldArtinGaloisFrames

@[expose] public section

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

def MvpolyPolyFinrankStruct38 (d q : ℕ) (δ A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ G : MvPolynomial (Fin 2) (𝓞 F), G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) →
    ∀ B : ℝ, (∀ i, logHeightFinrankDef_2 (G.coeff i) ≤ B) → ∀ a b : 𝓞 F, b ≠ 0 → coeffSumDef_4 G a b ≠ 0 →
      A * (discrLogAbsDef_6 F + B) ≤ AbcStatement.ht ((a : F) / b) →
      ((q : ℝ) - 2 - δ) * AbcStatement.ht ((a : F) / b) ≤ IsPrimeSpectrumIdealNormIdealLtPred10 q G a b

abbrev CoreArithmeticNs2806 (r : ℕ) : Type := Fin 9 ⊕ Fin (r ^ 2 + 1)

namespace CoreArithmeticNs2806
variable {r : ℕ}
abbrev coreArithmeticDef_472 : CoreArithmeticNs2806 r := .inl 0
abbrev mvpolyPolyDerivDef : CoreArithmeticNs2806 r := .inl 1
abbrev beta : CoreArithmeticNs2806 r := .inl 2
abbrev matrix_linear_prop_of_matrix_lem : CoreArithmeticNs2806 r := .inl 3
abbrev zeta : CoreArithmeticNs2806 r := .inl 4
abbrev IsCombinatoricsGraphLtPred14 : CoreArithmeticNs2806 r := .inl 5
abbrev lead : CoreArithmeticNs2806 r := .inl 6
abbrev wittSubspaceDef_140 : CoreArithmeticNs2806 r := .inl 7
abbrev wittSubspaceDef_288 : CoreArithmeticNs2806 r := .inl 8
abbrev poly_tot_deg_mem_of_mvpoly_lem (j : Fin (r ^ 2 + 1)) : CoreArithmeticNs2806 r := .inr j
end CoreArithmeticNs2806

section Relations
variable (R : Type) [CommRing R] (r : ℕ)

def mvpolyPolyDef_66 (G : MvPolynomial (Fin 2) R) : MvPolynomial (CoreArithmeticNs2806 r) R := aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] G

def mvpolyPolyProdDef_48 : MvPolynomial (CoreArithmeticNs2806 r) R := ∏ j, X (CoreArithmeticNs2806.poly_tot_deg_mem_of_mvpoly_lem j) ^ ex r j

def mvpolyPolyProdDef_18 : MvPolynomial (CoreArithmeticNs2806 r) R := ∏ j, X (CoreArithmeticNs2806.poly_tot_deg_mem_of_mvpoly_lem j) ^ (ex r j - 1)

def mvpolyPolyAbsDef_2 (K' : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R) : Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) R :=
  ![C s₀ ^ r * mvpolyPolyDef_66 R r G - X CoreArithmeticNs2806.beta ^ r * X CoreArithmeticNs2806.matrix_linear_prop_of_matrix_lem,
    C n₀ * mvpolyPolyDef_66 R r G - mvpolyPolyProdDef_48 R r * X CoreArithmeticNs2806.IsCombinatoricsGraphLtPred14,
    X CoreArithmeticNs2806.zeta * X CoreArithmeticNs2806.beta - C s₀,
    X CoreArithmeticNs2806.lead - X CoreArithmeticNs2806.coreArithmeticDef_472 ^ K' * mvpolyPolyProdDef_18 R r,
    X CoreArithmeticNs2806.wittSubspaceDef_140 * X CoreArithmeticNs2806.coreArithmeticDef_472 + X CoreArithmeticNs2806.wittSubspaceDef_288 * X CoreArithmeticNs2806.mvpolyPolyDerivDef - C M]

end Relations

def norm_iff_lem (r : ℕ) : ℕ → CoreArithmeticNs2806 r
  | 0 => CoreArithmeticNs2806.lead
  | _ + 1 => CoreArithmeticNs2806.coreArithmeticDef_472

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
  | j + 1 => (d * (wittSubspaceDef_772 q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1), (absDef_218 d q s l m κ (i + 1) : ℝ)) *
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

def IsWittSubmoduleWittLePred2 {q : ℕ} (θ : Fin q → WittVector p K) (r : ℕ) (l T s : ℝ) : Submodule K (CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) :=
  IsSubmoduleAbsLePred p _ K 1 (2 * (T * (l + s))) ⊓
    ⨅ (v : Fin q) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r), wittSubmoduleWittDef p K m (θ v) e (T * ((e - 1) * l - s * e))

def IsSubmoduleAbsWittExistsPred {q : ℕ} (θ : Fin q → WittVector p K) (r : ℕ) (l T s δ : ℝ) : Submodule K (CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) :=
  Submodule.span K {x | ∃ P ∈ IsWittSubmoduleWittLePred2 p K m θ r l T s, ∃ A ∈ IsSubmoduleAbsLePred p _ K 1 δ, x = P * A}

end ArtinGaloisNs2698

def IsWittMvpolyPolyExistsPred10 (q s l m κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (θ : Fin q → WittVector p K) (r : ℕ),
    Function.Injective (fun v => (θ v).coeff 0) → r < p → κ < p →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      IsPolynomialRingsExistsPred102 p _ K h ∈ IsSubmoduleAbsWittExistsPred p K m θ r l (8 * (m + 1) ^ 2 : ℕ) s δ

def IsPrimeEqPred40 (q s : ℕ) (supp_coeff_eq_lem_2 kf : ℕ → ℕ) : Prop := ∀ l, IsWittMvpolyPolyExistsPred10 q s l (supp_coeff_eq_lem_2 l) (kf l)

section WittSubspaceNs1034
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

abbrev wittSubspaceDef_56 : CoreArithmeticNs2806 r × Fin d → ℕ := fun _ => m + 1

def wittMvpolyDef_12 (ρ : Fin d → Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K)) :
    ArtinGaloisNs1088 p (Fin 5 × Fin d) (CoreArithmeticNs16 K (wittSubspaceDef_56 d r m)) :=
  fun x => eval₂ (WittVector.map (C : K →+* CoreArithmeticNs16 K (wittSubspaceDef_56 d r m))) (fun y => threeSiteGhzOrWittVar p (wittSubspaceDef_56 d r m) K (y, x.2)) (ρ x.2 x.1)

def submoduleWittMvpolyDef_10 (k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K)) (τ : CoreArithmeticNs2806 r → ℝ)
    (γ : ℕ → ℝ) (g : ℕ → ℕ) : ℕ → Submodule K (CoreArithmeticNs16 K (wittSubspaceDef_56 d r m)) :=
  null (κ := Fin 5 × Fin d) (φ := Unit) p K (m + 1) k (wittMvpolyDef_12 p K d r m ρ) (fun x => τ x.1) γ
    fun j _ => (∏ i, IsPolynomialRingsExistsPred102 p (wittSubspaceDef_56 d r m) K (X (norm_iff_lem r j, i))) ^ g j

end WittSubspaceNs1034

structure SchemesCurvesNs564 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d q : ℕ) where
  lead : Fin d → WittVector p K
  root : Fin d → Fin q → WittVector p K
  witt_fld_2 : Fin d → Fin 3 → WittVector p K
  matrix_eq_lem_2896 : ∀ i, IsUnit (lead i)
  inj_coeff_eq_fld : ∀ i, Function.Injective fun v => (root i v).coeff 0
  poly_coeff_val_iff_lem : ∀ i c, IsUnit (witt_fld_2 i c)

def SchemesCurvesNs564.sum_eq_lem_32 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d q : ℕ} (L : SchemesCurvesNs564 p K d q) (i : Fin d) :
    MvPolynomial (Fin 2) (WittVector p K) :=
  C (L.lead i) * ∏ v, (X 1 - C (L.root i v) * X 0)

def SchemesCurvesNs564.primePrimeDef {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d q : ℕ} (L : SchemesCurvesNs564 p K d q) (r K' : ℕ)
    (i : Fin d) : Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K) :=
  mvpolyPolyAbsDef_2 (WittVector p K) r K' (L.sum_eq_lem_32 i) (L.witt_fld_2 i 0) (L.witt_fld_2 i 1) (L.witt_fld_2 i 2)

end Arithmetic2.WittSubspaceNs82
