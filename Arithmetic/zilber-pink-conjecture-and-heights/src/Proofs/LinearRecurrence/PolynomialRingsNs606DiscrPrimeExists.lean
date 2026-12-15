import Proofs.MatrixLinear.EAlgClosureLoc10
import Proofs.ArtinGalois.CoreArithmeticNs1734MatrixLinearNs956
import Proofs.MatrixLinear.CoreArithmeticNs3740PolynomialRingsEq
import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinearNs1490

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs606
open Matrix Complex NumberField Filter Topology
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878 Eqv ConvexMeasureSitesNs CoreArithmeticNs28 CoreArithmeticNs24)
open W (coreArithmeticDef_224 IsMatrixPrimeNormExistsPred4 IsPolynomialRingsNeZeroPred)
open CoreArithmeticNs3740 (ArtinGaloisNs72 polynomial_rings_eq_of_matrix_lem_166)
open E hiding IsDiscrPrimeValExistsPred IsFinrankNcardValLePred CardStruct2 IsAbsExistsPred96 IsArtinGaloisExistsPred26 Ext IsLinearRecurrenceEqPred48 IsMatrixLinearEqPred1140 IsMatrixLinearEqPred1910 IsLinearRecurrenceEqPred110 IsMatrixLinearEqPred332 IsFinrankSubmoduleAbsLePred MatrixLinearNs816 CoreArithmeticNs1250 ArtinGaloisJoinNs CoreArithmeticNs82
open Top (IsMvpolyPolyMvpolyExistsPred18 ArtinGaloisNs1640)
variable (S : WittSubspaceNs1120)

def IsDiscrPrimeValExistsPred : Prop := ∀ D, Top.IsMvpolyPolyMvpolyExistsPred18 D → ∃ c n : ℕ, ∀ y k η, (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η → ∃ r : ℕ, 0 < r ∧
  Real.log r ≤ (Module.finrank ℚ k + η + 2) ^ c ∧ ∀ (N q : ℕ) (O : ValuationSubring ℂ) σ u, 0 < N → q.Prime → ¬ q ∣ r →
    (∀ l : ℕ, l.Prime → l ∣ N → ¬ q ∣ l * Nat.card (GL (Fin n) (ZMod l))) → O.valuation (q : ℂ) < 1 →
    (∀ a ∈ O, IsAlgebraic ℚ a → O.valuation (σ a - a) < 1) → (∀ a ∈ k, σ a = a) → (S.C D).SchemesCurvesNs244 σ y y u → MatrixLinearNs774 N (u N) 1
def IsArtinGaloisExistsPred26 : Prop := ∀ D₁ : PolynomialRingsNs280, IsPolynomialRingsNeZeroPred D₁ → (¬ ∃ g m, Nonempty (MatrixLinearNs642.CombinatoricsGraphNs30 D₁.L D₁.y₀ g m)) →
  ∃ (D : PolynomialRingsNs280) (ι : Matrix (Fin D.n) (Fin D₁.n) ℚ) (X : ℕ), ArtinGaloisNs1640 D (LinearMap.range ι.mulVecLin) ∧ ArtinGaloisNs72 D ∧ IsMatrixPrimeNormExistsPred4 D₁ D ι 1 X
def IsFinrankNcardValLePred : Prop := ∀ D, Top.IsMvpolyPolyMvpolyExistsPred18 D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧
  ∀ p (v : ArtinGaloisNs2550 p) y γ, ArtinGaloisNs1064.LinearRecurrenceNatNs8 v → CoreArithmeticNs1450.CoreArithmeticNs3798 D r₀ y → MatrixLinearNs774 r₀ (γ r₀) 1 → c < p → v.σ ζ = ζ →
  CoreArithmeticNs1450.CoreArithmeticNs3170 (S.C D) v y → (S.C D).SchemesCurvesNs244 v.σ y y γ → ∀ l : ℕ, l.Prime → ∃ (e q : ℕ) (w : ℕ → matrixLinearDef_768 D.n) (δ η : CoreArithmeticNs1920 D.n ℚ),
    0 < e ∧ q ≤ p ^ c ∧ (l ∣ q → l = p) ∧
    D.Hom D η ∧ (∃ x ∈ D.X, coreArithmeticDef_224 η x = x) ∧ (∃ j, CoreArithmeticNs3878 (q * p ^ j) η) ∧ IsIntegral ℤ ((q : ℚ) • η) ∧ δ ∈ Algebra.adjoin ℚ {η} ∧ (minpoly ℚ η).Separable ∧
    (∀ Q : MvPolynomial (Fin D.n × Fin D.n) ℚ, (∀ i : ℕ, MvPolynomial.eval (fun a => (δ ^ i) a.1 a.2) Q = 0) →
      MvPolynomial.eval (fun a => η a.1 a.2) Q = 0) ∧
    ∀ M, ConvexMeasureSitesNs p M → w M ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ (∀ M', ConvexMeasureSitesNs p M' → M ∣ M' → MatrixLinearNs774 M (w M).1 (w M').1) ∧
      Eqv p M (matrixMatrixDef_106 (w M).1 * δ) (matrixMatrixDef_106 (γ M ^ e * (w M).1))
def CardStruct2 : Prop := ∀ D, ArtinGaloisNs72 D → ∃ c : ℕ, ∀ x δ N, D.Hom D δ → CoreArithmeticNs3878 N δ → x ∈ D.X → (∀ y ∈ D.X, coreArithmeticDef_224 δ y = y ↔ y = x) →
  ∃ k, (S.C D).ArtinGaloisNs846 k x ∧ Module.finrank ℚ k ≤ (N + 2) ^ c ∧ (S.C D).PolynomialRingsNs56 k x ((N + 2) ^ c)
def IsAbsExistsPred96 : Prop := ∀ D, ArtinGaloisNs72 D → ∃ c : ℕ, ∀ y k η U t x (B : ℕ), (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η → D.CoreArithmeticNs236 U y →
  D.SchemesCurvesNs30 U B → IsMatrixLinearExistsPred124 D U → x ∈ D.submoduleAbsDef (D.cen U) y → MatrixLinearNs946 D (D.cen U) t x → |t ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℤ *ᵥ t| ≤ B →
  let X : ℝ := (Module.finrank ℚ k + η + B + 2) ^ c
  ∃ k', k ≤ k' ∧ (Module.finrank ℚ k' : ℝ) ≤ X ∧ (S.C D).ArtinGaloisNs846 k' x ∧ (S.C D).PolynomialRingsNs56 k' x X ∧ ∀ σ u u', (∀ a ∈ k', σ a = a) →
    (S.C D).SchemesCurvesNs244 σ y y u → (S.C D).SchemesCurvesNs244 σ x x u' → ∀ N : ℕ, 0 < N → ∀ a, submoduleDef_248 a ∈ U → ∀ i, (N : ℤ) ∣ ((u N - u' N) *ᵥ a) i

def IsSubmodulePrimeCoprimeExistsPred : Prop := ∀ (D : PolynomialRingsNs280) U y (l : ℕ) [Fact l.Prime] (M : ℕ) (Z : IsPolynomialRingsEqPred490 D.n ℚ_[l]), D.CoreArithmeticNs236 U y → 0 < M → M.Coprime l →
  Z ∈ Submodule.span ℚ_[l] ((fun (x : IsPolynomialRingsEqPred490 D.n ℚ) i => (x i : ℚ_[l])) '' (U : Set _)) → IsNilpotent (ad D.L ℚ_[l] Z) → ∀ ε > 0,
    ∃ α ∈ CoreArithmeticNs1252 D l M, (∀ a ∈ D.cen U, α *ᵥ a = a) ∧ U.map α.mulVecLin = U ∧ ArtinGaloisNs2082 ε (core_arithmetic_eq_lem_218 α) (IsNilpotent.exp (ad D.L ℚ_[l] Z))
structure Ext : Prop where
  lie : Lie.IsMatrixLinearExistsPred480 ∧ Lie.IsPolynomialRingsExistsPred364 ∧ Lie.ArtinGaloisStruct8 ∧ Lie.IsSubmoduleExistsPred80 ∧ Lie.CoreArithmeticNs2082 ∧ IsPolynomialRingsIffPred30 ∧ WittSubspaceStruct140
  IsCoreArithmeticExistsPred526 : IsArtinGaloisExistsPred26 ∧ IsFinrankExistsPred122 S ∧ IsMatrixIffPred4 S ∧ Top.IsMatrixExistsPred16
  abs_exists_lem_148 : CoreArithmeticNs1450.IsPrimeExistsPred156 ∧ ArtinGaloisNs1064.IsPrimeExistsPred8 S ∧ CoreArithmeticNs1734.IsConvexMeasureEqPred220 S ∧ CoreArithmeticNs1450.IsMvpolyPolySubmoduleExistsPred24 S ∧ CoreArithmeticNs1450.IsArtinGaloisEqPred1820 S ∧ IsDiscrPrimeValExistsPred S
  w : CoreArithmeticNs3740.IsLogCardExistsPred10 S ∧ CoreArithmeticNs3740.ArtinGaloisStruct224 ∧ CoreArithmeticNs3740.ArtinGaloisNs2080 ∧ CoreArithmeticNs3740.MatrixLinearStruct282
  ar : IsDedekindZetaDiffOnDiffExistsPred ∧ PolynomialRingsMapsNs ∧ IsDiscrFinrankLogExistsPred14 S ∧ IsAbelianHeightsLtPred4 S ∧ IsMatrixLinearExistsPred80 ∧ MvpolyPolyContStruct4 ∧ IsMatrixLinearExistsPred252 ∧ IsSubmodulePrimeCoprimeExistsPred

section
variable {l : ℕ} [Fact l.Prime] {D : PolynomialRingsNs280}
def MatrixLinearNs2860 {n : ℕ} (u : ℕ → CoreArithmeticNs1920 n ℤ) (g : CoreArithmeticNs1920 n ℚ_[l]) : Prop := Tendsto (fun j => (u (l ^ j)).map (Int.cast : ℤ → ℚ_[l])) atTop (𝓝 g)
def MatrixLinearNs1324 {n : ℕ} (L : MatrixMatrixSumStruct n) (g : CoreArithmeticNs1920 n ℚ_[l]) (a : IsPolynomialRingsEqPred490 n ℚ_[l]) : Prop := ∃ m : ℕ, 0 < m ∧
  Tendsto (fun j : ℕ => ((l : ℚ_[l]) ^ j)⁻¹ • (g ^ (m * l ^ j) - 1)) atTop (𝓝 (ad L ℚ_[l] a))
variable (l) in
def sum_eq_lem_6 (C : D.LinearRecurrenceNs6) (k : AlgClosureLoc10) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Submodule ℚ_[l] (IsPolynomialRingsEqPred490 D.n ℚ_[l]) := Submodule.span ℚ_[l]
  {b | ∃ ω ∈ W.IsMvpolyPolyExistsPred54 D, ∃ u g a, CoreArithmeticNs92 C k y u ∧ MatrixLinearNs2860 u g ∧ MatrixLinearNs1324 D.L g a ∧ b = core_arithmetic_eq_lem_218 ω *ᵥ a}
end
def IsPrimeMemPred6 : Prop := ∀ (D : PolynomialRingsNs280) y k U, (S.C D).ArtinGaloisNs846 k y → MatrixLinearNs2246 D U y → ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ U,
  (fun i => (x i : ℚ_[l])) ∈ sum_eq_lem_6 l (S.C D) k y

section
variable (D : PolynomialRingsNs280) (Γ : Subgroup (matrixLinearDef_768 D.n))
def IsLinearRecurrenceMemPred2 (k : ℕ) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) : Prop := f ∈ D.IsNormAbsExistsPred8 ∧
  ∀ γ ∈ Γ, ∀ y ∈ D.X, f (arithmeticAction γ y) = D.detDef_26 (γ.1.map (Int.cast : ℤ → ℂ)) y ^ k * f y
def ConvexMeasureCellNs8 (M : ℕ) : Prop := 0 < M ∧ 3 ∣ M ∧ D.core_arithmetic_eq_of_matrix_lem_476 M ≤ Γ ∧ Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 3
def CoreArithmeticNs2236 (Z : ℕ) (Ξ : Finset (IsPolynomialRingsEqPred490 D.n ℝ)) : Prop := ∀ y ∈ Ξ, y ∈ D.X ∧ ∀ y' ∈ Ξ, ∀ γ ∈ Γ,
  Z * ((arithmeticAction γ y' - y) ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ (arithmeticAction γ y' - y)) < 1 → γ = 1 ∧ y' = y
def MatrixLinearNs1300 (U : MatrixLinearNs1520 D.n) (x : IsPolynomialRingsEqPred490 D.n ℝ) (δ : ℕ) : Prop := D.ArtinGaloisNs1668 U x ∧ D.finrankDef_12 U x < matrixLinearDef_510 D.L D.y₀ ∧
  ∀ (k : ℕ) (f : Fin (δ * (k + 1) ^ D.finrankDef_12 U x + 1) → IsPolynomialRingsEqPred490 D.n ℝ → ℂ), (∀ i, IsLinearRecurrenceMemPred2 D Γ k (f i)) →
    ∃ a : _ → ℂ, a ≠ 0 ∧ ∀ y ∈ D.submoduleAbsDef U x, ∑ i, a i * f i y = 0
def IsSumExistsPred4 (Ξ : Set (IsPolynomialRingsEqPred490 D.n ℝ)) (δ : ℕ) : Prop := ∃ (m : ℕ) (U : Fin m → MatrixLinearNs1520 D.n) (x : Fin m → IsPolynomialRingsEqPred490 D.n ℝ) (d : Fin m → ℕ),
  ∑ i, d i ≤ δ ∧ (∀ i, MatrixLinearNs1300 D Γ (U i) (x i) (d i)) ∧ ∀ y ∈ Ξ, ∃ i, y ∈ abelian_heights_le_lem_94 Γ (D.submoduleAbsDef (U i) (x i))
end

abbrev MatrixLinearNs898 (D₀ D : PolynomialRingsNs280) := Matrix (Fin D.n) (Fin D₀.n) ℚ
section
variable {D₀ D : PolynomialRingsNs280} (Γ : Subgroup (matrixLinearDef_768 D.n)) (M : ℕ) (A : Finset (MatrixLinearNs898 D₀ D))
abbrev MatrixLinearNs556 (D₀ : PolynomialRingsNs280) (M : ℕ) := Submonoid (CoreArithmeticNs1920 D₀.n (ZMod (M ^ 3)))
def MatrixLinearNs1204 (𝒢 : MatrixLinearNs556 D₀ M) : Prop := ∀ γ₀ ∈ D₀.core_arithmetic_eq_of_matrix_lem_476 3, γ₀.1.map (Int.cast : ℤ → ZMod (M ^ 3)) ∈ 𝒢 →
  ∀ α ∈ A, ∃ β ∈ A, ∃ γ ∈ Γ, α * matrixMatrixDef_106 γ₀.1 = matrixMatrixDef_106 γ.1 * β
def IsSubmoduleLogCardExistsPred (n : ℕ) (X : ℝ) : Prop := IsPolynomialRingsNeZeroPred D ∧ D.n ≤ n ∧ ConvexMeasureCellNs8 D Γ M ∧ 2 ≤ X ∧ Real.log M ≤ X ∧ Real.log A.card ≤ X ∧
  ∃ (ι : MatrixLinearNs898 D₀ D) (Y : ℕ), IsMatrixPrimeNormExistsPred4 D₀ D ι Y Y ∧ (Y : ℝ) ≤ X ∧ ∀ α ∈ A, IsMatrixPrimeNormExistsPred4 D₀ D α M Y ∧ (∀ i j, (α i j).den ∣ M) ∧
    (∀ ω ∈ W.IsMvpolyPolyExistsPred54 D₀, ∃ ω' ∈ W.IsMvpolyPolyExistsPred54 D, α * ω = ω' * α ∧ ι * ω = ω' * ι) ∧
    ∀ a, (M : ℚ) • submoduleDef_248 a ∈ Submodule.span ℤ {v | ∃ z x, IsMvpolyPolyExistsPred54 D ⊤ z ∧ v = matrixMatrixDef_106 z *ᵥ α *ᵥ submoduleDef_248 x}
def MatrixLinearNs2362 (𝒢 : MatrixLinearNs556 D₀ M) (k : AlgClosureLoc10) (X : ℝ) (y : IsPolynomialRingsEqPred490 D₀.n ℝ) : Prop := (S.C D₀).ArtinGaloisNs846 k y ∧ (S.C D₀).PolynomialRingsNs56 k y X ∧
  (Module.finrank ℚ k : ℝ) ≤ X ∧ ∀ u, CoreArithmeticNs92 (S.C D₀) k y u → (u (M ^ 3)).map (Int.cast : ℤ → ZMod (M ^ 3)) ∈ 𝒢
def PolynomialRingsNs2190 (p p' E Z R : ℕ) (x : IsPolynomialRingsEqPred490 D₀.n ℝ) : Prop := ∀ g : MatrixLinearNs898 D₀ D → CoreArithmeticNs1920 D₀.n ℚ, (∀ α, ∃ a b, p ^ a ≤ E ∧ p' ^ b ≤ E ∧
  D₀.Hom D₀ (g α) ∧ CoreArithmeticNs3878 (p ^ a * p' ^ b) (g α) ∧ Eqv (p * p') (M ^ 3) (g α) 1) →
    ∃ Ξ : Finset _, R ≤ Ξ.card ∧ CoreArithmeticNs2236 D Γ Z Ξ ∧ ∀ b ∈ Ξ, ∃ α ∈ A, b = coreArithmeticDef_224 (α * g α) x
end
def IsCoprimeAbsExistsPred6 : Prop := ∀ D₀, ArtinGaloisNs72 D₀ → ∀ n, ∃ c : ℕ, ∀ D X Γ M (A : Finset (MatrixLinearNs898 D₀ D)) 𝒢 k x y x' p p' (v : ArtinGaloisNs2550 p) (v' : ArtinGaloisNs2550 p')
  (E Z δ R : ℕ), IsSubmoduleLogCardExistsPred Γ M A n X → MatrixLinearNs1204 Γ M A 𝒢 → MatrixLinearNs2362 S M 𝒢 k X x → MatrixLinearNs2362 S M 𝒢 k X y → MatrixLinearNs2362 S M 𝒢 k X x' → p ≠ p' →
  M.Coprime (p * p') → (E + Z + p + p' : ℝ) ≤ X → CoreArithmeticNs24 (S.C D₀) v E (M ^ 3) x y → CoreArithmeticNs24 (S.C D₀) v' E (M ^ 3) y x' →
  IsSumExistsPred4 D Γ {b | ∃ α ∈ A, b = coreArithmeticDef_224 α x} δ → PolynomialRingsNs2190 Γ M A p p' E Z R x' → (R : ℝ) ≤ δ * X ^ c

def MatrixLinearNs2716 {ι : Type} (x : ι → ℂ) : Prop := ∀ i, IsIntegral ℤ (x i)
section
variable (D : PolynomialRingsNs280)
def coreArithmeticDef_62 (U : MatrixLinearNs1520 D.n) : MatrixLinearNs1520 D.n := Submodule.span ℚ {b | ∃ ω ∈ W.IsMvpolyPolyExistsPred54 D, ∃ a ∈ U, b = ω *ᵥ a}
def prod_eq_of_matrix_sum_lem (U : MatrixLinearNs1520 D.n) (t : IsPolynomialRingsEqPred490 D.n ℤ) : MatrixLinearNs1520 D.n := D.cen U ⊓ LinearMap.ker (ad D.L ℚ (submoduleDef_248 t)).mulVecLin
structure CoreArithmeticNs4008 (y : IsPolynomialRingsEqPred490 D.n ℝ) (U : MatrixLinearNs1520 D.n) (t : IsPolynomialRingsEqPred490 D.n ℤ) (B : ℕ) : Prop where
  IsSumPrimeExistsPred2 : MatrixLinearNs2246 D U y ∧ ∃ N ≤ B, D.SchemesCurvesNs30 (coreArithmeticDef_62 D U) N
  core_arithmetic_eq_lem_13896 : MatrixLinearNs946 D (D.cen U) t y ∧ (∀ i, |t i| ≤ B) ∧ ∀ a ∈ prod_eq_of_matrix_sum_lem D U t, ∀ b, ad D.L ℚ (submoduleDef_248 t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0
def CoreArithmeticNs638 (U : MatrixLinearNs1520 D.n) (e : CoreArithmeticNs1920 D.n ℂ) : Prop := e * e = e ∧ eᵀ * matrix_linear_mem_lem_2370 D.L ℂ = matrix_linear_mem_lem_2370 D.L ℂ * e ∧ Minimal (fun V : Submodule ℂ _ =>
  V ≠ ⊥ ∧ V ≤ core_arithmetic_le_lem (coreArithmeticDef_62 D U) ∧ ∀ a ∈ coreArithmeticDef_62 D U, ∀ b ∈ V, polynomial_rings_eq_of_matrix_lem_166 (ad D.L ℚ a) *ᵥ b ∈ V) (LinearMap.range e.mulVecLin)
structure WittSubspaceNs24 (y : IsPolynomialRingsEqPred490 D.n ℝ) (U : MatrixLinearNs1520 D.n) (t : IsPolynomialRingsEqPred490 D.n ℤ) (E : ℕ) (x : IsPolynomialRingsEqPred490 D.n ℝ) (𝔱 : MatrixLinearNs1520 D.n) (δ : CoreArithmeticNs1920 D.n ℚ) : Prop where
  tor : D.ConvexMeasureNs1540 𝔱 x ∧ D.cen 𝔱 = 𝔱 ∧ ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a
  reg : D.Hom D δ ∧ (∃ N ≤ E, CoreArithmeticNs3878 N δ) ∧ (minpoly ℚ δ).Separable ∧ D.n ≤ (minpoly ℚ δ).natDegree - 1 + Module.finrank ℚ 𝔱
  sub : x ∈ D.submoduleAbsDef (coreArithmeticDef_62 D U) y ∧ 𝔱 ≤ coreArithmeticDef_62 D U ⊔ prod_eq_of_matrix_sum_lem D U t
def IsMvpolyPolyEqZeroPred22 (K : AlgClosureLoc10) (e : CoreArithmeticNs1920 D.n ℂ) (𝔱 : MatrixLinearNs1520 D.n) : Prop := ∀ ν ∈ core_arithmetic_le_lem 𝔱, e *ᵥ ν = ν → ν ≠ 0 →
  (∀ z ∈ spectrum ℂ (ad D.L ℂ ν), ∃ q : ℚ, z = q) → ∀ a ∈ core_arithmetic_le_lem 𝔱,
    e *ᵥ a ∈ Submodule.span ℂ {b | ∃ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) ∧ b = σ ∘ ν}
def CoreArithmeticNs42 {G : Type} [Group G] (ρ : G → ℕ → CoreArithmeticNs1920 D.n ℤ) : Prop := ∀ g, MatrixLinearNs774 3 (ρ g 3) 1 ∧ ∀ N, 0 < N → MatrixLinearNs774 N (ρ 1 N) 1 ∧
  (∀ N', N' ∣ N → MatrixLinearNs774 N' (ρ g N') (ρ g N)) ∧ (∀ h, MatrixLinearNs774 N (ρ (g * h) N) (ρ g N * ρ h N)) ∧
  (∀ a, MatrixLinearNs774 N (ρ g N * ad D.L ℤ a) (ad D.L ℤ (ρ g N *ᵥ a) * ρ g N)) ∧ ∀ z, IsMvpolyPolyExistsPred54 D ⊤ z → MatrixLinearNs774 N (ρ g N * z) (z * ρ g N)
end
def IsMatrixLtPred28 {n : ℕ} (V : MatrixLinearNs1520 n) (u : ℕ → CoreArithmeticNs1920 n ℤ) : Prop := ∀ N : ℕ, 0 < N → ∀ a, submoduleDef_248 a ∈ V → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - a) i
section
variable {D D' : PolynomialRingsNs280} (ψ : Matrix (Fin D'.n) (Fin D.n) ℂ)
structure CoreArithmeticNs6 (U : MatrixLinearNs1520 D.n) (U' : MatrixLinearNs1520 D'.n) (β : MatrixLinearNs898 D D') (e : CoreArithmeticNs1920 D.n ℂ) (e' : CoreArithmeticNs1920 D'.n ℂ) : Prop where
  fac : CoreArithmeticNs638 D U e ∧ CoreArithmeticNs638 D' U' e'
  iso : U.map β.mulVecLin = U' ∧ ∀ a ∈ U, (β *ᵥ a = 0 → a = 0) ∧ ∀ b ∈ U, β *ᵥ ad D.L ℚ a *ᵥ b = ad D'.L ℚ (β *ᵥ a) *ᵥ β *ᵥ b
  psi : ψ * e = ψ ∧ ∀ a ∈ core_arithmetic_le_lem U, ψ *ᵥ a = e' *ᵥ polynomial_rings_eq_of_matrix_lem_166 β *ᵥ a
def MatrixLinearNs1280 (p E : ℕ) (δ : CoreArithmeticNs1920 D.n ℚ) : Prop := ∃ q ≤ E, 0 < q ∧ ∃ j : ℕ, ∀ π ∈ Algebra.adjoin ℂ {polynomial_rings_eq_of_matrix_lem_166 δ}, π * π = π →
  ∀ a, MatrixLinearNs2716 (ψ *ᵥ a) → MatrixLinearNs2716 (((q * p ^ j : ℕ) : ℂ) • ψ *ᵥ π *ᵥ a)
def IsMatrixExistsPred156 (q N : ℕ) : Prop := 0 < N ∧ ∃ j : ℕ, ∀ i, MatrixLinearNs2716 ((((N * q ^ j : ℕ) : ℂ) • ψ) i)
end
def ArtinGaloisStruct382 (Q : ℕ → ∀ {D D' : PolynomialRingsNs280}, Matrix (Fin D'.n) (Fin D.n) ℂ → CoreArithmeticNs1920 D.n ℂ → IsPolynomialRingsEqPred490 D.n ℝ → MatrixLinearNs1520 D.n → IsPolynomialRingsEqPred490 D.n ℤ → ℝ → Prop) : Prop :=
  ∀ D U₀ D' h_step_hyp_51246, ArtinGaloisNs1640 D U₀ → ArtinGaloisNs72 D → ArtinGaloisNs1640 D' h_step_hyp_51246 → ∃ c : ℕ, ∀ y ∈ matrixLinearDef_666 U₀, ∀ y' ∈ matrixLinearDef_666 h_step_hyp_51246, ∀ k η U U' t (B : ℕ) β e e' ψ,
    (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η → (S.C D').ArtinGaloisNs846 k y' → (S.C D').PolynomialRingsNs56 k y' η → CoreArithmeticNs4008 D y U t B → MatrixLinearNs2246 D' U' y' →
    (∃ N ≤ B, D'.SchemesCurvesNs30 (coreArithmeticDef_62 D' U') N) → CoreArithmeticNs6 ψ U U' β e e' → (∀ σ u u', (∀ a ∈ k, σ a = a) → (S.C D).SchemesCurvesNs244 σ y y u →
      (S.C D').SchemesCurvesNs244 σ y' y' u' → MatrixLinearNs806.IsMatrixMatrixExistsPred14 u u' U β β) → Q c ψ e y U t (Module.finrank ℚ k + η + B + 2)
def MatrixLinearNs922 : Prop := ArtinGaloisStruct382 S fun c _ _ ψ _ _ _ _ X => ∃ N, IsMatrixExistsPred156 ψ 1 N ∧ (N : ℝ) ≤ X ^ c
def IsSubmoduleMatrixSumExistsPred : Prop := ∀ f : ℕ, ArtinGaloisStruct382 S fun c D _ ψ e y U t X => ∀ (K : AlgClosureLoc10) [NumberField K] (r : ℕ), Module.finrank ℚ K ≤ f → 0 < r →
  ∃ (p : ℕ) (v : ArtinGaloisNs2550 p) (E : ℕ) (P : Polynomial ℚ), ¬ p ∣ r ∧ (p + E : ℝ) ≤ (X + Real.log |(discr K : ℝ)| + Real.log r) ^ c ∧
    ∀ M, ConvexMeasureSitesNs p M → ∃ x 𝔱 δ, minpoly ℚ δ = P ∧ WittSubspaceNs24 D y U t E x 𝔱 δ ∧ MatrixLinearNs1280 ψ p E δ ∧ IsMvpolyPolyEqZeroPred22 D K e 𝔱 ∧
      CoreArithmeticNs24 (S.C D) v E M x y ∧ CoreArithmeticNs24 (S.C D) v E M y x
def IsPolynomialRingsLePred174 : Prop := ∀ D D' : PolynomialRingsNs280, ArtinGaloisNs72 D → ∃ n : ℕ, ∀ j : ℕ, ∃ c : ℕ, ∀ y y' U U' t (B : ℕ) β e e' ψ (P : Polynomial ℚ),
  CoreArithmeticNs4008 D y U t B → MatrixLinearNs2246 D' U' y' → (∃ N ≤ B, D'.SchemesCurvesNs30 (coreArithmeticDef_62 D' U') N) → CoreArithmeticNs6 ψ U U' β e e' → ∃ (K : AlgClosureLoc10) (_ : NumberField K),
  Module.finrank ℚ K ≤ n ∧ ∀ p (E : ℕ) x 𝔱 δ, p.Prime → minpoly ℚ δ = P → WittSubspaceNs24 D y U t E x 𝔱 δ → MatrixLinearNs1280 ψ p E δ →
    (discr K).natAbs ≤ (B + E + 2) ^ c ∧ ∀ p' x' val_fld_846 δ' N, p'.Prime → p ≠ p' → (p * p').Coprime 3 → WittSubspaceNs24 D y U t E x' val_fld_846 δ' →
    MatrixLinearNs1280 ψ p' E δ' → IsMvpolyPolyEqZeroPred22 D K e val_fld_846 → IsLeast {N | IsMatrixExistsPred156 ψ (p * p') N} N → N ≤ (B + E + p + p' + 2) ^ c ∨
      ∃ (D₁ : PolynomialRingsNs280) (Γ : _) (M : ℕ) (A : Finset (MatrixLinearNs898 D D₁)) (𝒢 : _) (Y d R : ℕ), IsSubmoduleLogCardExistsPred Γ M A n Y ∧ MatrixLinearNs1204 Γ M A 𝒢 ∧
        M.Coprime (p * p') ∧ M ≤ N ^ c ∧
        B + E + p + p' ≤ Y ∧ d * Y ^ j < R ∧ IsSumExistsPred4 D₁ Γ {b | ∃ α ∈ A, b = coreArithmeticDef_224 α x} d ∧ PolynomialRingsNs2190 Γ M A p p' E Y R x' ∧
        ∀ (G : Type) [Group G] ρ ρ', CoreArithmeticNs42 D (G := G) ρ → ((∀ g, IsMatrixLtPred28 𝔱 (ρ g)) ∨ (∀ g, IsMatrixLtPred28 val_fld_846 (ρ g)) ∨ (CoreArithmeticNs42 D' ρ' ∧
          ∀ g, CombinatoricsGraphNs26 (ρ g) U U ∧ IsMatrixLtPred28 (prod_eq_of_matrix_sum_lem D U t) (ρ g) ∧ MatrixLinearNs806.IsMatrixMatrixExistsPred14 (ρ g) (ρ' g) U β β)) →
          ∃ G₁ : Subgroup G, G₁.index ≠ 0 ∧ G₁.index ≤ Y ∧ ∀ g ∈ G₁, (ρ g (M ^ 3)).map (Int.cast : ℤ → ZMod (M ^ 3)) ∈ 𝒢
def ArtinGaloisNs1956 : Prop := ∀ D U₀, ArtinGaloisNs1640 D U₀ → ∃ c : ℕ, ∀ y ∈ matrixLinearDef_666 U₀, ∀ k η U, (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η → MatrixLinearNs2246 D U y →
  ∃ N, D.SchemesCurvesNs30 (coreArithmeticDef_62 D U) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def IsLinearRecurrenceLePred2 : Prop := ∀ (D : PolynomialRingsNs280) U y, MatrixLinearNs2246 D U y → IsMatrixLinearExistsPred124 D (coreArithmeticDef_62 D U) ∧ ∀ e V x 𝔱, CoreArithmeticNs638 D U e → D.ConvexMeasureNs1540 V y → (∀ a ∈ V, ∀ b ∈ coreArithmeticDef_62 D U, ad D.L ℚ a *ᵥ b ∈ coreArithmeticDef_62 D U) →
  x ∈ D.submoduleAbsDef V y → D.ConvexMeasureNs1540 𝔱 x → D.cen 𝔱 = 𝔱 → 𝔱 ≤ V → let H := LinearMap.range e.mulVecLin
  let C := ⨅ a ∈ H, LinearMap.ker (ad D.L ℂ a).mulVecLin
  let w := fun a (z : ℂ) => Module.End.eigenspace (ad D.L ℂ a).mulVecLin z
  4 ≤ Module.finrank ℂ ↥(H ⊓ core_arithmetic_le_lem 𝔱) ∧ ∃ (ε : CoreArithmeticNs1920 D.n ℂ) (σ : ℂ ≃+* ℂ) (μ ν : _), ε * ε = ε ∧ ε * e = e ∧
    ε ∈ Submodule.span ℂ (polynomial_rings_eq_of_matrix_lem_166 '' W.IsMvpolyPolyExistsPred54 D) ∧ (∀ ω ∈ W.IsMvpolyPolyExistsPred54 D, ∃ z : ℂ, ε * polynomial_rings_eq_of_matrix_lem_166 ω = z • ε) ∧ μ = ε *ᵥ (σ ∘ (-I • mvpoly_poly_eq_lem_10 x)) ∧
    (∀ a b c, ε *ᵥ a = a → (∀ s ∈ core_arithmetic_le_lem 𝔱, (∃ z, a ∈ w s z) ∧ ∃ z, b ∈ w s z) → a ∉ core_arithmetic_le_lem 𝔱 → c = ad D.L ℂ a *ᵥ b → c ∉ core_arithmetic_le_lem 𝔱 →
      ad D.L ℂ a *ᵥ c = 0) ∧ ν ∈ core_arithmetic_le_lem 𝔱 ∧ ε *ᵥ ν = ν ∧ ⨆ i : ℤ, w ν i = ⊤ ∧
    Module.finrank ℂ ↥(C ⊓ w μ 1) < Module.finrank ℂ ↥(H ⊓ w μ 1) ∧ ((μ ∈ H ∧ ⨆ i : ℤ, w ν (2 * i) = H ⊔ C) ∨
      ((w ν 0).map ε.mulVecLin = H ⊔ (core_arithmetic_le_lem 𝔱).map ε.mulVecLin ∧ Module.finrank ℂ ((core_arithmetic_le_lem 𝔱).map ε.mulVecLin) ≤ 7))

def IsLinearRecurrenceEqPred48 : Prop := Ext S → IsFinrankNcardValLePred S
def IsLinearRecurrenceEqPred194 : Prop := Ext S → IsLinearRecurrenceLePred2
def IsLinearRecurrenceEqPred110 : Prop := CoreArithmeticNs3740.IsLogCardExistsPred10 S → IsAbsExistsPred96 S
def IsMatrixLinearEqPred1750 : Prop := IsAbsExistsPred96 S → CardStruct2 S
def IsLinearRecurrenceEqPred28 : Prop := Ext S → CardStruct2 S → IsLinearRecurrenceLePred2 → IsPrimeMemPred6 S
def IsMatrixLinearEqPred698 : Prop := Ext S → IsFinrankNcardValLePred S → IsPrimeMemPred6 S → IsLinearRecurrenceLePred2 → ArtinGaloisNs1956 S
def IsLinearRecurrenceEqPred98 : Prop := Ext S → IsFinrankNcardValLePred S → IsPrimeMemPred6 S → IsLinearRecurrenceLePred2 → IsSubmoduleMatrixSumExistsPred S
def IsPolynomialRingsEqPred248 : Prop := Ext S → IsLinearRecurrenceLePred2 → IsPolynomialRingsLePred174
def IsLinearRecurrenceEqPred44 : Prop := Ext S → IsCoprimeAbsExistsPred6 S
def IsLinearRecurrenceEqPred88 : Prop := CardStruct2 S → IsSubmoduleMatrixSumExistsPred S → IsPolynomialRingsLePred174 → IsCoprimeAbsExistsPred6 S → MatrixLinearNs922 S
def IsLinearRecurrenceEqPred16 : Prop := Ext S → IsLinearRecurrenceLePred2 → IsAbsExistsPred96 S → ArtinGaloisNs1956 S → MatrixLinearNs922 S → artinGaloisDef_1054 S
theorem linear_recurrence_prop_lem_26 (x : Ext S) (h1 : IsLinearRecurrenceEqPred48 S) (h2 : IsLinearRecurrenceEqPred194 S) (h3 : IsLinearRecurrenceEqPred110 S) (h4 : IsMatrixLinearEqPred1750 S) (h5 : IsLinearRecurrenceEqPred28 S) (core_arithmetic_eq_lem_23628 : IsMatrixLinearEqPred698 S)
    (h7 : IsLinearRecurrenceEqPred98 S) (h_dvd_hyp_98 : IsPolynomialRingsEqPred248 S) (h_eq_hyp_32 : IsLinearRecurrenceEqPred44 S) (h_step_hyp_48100 : IsLinearRecurrenceEqPred88 S) (h_step_hyp_13094 : IsLinearRecurrenceEqPred16 S) : artinGaloisDef_1054 S :=
  have r := h5 x (h4 (h3 x.w.1)) (h2 x)
  h_step_hyp_13094 x (h2 x) (h3 x.w.1) (core_arithmetic_eq_lem_23628 x (h1 x) r (h2 x)) (h_step_hyp_48100 (h4 (h3 x.w.1)) (h7 x (h1 x) r (h2 x)) (h_dvd_hyp_98 x (h2 x)) (h_eq_hyp_32 x))
end PureShimura.PolynomialRingsNs606
