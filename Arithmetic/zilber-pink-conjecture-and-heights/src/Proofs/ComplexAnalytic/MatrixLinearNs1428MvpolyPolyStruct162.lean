import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1428TensorLiouvilleNs46
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearEqPart5
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {g r : ℕ} {d e : Type} [Fintype d] [Fintype e]
structure MvpolyPolyStruct162 (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 (g + r) d e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + r))) : Prop where
  polynomial_rings_iff_lem_290 : AnalyticMvpolyPolyStruct h S Γ
  conn : IsConnected S
  prop_fld_1120 : ∀ γ ∈ Γ, MatrixLinearNs1276 γ
  mem : ∀ p ∈ S, sym p.2.1 ∈ absDef_574 g r
  submodule_mem_lem_284 : ∀ β, Lift h S β → ∃ C : ℝ, ∀ u ∈ MatrixLinearNs4, ∀ i j, |(matrixLinearDef_1370 (sym (β u).2.1) i j).im| ≤ C * (1 + u.im)
def IsMvpolyPolyEqPred114 {h : MvPolynomial d ℂ} {S : Set (WittSubspaceNs134 (g + r) d e)} {Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + r))} (X : MvpolyPolyStruct104 h S Γ g r) : Prop :=
  (∀ x, X.pr x = mvpolyPolySuppDef_10 (tau_2 (sym x)) ∧ X.v x = polynomial_rings_eq_lem_2610 (sym x) ∧ X.s₁ x = (matrixLinearDef_1370 (sym x)).map re ∧ X.s₂ x = (matrixLinearDef_1370 (sym x)).map im) ∧
  ∀ γ : Γ, (X.π γ).1 = artin_galois_mem_lem_1100 γ.1.1 ∧ combinatoricsGraphDef_32 γ.1.1 = combinatorics_graph_eq_lem_20 (complexAnalyticDef_30 ℚ (X.π γ)) (X.b γ) (X.c γ)
def IsSumExistsPred34 (Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + r))) (A : AbelianHeightsNs14 (g + r) ℚ) : Prop := ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → IsMultiplicativeSpectrumPoint (g + r)),
  (∀ i, γ i ∈ Γ) ∧ ∀ Y, IsTensorLiouvilleExistsPred10 Y → A * Y - Y * A = ∑ i, c i • (combinatoricsGraphDef_32 (γ i).1 * Y * combinatoricsGraphDef_32 (γ i)⁻¹.1 - Y)
structure SubmoduleStruct64 (B : Set (ArtinGaloisNs1088 (g + r))) (Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + r))) (𝔩 : Lie (g + r)) (𝔫 : Lie g) : Prop where
  matrix_linear_prop_lem_2132 : ∀ T ∈ B, OptimalSubvarieties.ArtinGaloisNs1668 𝔩 T ∧ B ⊆ OptimalSubvarieties.submoduleAbsDef 𝔩 T ∧ CoreArithmeticNs236 𝔫 (tau_2 T) ∧ ∀ T' ∈ B, tau_2 T' ∈ MatrixLinearNs2372.submoduleAbsDef 𝔫 (tau_2 T)
  span : ∀ A ∈ 𝔩, IsSumExistsPred34 Γ A
  shape : ∃ (v₀ : MatrixLinearNs2262 g r ℚ) (s₀ : MatrixLinearNs1734 r ℚ) (B₁ : Submodule ℚ (MatrixLinearNs2262 g r ℚ)) (L : Sub r), s₀.IsSymm ∧ CoreArithmeticNs1322 𝔫 B₁ L ∧
    CoreArithmeticNs3204 (combinatorics_graph_eq_lem_20 1 v₀ s₀) (mk false 𝔫 B₁ L) 𝔩
  abs_eq_lem_542 : ∀ a ∈ 𝔫, a ∈ matrix_linear_exists_lem_284 (𝔫 : Set (AbelianHeightsNs14 g ℚ))
  schemes_curves_eq_lem_248 : ∀ γ ∈ Γ, MatrixLinearNs1276 γ ∧ (∀ T ∈ B, arithmeticAction γ.1 T ∈ B) ∧ CoreArithmeticNs3204 (combinatoricsGraphDef_32 (artin_galois_mem_lem_1100 γ.1)) 𝔫 𝔫
  least : ∀ 𝔪 : Lie g, (∀ T ∈ B, ∀ T' ∈ B, artinGaloisDef_132 (tau_2 T') - artinGaloisDef_132 (tau_2 T) ∈ matrixLinearDef_666 𝔪) → 𝔫 ≤ 𝔪
def PolynomialRingsPointsNs {G : ℕ} (Γ : Subgroup (IsMultiplicativeSpectrumPoint G)) (𝒵 : Set (AbelianHeightsNs14 G ℂ × ℂ)) : Prop :=
  ∀ (k : ℕ) (Φ : MvPolynomial (PolynomialRingsNs1822 G × PolynomialRingsNs1822 G) ℂ), Φ.IsHomogeneous (2 * k) →
    (∀ z ∈ 𝒵, ∀ γ ∈ Γ, MvPolynomial.eval (fun x => (z.1 * complexAnalyticDef_30 ℂ γ) x.1 x.2) Φ = MvPolynomial.eval (fun x => z.1 x.1 x.2) Φ) →
    ∀ z ∈ 𝒵, MvPolynomial.eval (fun x => z.1 x.1 x.2) Φ =
      z.2 ^ (2 * k) * MvPolynomial.eval (fun x => (1 : AbelianHeightsNs14 G ℂ) x.1 x.2) Φ
def LinearRecurrenceNs12 {n : Type} (c : (d → ℂ) → Matrix n n ℂ) (a : d → ℂ) : Prop := ∀ ψ : (d → ℂ) → ℂ, AnalyticAt ℂ ψ a →
  (∃ D ∈ 𝓝 a, IsMatrixLinearEqPred582 D ψ) → (∀ᶠ w in 𝓝 a, ∀ z, convexMeasureDef_96 ℂ c w z = 0 → fderiv ℂ ψ w z = 0) → ∀ᶠ w in 𝓝 a, ψ w = ψ a
def SchemesCurvesNs450 (γ : AbelianHeightsNs14 g ℂ) (𝔫 : Lie g) : Prop := (∀ z : AbelianHeightsNs14 g ℚ, (∀ a ∈ 𝔫, z * a = a * z) → γ * OptimalSubvarieties.toC z = OptimalSubvarieties.toC z * γ) ∧
  ∀ a ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫, γ * a * γ⁻¹ ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫
def IsComplexAnalyticMemPred18 (𝔫 : Lie g) (c : AbelianHeightsNs14 (g + r) ℂ) : Prop := c ∈ symplecticGroup (Fin (g + r)) ℂ ∧
  (∀ j, c *ᵥ low ℂ g j = low ℂ g j ∨ c *ᵥ low ℂ g j = -low ℂ g j) ∧ SchemesCurvesNs450 (artin_galois_mem_lem_1100 c) 𝔫
def CoreArithmeticNs3786 (𝔫 : Lie g) (A : AbelianHeightsNs14 (g + r) ℂ) : Prop := ∃ a v S, PolynomialRingsNs660 a ∧ S.IsSymm ∧ A = linearRecurrenceDef 0 a v S ∧
  (∀ z : AbelianHeightsNs14 g ℚ, (∀ b ∈ 𝔫, z * b = b * z) → a * OptimalSubvarieties.toC z = OptimalSubvarieties.toC z * a) ∧ ∀ b ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫, a * b - b * a ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫
end

def IsComplexAnalyticMemPred4 : Prop := ∀ (g r : ℕ) (x : complexAnalyticDef_90 (g + r)), sym x ∈ absDef_574 g r → AnalyticAt ℂ (fun y => mvpolyPolySuppDef_10 (tau_2 (sym y))) x ∧
  IsAnalyticMatrixMatrixEqPred ℝ (fun y => polynomial_rings_eq_lem_2610 (sym y)) {x} ∧ IsAnalyticMatrixMatrixEqPred ℝ (fun y => (matrixLinearDef_1370 (sym y)).map re) {x} ∧ IsAnalyticMatrixMatrixEqPred ℝ (fun y => (matrixLinearDef_1370 (sym y)).map im) {x} ∧
  ∀ z, convexMeasureDef_96 ℝ (fun y => polynomial_rings_eq_lem_2610 (sym y)) x (I • z) = -(artinGaloisDef_132 (tau_2 (sym x)) * convexMeasureDef_96 ℝ (fun y => polynomial_rings_eq_lem_2610 (sym y)) x z) ∧
    convexMeasureDef_96 ℝ (fun y => (matrixLinearDef_1370 (sym y)).map im) x (I • z) = convexMeasureDef_96 ℝ (fun y => (matrixLinearDef_1370 (sym y)).map re) x z -
      (2 : ℝ)⁻¹ • matrixLinearDef_962 (polynomial_rings_eq_lem_2610 (sym x)) (convexMeasureDef_96 ℝ (fun y => polynomial_rings_eq_lem_2610 (sym y)) x z)
def IsComplexAnalyticEqPred168 : Prop := PolynomialRingsNs994 → PolynomialRingsNs2000 → IsComplexAnalyticMemPred4
def IsComplexAnalyticLePred8 : Prop := ∀ (g r : ℕ), ∀ T ∈ absDef_314 (g + r),
  mvpolyPolyDef_1412 (matrixMatrixDef_250 (tau_2 T)) (polynomial_rings_eq_lem_2610 T) (polynomial_rings_eq_lem_2610 T) ≤ -((artinGaloisDef_132 T).toBlocks₁₂).trace
def IsMvpolyPolyExistsPred188 : Prop := ∀ (g r : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 (g + r) d e)) Γ,
  MvpolyPolyStruct162 h S Γ → ∃ X : MvpolyPolyStruct104 h S Γ g r, IsMvpolyPolyEqPred114 X
def IsComplexAnalyticEqPred84 : Prop := ArtinGaloisNs94 → IsMatrixLinearIffPred122 → IsMatrixLinearIffPred138 → IsComplexAnalyticEqPred162 → IsAnalyticNormAbsExistsPred2 → IsComplexAnalyticMemPred4 → IsComplexAnalyticLePred8 → IsMvpolyPolyExistsPred188
def IsMvpolyPolyExistsPred42 : Prop := ∀ (g r : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 (g + r) d e)) Γ,
  MvpolyPolyStruct162 h S Γ → ∃ 𝔩 𝔫, SubmoduleStruct64 ((fun p => sym p.2.1) '' S) Γ 𝔩 𝔫
def IsComplexAnalyticEqPred230 : Prop := ArtinGaloisNs94 → PolynomialRingsNs2336 → IsMatrixLinearIffPred110 → IsMatrixLinearIffPred122 → IsMatrixLinearIffPred138 → IsDetIffPred6 → IsMatrixLinearMemPred62 → IsMatrixLinearIffPred74 → IsComplexAnalyticEqPred162 → IsMatrixLinearNeZeroPred52 → IsMvpolyPolyLePred62 → IsSubmoduleIffPred6 → IsMvpolyPolyMemPred12 → IsMvpolyPolyExistsPred188 → CoreArithmeticNs1616 → CoreArithmeticNs3740 →
  IsSubmoduleAbsProdEventuallyPred → IsMvpolyPolyExistsPred42
def IsComplexAnalyticLePred2 : Prop := ∀ (g r : ℕ) (B : Set (ArtinGaloisNs1088 (g + r))) Γ 𝔩 𝔫, SubmoduleStruct64 B Γ 𝔩 𝔫 → ∀ T ∈ B, ∀ h_step_hyp_27536, B ⊆ OptimalSubvarieties.submoduleAbsDef h_step_hyp_27536 T → 𝔩 ≤ h_step_hyp_27536
def IsComplexAnalyticEqPred136 : Prop := ArtinGaloisNs94 → ArtinGaloisNs1838 → PolynomialRingsNs2336 → IsMatrixLinearIffPred110 → IsMatrixLinearIffPred122 → IsDetIffPred6 → IsMatrixLinearMemPred62 → IsMatrixLinearIffPred74 → IsComplexAnalyticLePred2
def IsMvpolyPolyAnalyticEventuallyPred : Prop := ∀ (g r : ℕ) (𝔩 : Lie (g + r)) (T : ArtinGaloisNs1088 (g + r)),
  (∀ (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 (g + r) d e)) Γ, MvpolyPolyStruct162 h S Γ →
    (∃ polynomial_rings_lt_lem_158 σ, ContinuousAt σ polynomial_rings_lt_lem_158 ∧ ∀ᶠ w in 𝓝 polynomial_rings_lt_lem_158, (w, σ w) ∈ S ∧ sym (σ w).1 ∈ OptimalSubvarieties.submoduleAbsDef 𝔩 T) →
      ∀ q ∈ S, sym q.2.1 ∈ OptimalSubvarieties.submoduleAbsDef 𝔩 T) ∧
  ∀ (α : ℂ → complexAnalyticDef_90 (g + r)) (Δ : Set ℂ), IsPreconnected Δ → AnalyticOnNhd ℂ α Δ → (∀ u ∈ Δ, sym (α u) ∈ absDef_574 g r) →
    ∀ u ∈ Δ, (∀ᶠ t in 𝓝 u, sym (α t) ∈ OptimalSubvarieties.submoduleAbsDef 𝔩 T) → ∀ t ∈ Δ, sym (α t) ∈ OptimalSubvarieties.submoduleAbsDef 𝔩 T
def IsComplexAnalyticEqPred114 : Prop := CoreArithmeticNs2978 → CardZmodStruct → IsDetIffPred6 → IsComplexAnalyticMemPred4 → IsMvpolyPolyAnalyticEventuallyPred
def IsHasDerivEventuallyPred4 : Prop := ∀ (g r : ℕ) (𝔩 : Lie (g + r)) (α : ℂ → complexAnalyticDef_90 (g + r)), AnalyticAt ℂ α 0 →
  (∀ᶠ t in 𝓝 0, sym (α t) ∈ OptimalSubvarieties.submoduleAbsDef 𝔩 (sym (α 0))) → sym (deriv α 0) ∈ submodule_abs_mem_lem_20 𝔩 (sym (α 0))
def IsComplexAnalyticEqPred132 : Prop := CoreArithmeticNs2978 → IsDetIffPred6 → IsComplexAnalyticMemPred4 → IsHasDerivEventuallyPred4
def ArtinGaloisStruct484 : Prop := ∀ (g r : ℕ) (B : Set (ArtinGaloisNs1088 (g + r))) Γ 𝔩 𝔫, SubmoduleStruct64 B Γ 𝔩 𝔫 → B.Nonempty → ∀ γ ∈ Γ,
  TensorLiouvilleNs68 4 (artin_galois_mem_lem_1100 γ.1) 1 ∨ TensorLiouvilleNs68 4 (artin_galois_mem_lem_1100 γ.1) (-1) → SchemesCurvesNs450 (artin_galois_mem_lem_1100 (complexAnalyticDef_30 ℂ γ)) 𝔫
def IsComplexAnalyticEqPred204 : Prop := ArtinGaloisNs94 → MatrixLinearNs2856 → PolynomialRingsNs2336 → MatrixLinearNs2372.ArtinGaloisNs674 → IsMatrixLinearIffPred122 → IsMatrixLinearIffPred138 → ArtinGaloisStruct484
def IsMvpolyPolyExistsPred184 : Prop := ∀ (G : ℕ) (d : Type) [Fintype d] (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 G d (PolynomialRingsNs1822 G × PolynomialRingsNs1822 G))) Γ
  (IsPrimeAbsMemPred : complexAnalyticDef_90 G → AbelianHeightsNs14 G ℂ) (s : (d → ℂ) → complexAnalyticDef_90 G) (artinGaloisDef_1108 : (d → ℂ) → AbelianHeightsNs14 G ℂ) (a : d → ℂ), AnalyticMvpolyPolyStruct h S Γ → IsPreconnected S →
    (∀ p ∈ S, IsAnalyticMatrixMatrixEqPred ℂ IsPrimeAbsMemPred {p.2.1} ∧ ∀ γ ∈ Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ IsPrimeAbsMemPred (complexAnalyticDef_36 γ p.2.1) = ε • (complexAnalyticDef_30 ℂ γ * IsPrimeAbsMemPred p.2.1)) →
    (∀ β, Lift h S β → ∀ i j, AbelianHeightsNs380 (fun u => IsPrimeAbsMemPred (β u).2.1 i j) ∧ AbelianHeightsNs380 fun u => (β u).2.2 (i, j)) →
    AnalyticAt ℂ s a → IsAnalyticMatrixMatrixEqPred ℂ artinGaloisDef_1108 {a} → artinGaloisDef_1108 a = IsPrimeAbsMemPred (s a) → (artinGaloisDef_1108 a).det ≠ 0 →
    (∀ᶠ w in 𝓝 a, (w, s w, fun x : PolynomialRingsNs1822 G × PolynomialRingsNs1822 G => artinGaloisDef_1108 w x.1 x.2) ∈ S) → LinearRecurrenceNs12 (fun w => artinGaloisDef_1108 w * (IsPrimeAbsMemPred (s w))⁻¹) a →
    PolynomialRingsPointsNs Γ ((fun p : WittSubspaceNs134 G d (PolynomialRingsNs1822 G × PolynomialRingsNs1822 G) => ((of fun i j => p.2.2 (i, j)) * (IsPrimeAbsMemPred p.2.1).adjugate, (IsPrimeAbsMemPred p.2.1).det)) '' S)
def IsComplexAnalyticEqPred256 : Prop := PolynomialRingsNs994 → MatrixLinearNs996 → CardZmodStruct → IsMvpolyPolyMemPred2 → IsMvpolyPolyExistsPred184
def IsComplexAnalyticNeZeroPred : Prop := ∀ (g r : ℕ) (Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + r))) 𝒵 (𝔫 : Lie g) τ, PolynomialRingsPointsNs Γ 𝒵 → MatrixLinearNs2372.ArtinGaloisNs1668 𝔫 τ →
  (∀ γ ∈ Γ, MatrixLinearNs1276 γ ∧ SchemesCurvesNs450 (artin_galois_mem_lem_1100 (complexAnalyticDef_30 ℂ γ)) 𝔫) → ∀ z ∈ 𝒵, z.2 ≠ 0 → IsComplexAnalyticMemPred18 𝔫 (z.2⁻¹ • z.1)
def IsComplexAnalyticEqPred78 : Prop := ArtinGaloisNs1838 → MatrixLinearNs992 → IsMatrixLinearIffPred122 → IsComplexAnalyticNeZeroPred
def IsSubmoduleEventuallyPred2 : Prop := ∀ (g r : ℕ) (d : Type) [Fintype d] [DecidableEq d] (𝔫 : Lie g) (c : (d → ℂ) → AbelianHeightsNs14 (g + r) ℂ) a,
  IsAnalyticMatrixMatrixEqPred ℂ c {a} → c a = 1 → (∀ᶠ w in 𝓝 a, IsComplexAnalyticMemPred18 𝔫 (c w)) → ∀ A ∈ Submodule.span ℂ (Set.range fun i => artinGaloisDef_26 c i a), CoreArithmeticNs3786 𝔫 A
def IsComplexAnalyticEqPred140 : Prop := PolynomialRingsNs994 → PolynomialRingsNs2000 → IsMatrixLinearIffPred110 → IsSubmoduleEventuallyPred2
def IsMvpolyPolyExistsPred266 : Prop := ∀ (g r : ℕ) (𝔫 : Lie g) τ (N : Submodule ℂ (MatrixLinearNs2262 g r ℂ)) (x : MatrixLinearNs2262 g r ℂ), MatrixLinearNs2372.ArtinGaloisNs1668 𝔫 τ →
  (∀ a ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫, a * x ∈ N ∧ ∀ y ∈ N, a * y ∈ N) → ∃ y, x - y ∈ N ∧ ∀ a ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫, a * y = 0
def IsComplexAnalyticEqPred246 : Prop := coefficientNorm → MatrixLinearNs992 → IsMvpolyPolyExistsPred266
def IsComplexAnalyticExistsPred2 : Prop := ∀ (g : ℕ) (𝔫 : Lie g) τ (a : AbelianHeightsNs14 g ℂ), MatrixLinearNs2372.ArtinGaloisNs1668 𝔫 τ → PolynomialRingsNs660 a →
  (∀ z : AbelianHeightsNs14 g ℚ, (∀ b ∈ 𝔫, z * b = b * z) → a * OptimalSubvarieties.toC z = OptimalSubvarieties.toC z * a) → (∀ b ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫, a * b - b * a ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫) →
    ∃ ζ, a - ζ ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫 ∧ PolynomialRingsNs660 ζ ∧ ζ * matrixMatrixDef_14 (artinGaloisDef_132 τ) = matrixMatrixDef_14 (artinGaloisDef_132 τ) * ζ ∧ (∀ b ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫, ζ * b = b * ζ) ∧
      (∀ z, (∀ b ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫, z * b = b * z) → ζ * z = z * ζ) ∧ ∀ y, (∀ b ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫, b *ᵥ y = 0) → ζ *ᵥ y = 0
def IsComplexAnalyticEqPred158 : Prop := ArtinGaloisNs1838 → MatrixLinearNs992 → IsComplexAnalyticExistsPred2
def IsSubmoduleMemPred16 : Prop := ∀ (g r : ℕ) (𝔫 : Lie g) (B : Submodule ℚ (MatrixLinearNs2262 g r ℚ)) (L : Sub r) (T : ArtinGaloisNs1088 (g + r))
  (H : Submodule ℂ (AbelianHeightsNs14 (g + r) ℂ)), CoreArithmeticNs1322 𝔫 B L → OptimalSubvarieties.ArtinGaloisNs1668 (mk false 𝔫 B L) T → (∀ a ∈ 𝔫, a ∈ matrix_linear_exists_lem_284 (𝔫 : Set (AbelianHeightsNs14 g ℚ))) →
    IsSubmoduleMatrixMemPred H → (∀ A ∈ H, CoreArithmeticNs3786 𝔫 A) → (∀ A ∈ mk false 𝔫 B L, ∀ (V : Submodule ℂ (AbelianHeightsNs14 (g + r) ℂ)) t a v S, PolynomialRingsNs660 a → S.IsSymm →
      (∀ x ∈ H, ∀ z ∈ V, x * z - z * x ∈ V) → (∀ x ∈ H, x * linearRecurrenceDef t a v S - linearRecurrenceDef t a v S * x ∈ V) →
      OptimalSubvarieties.toC A * linearRecurrenceDef t a v S - linearRecurrenceDef t a v S * OptimalSubvarieties.toC A ∈ V) →
    ∀ A ∈ mk false 𝔫 B L, ∃ x ∈ H, ev T (OptimalSubvarieties.toC A) = ev T x
def IsComplexAnalyticEqPred304 : Prop := IsMatrixLinearIffPred110 → IsDetIffPred6 → IsMatrixLinearIffPred74 → IsMvpolyPolyExistsPred266 → IsComplexAnalyticExistsPred2 → IsSubmoduleMemPred16
def IsMatrixLinearEqPred862 : Prop := ∀ (g r : ℕ) (B : Set (ArtinGaloisNs1088 (g + r))) Γ 𝔩 𝔫 (H : Submodule ℂ (AbelianHeightsNs14 (g + r) ℂ)), SubmoduleStruct64 B Γ 𝔩 𝔫 →
  IsSubmoduleMatrixMemPred H → (∀ γ ∈ Γ, IsAbelianHeightsExistsPred94 H (complexAnalyticDef_136 ℂ γ)) → (∀ A ∈ H, CoreArithmeticNs3786 𝔫 A) → ∀ T ∈ B, ∀ A ∈ 𝔩, ∃ x ∈ H, ev T (OptimalSubvarieties.toC A) = ev T x
def IsWittSubspaceEqPred426 : Prop := IsMatrixLinearIffPred110 → IsMatrixLinearIffPred122 → IsDetIffPred6 → IsMatrixLinearMemPred62 → IsSubmoduleMemPred16 → IsMatrixLinearEqPred862

end OptimalSubvarieties.MatrixLinearNs1428
