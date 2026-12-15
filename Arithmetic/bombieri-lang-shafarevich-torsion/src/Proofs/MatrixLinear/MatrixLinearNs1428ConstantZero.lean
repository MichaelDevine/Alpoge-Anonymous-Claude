import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428ComplexAnalyticNs160
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def constantZero : Prop := ∀ (κ : Type) [Fintype κ] (y : ℂ → κ → ℂ) (A : ℂ → κ → κ → ℂ) (t0 : ℂ),
  (∀ k, AnalyticAt ℂ (fun t => y t k) t0) → (∀ k l, AnalyticAt ℂ (fun t => A t k l) t0) →
    (∀ᶠ t in 𝓝 t0, ∀ k, deriv (fun s => y s k) t = ∑ l, A t k l * y t l) → y t0 = 0 → ∀ᶠ t in 𝓝 t0, y t = 0
def NormStruct24 : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
  (c : (d → ℂ) → Matrix n n ℂ) (D : Set (d → ℂ)), IsOpen D → IsAnalyticMatrixMatrixEqPred ℂ c D → (∀ w ∈ D, (c w).det ≠ 0) →
    (∀ i, IsAnalyticMatrixMatrixEqPred ℂ (artinGaloisDef_26 c i) D) ∧
    (∀ w ∈ D, ∀ i j, convexMeasureDef_96 ℂ (artinGaloisDef_26 c j) w (Pi.single i 1) - convexMeasureDef_96 ℂ (artinGaloisDef_26 c i) w (Pi.single j 1) =
      artinGaloisDef_26 c i w * artinGaloisDef_26 c j w - artinGaloisDef_26 c j w * artinGaloisDef_26 c i w) ∧
    ∀ (a : ℂ → d → ℂ) (u : ℂ), AnalyticAt ℂ a u → a u ∈ D →
      convexMeasureDef_96 ℂ (fun t => c (a t)) u 1 = (∑ i, deriv (fun t => a t i) u • artinGaloisDef_26 c i (a u)) * c (a u)
def IsMatrixLinearEqPred1404 : Prop := PolynomialRingsNs994 → PolynomialRingsNs2000 → NormStruct24
def PolynomialRingsStruct182 : Prop := ∀ (d n : Type) [Fintype d] [Fintype n] (ω : d → (d → ℂ) → Matrix n n ℂ) (a : ℂ → d → ℂ)
  (Δ : Set ℂ) (D : Set (d → ℂ)), AnalyticConvexStruct a Δ D → (∀ i, IsAnalyticMatrixMatrixEqPred ℂ (ω i) D) → (∀ i p q, IsMatrixLinearEqPred582 D fun w => ω i w p q) →
    ∃ core_arithmetic_eq_lem_20322 ∈ Δ, ∃ (K : Finset d) (μ : d → K → (d → ℂ) → ℂ), (∀ i k, AnalyticAt ℂ (μ i k) (a core_arithmetic_eq_lem_20322)) ∧
      ∀ᶠ w in 𝓝 (a core_arithmetic_eq_lem_20322), LinearIndependent ℂ (fun k : K => ω k.1 w) ∧ ∀ i, ω i w = ∑ k, μ i k w • ω k.1 w
def IsMatrixLinearEqPred920 : Prop := PolynomialRingsNs994 → MatrixLinearNs996 → WittSubspaceWeightNs10 → PolynomialRingsStruct182
def PolynomialRingsStruct418 : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] (ω : d → (d → ℂ) → Matrix n n ℂ)
  (a : ℂ → d → ℂ) (core_arithmetic_eq_lem_20322 : ℂ) (K : Finset d) (μ : d → K → (d → ℂ) → ℂ), AnalyticAt ℂ a core_arithmetic_eq_lem_20322 →
    (∀ i, IsAnalyticMatrixMatrixEqPred ℂ (ω i) {a core_arithmetic_eq_lem_20322}) → (∀ i k, AnalyticAt ℂ (μ i k) (a core_arithmetic_eq_lem_20322)) →
    (∀ᶠ w in 𝓝 (a core_arithmetic_eq_lem_20322), LinearIndependent ℂ (fun k : K => ω k.1 w) ∧ ∀ i, ω i w = ∑ k, μ i k w • ω k.1 w) →
    (∀ᶠ u in 𝓝 core_arithmetic_eq_lem_20322, ∑ i, deriv (fun t => a t i) u • ω i (a u) = 0 ∧ ∀ j, ∑ i, deriv (fun t => a t i) u •
      (convexMeasureDef_96 ℂ (ω j) (a u) (Pi.single i 1) - convexMeasureDef_96 ℂ (ω i) (a u) (Pi.single j 1)) = 0) →
    ∀ᶠ u in 𝓝 core_arithmetic_eq_lem_20322, ∀ j, ω j (a u) ∈ Submodule.span ℂ (Set.range fun i => ω i (a core_arithmetic_eq_lem_20322))
def IsMatrixLinearEqPred410 : Prop := constantZero → PolynomialRingsStruct418
def WittSubspaceNs1172 : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
  (c : (d → ℂ) → Matrix n n ℂ) (a : ℂ → d → ℂ) (Δ : Set ℂ) (D : Set (d → ℂ)), AnalyticConvexStruct a Δ D → IsAnalyticMatrixMatrixEqPred ℂ c D →
    (∀ w ∈ D, (c w).det ≠ 0) → (∀ u ∈ Δ, c (a u) = 1) → (∀ i p q, IsMatrixLinearEqPred582 D fun w => artinGaloisDef_26 c i w p q) →
    ∃ core_arithmetic_eq_lem_20322 ∈ Δ, ∑ i, deriv (fun t => a t i) core_arithmetic_eq_lem_20322 • artinGaloisDef_26 c i (a core_arithmetic_eq_lem_20322) = 0 ∧
      IsSubmoduleMatrixMemPred (Submodule.span ℂ (Set.range fun i => artinGaloisDef_26 c i (a core_arithmetic_eq_lem_20322))) ∧
      ∀ w ∈ D, ∀ j, artinGaloisDef_26 c j w ∈ Submodule.span ℂ (Set.range fun i => artinGaloisDef_26 c i (a core_arithmetic_eq_lem_20322))
def IsMatrixLinearEqPred500 : Prop := MatrixLinearNs996 → WittSubspaceWeightNs10 → NormStruct24 → PolynomialRingsStruct182 → PolynomialRingsStruct418 → WittSubspaceNs1172
def SchemesCurvesNs650 : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
  (c : (d → ℂ) → Matrix n n ℂ) (D : Set (d → ℂ)) (𝔥 : Submodule ℂ (Matrix n n ℂ)), IsOpen D → Convex ℝ D →
    IsAnalyticMatrixMatrixEqPred ℂ c D → (∀ w ∈ D, (c w).det ≠ 0) → (∀ w ∈ D, ∀ j, artinGaloisDef_26 c j w ∈ 𝔥) →
    (∃ abelianHeightsDef_260 ∈ D, c abelianHeightsDef_260 = 1) → ∀ w ∈ D, c w ∈ AbelianHeightsNs252 𝔥
def IsMatrixLinearEqPred1596 : Prop := PolynomialRingsNs994 → PolynomialRingsNs2000 → constantZero → NormStruct24 → SchemesCurvesNs650
def NormStruct38 : Prop := ∀ (g : ℕ) (d : Type) [Fintype d] (artinGaloisDef_1108 : (d → ℂ) → AbelianHeightsNs14 g ℂ) (σ : (d → ℂ) → complexAnalyticDef_90 g) (w z : d → ℂ),
  IsAnalyticMatrixMatrixEqPred ℂ artinGaloisDef_1108 {w} → AnalyticAt ℂ σ w → (∀ᶠ y in 𝓝 w, (artinGaloisDef_1108 y).toBlocks₁₂ = sym (σ y) * (artinGaloisDef_1108 y).toBlocks₂₂) →
    (artinGaloisDef_1108 w).det ≠ 0 → fderiv ℂ σ w z = 0 → ev (sym (σ w)) (convexMeasureDef_96 ℂ artinGaloisDef_1108 w z * (artinGaloisDef_1108 w)⁻¹) = 0
def IsComplexAnalyticEqPred262 : Prop := PolynomialRingsNs994 → NormStruct38
def SumStruct94 : Prop := ∀ (g : ℕ) (d1 d2 : Type) [Fintype d1] [Fintype d2] (τ : ArtinGaloisNs1088 g) (ω : d1 ⊕ d2 → AbelianHeightsNs14 g ℂ)
  (t : d1 ⊕ d2 → ℂ), (∀ i, ev τ (ω (.inr i)) = 0) → ∑ i, t i • ω i = 0 → (∃ i, t (.inl i) ≠ 0) →
    ∃ E : Submodule ℂ (ArtinGaloisNs1088 g), Module.finrank ℂ E + 1 ≤ Fintype.card d1 ∧
      ∀ b ∈ Submodule.span ℂ (Set.range ω), ev τ b ∈ E
def PolynomialRingsNs120 : Prop := ∀ (g : ℕ) (m d : Type) [Fintype m] [Fintype d] (U : MatrixLinearNs1134 g m) (v1 : complexAnalyticDef_90 g) (C : ComplexAnalyticNs122 U v1)
  (h : MvPolynomial d ℂ) (S : Set (WittSubspaceNs134 g d (PolynomialRingsNs1822 g × PolynomialRingsNs1822 g))) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (𝔥 : Submodule ℂ (AbelianHeightsNs14 g ℂ))
  (s : (d → ℂ) → complexAnalyticDef_90 g) (artinGaloisDef_1108 : (d → ℂ) → AbelianHeightsNs14 g ℂ) (polynomial_rings_lt_lem_158 : d → ℂ), AnalyticMvpolyPolyStruct h S Γ → IsPreconnected S → Γ ≤ U.Γ →
    (∀ p ∈ S, p.2.1 ∈ U.Ω) → ContinuousAt s polynomial_rings_lt_lem_158 → IsAnalyticMatrixMatrixEqPred ℂ artinGaloisDef_1108 {polynomial_rings_lt_lem_158} → artinGaloisDef_1108 polynomial_rings_lt_lem_158 = C.G (s polynomial_rings_lt_lem_158) →
    (∀ᶠ w in 𝓝 polynomial_rings_lt_lem_158, (w, s w, fun e : PolynomialRingsNs1822 g × PolynomialRingsNs1822 g => artinGaloisDef_1108 w e.1 e.2) ∈ S ∧ s w ∈ C.W ∧ artinGaloisDef_1108 w * (C.G (s w))⁻¹ ∈ AbelianHeightsNs252 𝔥) →
    ∀ γ ∈ Γ, IsAbelianHeightsExistsPred94 𝔥 (complexAnalyticDef_136 ℂ γ)
def IsComplexAnalyticEqPred260 : Prop := PolynomialRingsNs994 → CardZmodStruct → PolynomialRingsNs120
def MatrixLinearNs352 : Prop := ∀ (g : ℕ) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (𝔥 : Submodule ℂ (AbelianHeightsNs14 g ℂ)) (N : Set (AbelianHeightsNs14 g ℚ)), IsSubmoduleMatrixMemPred 𝔥 →
  (∀ γ ∈ Γ, ∀ b ∈ norm_integral_eq_of_measurable_lem 𝔥, complexAnalyticDef_136 ℂ γ b - b ∈ 𝔥) → (∀ a ∈ N, IsMatrixSumExistsPred6 ℂ Γ a) →
    ∀ z ∈ matrix_linear_exists_lem_284 (submoduleDef_216 N : Set (AbelianHeightsNs14 g ℝ)), z.map ofReal ∈ 𝔥
def PolynomialRingsNs1402 : Prop := ∀ (g : ℕ) (α : ℂ → complexAnalyticDef_90 g) (Δ : Set ℂ) (L : Submodule ℝ (AbelianHeightsNs14 g ℝ)), IsPreconnected Δ →
  AnalyticOnNhd ℂ α Δ → Set.MapsTo α Δ (ArtinGaloisNs2080 g) → ∀ core_arithmetic_eq_lem_20322 ∈ Δ, PolynomialRingsNs74 (IsAbsExistsPred380 (α core_arithmetic_eq_lem_20322)) L →
    (∀ a ∈ L, ∀ b ∈ L, a * b - b * a ∈ L) → (∀ᶠ u in 𝓝 core_arithmetic_eq_lem_20322, IsAbsExistsPred380 (α u) - IsAbsExistsPred380 (α core_arithmetic_eq_lem_20322) ∈ L) →
    ∀ u ∈ Δ, PolynomialRingsNs74 (IsAbsExistsPred380 (α u)) L ∧ IsAbsExistsPred380 (α u) - IsAbsExistsPred380 (α core_arithmetic_eq_lem_20322) ∈ L ∧
      Module.finrank ℝ ↥(L ⊓ pp (IsAbsExistsPred380 (α u))) = Module.finrank ℝ ↥(L ⊓ pp (IsAbsExistsPred380 (α core_arithmetic_eq_lem_20322)))
def core_arithmetic_eq_lem_13350 : Prop := ConvexMeasureNs1344 → CoreArithmeticNs2978 → IsFinrankContSubmoduleMemPred → PolynomialRingsNs1402
def IsPolynomialRingsLePred174 : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1]
  [DecidableEq d2] (U : MatrixLinearNs1134 g m) (v1 : complexAnalyticDef_90 g) (C : ComplexAnalyticNs122 U v1) (α : ℂ → complexAnalyticDef_90 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ),
    CoreArithmeticNs228 C α ρ a → ∀ X : ComplexAnalyticNs64 C α ρ a, ∃ core_arithmetic_eq_lem_20322 ∈ X.Δ, ∃ (S : Set (WittSubspaceNs134 g (d1 ⊕ d2) (PolynomialRingsNs1822 g × PolynomialRingsNs1822 g)))
      (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (𝔥 : Submodule ℂ (AbelianHeightsNs14 g ℂ)) (E : Submodule ℂ (ArtinGaloisNs1088 g)),
      Γ ≤ U.Γ ∧ AnalyticMvpolyPolyStruct X.Q.h S Γ ∧ IsConnected S ∧ (∀ p ∈ S, p.2.1 ∈ U.Ω) ∧
      (∀ w ∈ X.D, (w, X.s w, fun e : PolynomialRingsNs1822 g × PolynomialRingsNs1822 g => X.artinGaloisDef_1108 w e.1 e.2) ∈ S ∧ ∀ j, artinGaloisDef_26 X.c j w ∈ 𝔥) ∧
      𝔥 = Submodule.span ℂ (Set.range fun i => artinGaloisDef_26 X.c i (a core_arithmetic_eq_lem_20322)) ∧ IsSubmoduleMatrixMemPred 𝔥 ∧ (∀ γ ∈ Γ, IsAbelianHeightsExistsPred94 𝔥 (complexAnalyticDef_136 ℂ γ)) ∧
      Module.finrank ℂ E + 1 ≤ Fintype.card d1 ∧ ∀ b ∈ 𝔥, ev (sym (α core_arithmetic_eq_lem_20322)) b ∈ E
def IsPolynomialRingsEqPred248 : Prop := SchemesCurvesNs34 → MatrixStruct112 → IsDerivEqZeroPred2 → MatrixLinearNs2746 → WittSubspaceNs1172 → SchemesCurvesNs650 → NormStruct38 → SumStruct94 → PolynomialRingsNs120 → IsPolynomialRingsLePred174
def PolynomialRingsNs736 : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : MatrixLinearNs1134 g m) (v1 : complexAnalyticDef_90 g)
  (C : ComplexAnalyticNs122 U v1) (α : ℂ → complexAnalyticDef_90 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), U.Ω ⊆ ArtinGaloisNs2080 g → CoreArithmeticNs228 C α ρ a → ComplexAnalyticNs64 C α ρ a →
    ∃ core_arithmetic_eq_lem_20322 ∈ ball (0 : ℂ) ρ, ∃ 𝔫 : LieSubalgebra ℚ (AbelianHeightsNs14 g ℚ), (∀ b ∈ 𝔫, IsMatrixMatrixEqZeroPred2 b) ∧
      PolynomialRingsNs74 (IsAbsExistsPred380 (α core_arithmetic_eq_lem_20322)) (submoduleDef_216 (𝔫 : Set (AbelianHeightsNs14 g ℚ))) ∧
      (∀ᶠ u in 𝓝 core_arithmetic_eq_lem_20322, IsAbsExistsPred380 (α u) - IsAbsExistsPred380 (α core_arithmetic_eq_lem_20322) ∈ submoduleDef_216 (𝔫 : Set (AbelianHeightsNs14 g ℚ))) ∧
      Module.finrank ℝ ↥(submoduleDef_216 (𝔫 : Set (AbelianHeightsNs14 g ℚ)) ⊓ pp (IsAbsExistsPred380 (α core_arithmetic_eq_lem_20322))) + 2 ≤ 2 * Fintype.card d1
def polynomial_rings_eq_lem_1360 : Prop := ConvexMeasureNs1344 → IsPolynomialRingsLePred174 → IsMatrixLinearNeZeroPred52 → IsComplexAnalyticIffPred10 → IsComplexAnalyticMemPred20 → MatrixLinearNs2338 → IsFinrankSubmoduleLePred4 → MatrixLinearNs352 → PolynomialRingsNs736
def IsMatrixLinearEqPred908 : Prop := IsComplexAnalyticMemPred20 → MatrixLinearNs1506 → IsComplexAnalyticEqPred148 → IsComplexAnalyticEqPred184 → PolynomialRingsNs1402 → PolynomialRingsNs736 → IsMatrixLinearEventuallyPred34

theorem matrix_linear_prop_lem_842 (mon : IsMatrixLinearNeZeroPred52) (u1 : PolynomialRingsNs994) (core_arithmetic_eq_lem_20322 : IsComplexAnalyticEqPred58) (mvpolyPolyDef_950 : ConvexMeasureNs1344) (core_arithmetic_eq_lem_9840 : CoreArithmeticNs820) (complex_analytic_mem_lem_50 : IsComplexAnalyticEqPred224) (prop_fld_68 : core_arithmetic_eq_lem_11398) (c0 : CoreArithmeticNs100) (val_fld_2152 : DerivInjStruct)
    (val_fld_6290 : IsComplexAnalyticEqPred98) (val_fld_1714 : IsMvpolyPolyCompactEventuallyPred) (val_fld_1340 : IsComplexAnalyticEqPred8) (c1 : IsComplexAnalyticEqPred4) (val_fld_4870 : IsComplexAnalyticEqPred178) (val_fld_3594 : IsComplexAnalyticEqPred226) (val_fld_2452 : IsComplexAnalyticIffPred10) (val_fld_6094 : IsComplexAnalyticMemPred20)
    (a3 : MatrixLinearNs2338) (val_fld_3018 : IsFinrankContSubmoduleMemPred) (val_fld_5562 : IsComplexAnalyticEqPred222) (n0 : MatrixLinearNs996) (n1 : WittSubspaceWeightNs10) (val_fld_1828 : IsComplexAnalyticEqPred24) (val_fld_1404 : IsComplexAnalyticEqPred272) (val_fld_4862 : ComplexAnalyticStruct24)
    (val_fld_6506 : MvpolyPolyStruct14) (polynomial_rings_le_lem_1608 : IsComplexAnalyticEqPred170) (polynomial_rings_le_lem_1756 : IsComplexAnalyticEqPred294) (val_fld_2420 : IsComplexAnalyticEqPred258) (val_fld_6470 : IsComplexAnalyticEqPred280) (val_fld_2770 : IsComplexAnalyticEqPred100) (val_fld_6070 : IsComplexAnalyticEqPred18) (matrix_linear_eq_lem_4104 : constantZero)
    (val_fld_70 : IsMatrixLinearEqPred1404) (val_fld_2510 : IsMatrixLinearEqPred920) (val_fld_6240 : IsMatrixLinearEqPred410) (mvpoly_poly_eq_lem_1986 : IsMatrixLinearEqPred500) (polynomial_rings_eq_lem_4406 : IsMatrixLinearEqPred1596) (val_fld_4210 : IsComplexAnalyticEqPred262) (val_fld_5112 : SumStruct94)
    (t1 : IsComplexAnalyticEqPred260) (t2 : MatrixLinearNs352) (matrix_linear_le_lem_2088 : core_arithmetic_eq_lem_13350) (core : IsPolynomialRingsEqPred248) (matrix_linear_lt_lem_352 : polynomial_rings_eq_lem_1360) (core_arithmetic_eq_lem_15440 : IsMatrixLinearEqPred908) : IsMatrixLinearEventuallyPred34 :=
  have h_eq_hyp_2864 := prop_fld_68 u1 mvpolyPolyDef_950 core_arithmetic_eq_lem_9840
  have a' := val_fld_6290 c0 val_fld_2152
  have sum_le_lem_288 := val_fld_1828 val_fld_2152
  have nb := val_fld_1404 n0
  have h_eq_hyp_5560 := polynomial_rings_le_lem_1608 n0 val_fld_6506
  have poly_prop_of_coeff_lem_4 := val_fld_70 u1 (core_arithmetic_eq_lem_20322 u1)
  core_arithmetic_eq_lem_15440 val_fld_6094 (polynomial_rings_le_lem_1756 n1 sum_le_lem_288 nb val_fld_4862) (val_fld_2420 c0 n1 val_fld_6506) (val_fld_6470 u1 val_fld_2152) (matrix_linear_le_lem_2088 mvpolyPolyDef_950 h_eq_hyp_2864 val_fld_3018)
    (matrix_linear_lt_lem_352 mvpolyPolyDef_950 (core (c1 (complex_analytic_mem_lem_50 u1) a' (val_fld_1340 a' val_fld_1714)) (val_fld_4870 (complex_analytic_mem_lem_50 u1)) (val_fld_2770 n0 n1 sum_le_lem_288 nb h_eq_hyp_5560)
      (val_fld_6070 u1 (core_arithmetic_eq_lem_20322 u1) n0 sum_le_lem_288 nb h_eq_hyp_5560) (mvpoly_poly_eq_lem_1986 n0 n1 poly_prop_of_coeff_lem_4 (val_fld_2510 u1 n0 n1) (val_fld_6240 matrix_linear_eq_lem_4104)) (polynomial_rings_eq_lem_4406 u1 (core_arithmetic_eq_lem_20322 u1) matrix_linear_eq_lem_4104 poly_prop_of_coeff_lem_4) (val_fld_4210 u1) val_fld_5112
      (t1 u1 (val_fld_3594 (complex_analytic_mem_lem_50 u1)))) mon val_fld_2452 val_fld_6094 a3 (val_fld_5562 mvpolyPolyDef_950) t2)
end MatrixLinearNs2372.MatrixLinearNs1428
