import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428PolynomialRingsNs994
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def ContStruct10 : Prop := ∀ (p : Type) [Fintype p] [DecidableEq p] (Λ : Submodule ℤ (p → ℤ)),
  ∃ (r : ℕ) (B : Matrix p (Fin r) ℤ), (∀ b, b ∈ Λ ↔ ∃ c, b = B *ᵥ c) ∧
    Function.Injective (B.map (Int.cast : ℤ → ℝ)).mulVec ∧
    ∀ M M' : Matrix p p ℤ, M * M' = 1 → (∀ b ∈ Λ, M *ᵥ b ∈ Λ ∧ M' *ᵥ b ∈ Λ) →
      ∃ C : Matrix (Fin r) (Fin r) ℤ, M * B = B * C ∧ C.det ^ 2 = 1
structure AnalyticLogStruct {g : ℕ} (φ : complexAnalyticDef_90 g → ℝ) : Prop where
  matrix_linear_eq_lem_6810 : AnalyticOnNhd ℝ φ (ArtinGaloisNs2080 g)
  sub : ∀ (τ : ℂ → complexAnalyticDef_90 g) (u : ℂ), AnalyticAt ℂ τ u → τ u ∈ ArtinGaloisNs2080 g → 0 ≤ derivDef_38 (fun z => φ (τ z)) u
  submodule_mem_lem_284 : ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ ArtinGaloisNs2080 g, ∀ X : ℝ, 2 ≤ X → (∀ i j, |IsAbsExistsPred380 v i j| ≤ X) → φ v ≤ C * Real.log X
def ConvexMeasureNs200 : Prop := ∀ (g : ℕ) (p r : Type) [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]
  (R : MvpolyPolyStruct122 g p) (B : Matrix p r ℝ), Function.Injective B.mulVec →
    AnalyticLogStruct (fun v => detLogMatrixDef (mvpolyPolyMatrixDef_12 R.Hp (IsAbsExistsPred380 v)) B) ∧
    ∀ (τ : ℂ → complexAnalyticDef_90 g) (u : ℂ), AnalyticAt ℂ τ u → τ u ∈ ArtinGaloisNs2080 g →
      derivDef_38 (fun z => detLogMatrixDef (mvpolyPolyMatrixDef_12 R.Hp (IsAbsExistsPred380 (τ z))) B) u = 0 →
      ∃ C : Matrix r r ℝ, R.matrix_fld_24 (convexMeasureDef_96 ℝ (fun z => IsAbsExistsPred380 (τ z)) u 1) * B = B * C
def convex_measure_eq_lem_3546 : Prop := PolynomialRingsNs994 → CoreArithmeticNs2978 → CoreArithmeticNs124 → ConvexMeasureNs200
def IsMvpolyPolyAnalyticExistsPred8 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (WittSubspaceNs134 g d e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)), AnalyticMvpolyPolyStruct h S Γ → ∀ (g' : ℕ) (X : ConvexMeasureNs2114 S Γ g'), ∀ φ : complexAnalyticDef_90 g' → ℝ, AnalyticLogStruct φ →
    (∀ γ : Γ, ∀ v ∈ ArtinGaloisNs2080 g', φ (complexAnalyticDef_36 (X.π γ) v) = φ v) → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f MatrixLinearNs4 →
    (∀ u ∈ MatrixLinearNs4, MvPolynomial.eval (f u) h ≠ 0) → ∃ C : ℝ, ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im →
      ∀ q, (f u, q) ∈ S → φ (X.pr q.1) ≤ C + C * Real.log u.im
def IsComplexAnalyticEqPred268 : Prop := IsComplexAnalyticEqPred162 → IsMvpolyPolyAnalyticExistsPred2 → PolynomialRingsNs1298 → IsMvpolyPolyAnalyticExistsPred8
def IsMvpolyPolyExistsPred182 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (WittSubspaceNs134 g d e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)), AnalyticMvpolyPolyStruct h S Γ → S.Nonempty →
    ∀ (g' : ℕ) (X : ConvexMeasureNs2114 S Γ g'), ∀ φ : complexAnalyticDef_90 g' → ℝ, AnalyticLogStruct φ →
    (∀ γ : Γ, ∀ v ∈ ArtinGaloisNs2080 g', φ (complexAnalyticDef_36 (X.π γ) v) = φ v) →
    ∃ c : ℝ, ∀ w, MvPolynomial.eval w h ≠ 0 → ∃ q, (w, q) ∈ S ∧ φ (X.pr q.1) = c
def IsComplexAnalyticEqPred254 : Prop := MatrixZmodStruct → CoreArithmeticNs234 → IsMvpolyPolyAnalyticExistsPred8 → IsMvpolyPolyExistsPred182
def IsMvpolyPolyContEventuallyPred : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (WittSubspaceNs134 g d e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)), AnalyticMvpolyPolyStruct h S Γ →
    ∀ (g' : ℕ) (X : ConvexMeasureNs2114 S Γ g'), ∀ (φ : complexAnalyticDef_90 g' → ℝ) (c : ℝ), ContinuousOn φ (ArtinGaloisNs2080 g') →
    (∀ γ : Γ, ∀ v ∈ ArtinGaloisNs2080 g', φ (complexAnalyticDef_36 (X.π γ) v) = φ v) →
    (∀ w, MvPolynomial.eval w h ≠ 0 → ∃ q, (w, q) ∈ S ∧ φ (X.pr q.1) = c) →
    ∃ polynomial_rings_lt_lem_158 σ, AnalyticAt ℂ σ polynomial_rings_lt_lem_158 ∧ ∀ᶠ w in 𝓝 polynomial_rings_lt_lem_158, (w, σ w) ∈ S ∧ φ (X.pr (σ w).1) = c
def IsMvpolyPolySubmoduleEventuallyPred4 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (WittSubspaceNs134 g d e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)), AnalyticMvpolyPolyStruct h S Γ → IsPreconnected S →
    ∀ (g' : ℕ) (X : ConvexMeasureNs2114 S Γ g'), ∀ L : Submodule ℝ (AbelianHeightsNs14 g' ℝ),
    (∃ polynomial_rings_lt_lem_158 σ, AnalyticAt ℂ σ polynomial_rings_lt_lem_158 ∧ ∀ᶠ w in 𝓝 polynomial_rings_lt_lem_158, (w, σ w) ∈ S ∧
      ∀ z : d → ℂ, convexMeasureDef_96 ℝ (fun y => IsAbsExistsPred380 (X.pr (σ y).1)) w z ∈ L) →
    ∀ p ∈ S, ∀ p' ∈ S, IsAbsExistsPred380 (X.pr p.2.1) - IsAbsExistsPred380 (X.pr p'.2.1) ∈ L
def IsComplexAnalyticEqPred82 : Prop := CoreArithmeticNs2978 → CardZmodStruct → IsMvpolyPolySubmoduleEventuallyPred4
def MatrixLinearNs2844 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (WittSubspaceNs134 g d e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)), AnalyticMvpolyPolyStruct h S Γ → IsConnected S →
    ∀ (g' : ℕ) (X : ConvexMeasureNs2114 S Γ g'), ∀ (p : Type) [Fintype p] [DecidableEq p] (R : MvpolyPolyStruct122 g' p) (Λ : Submodule ℤ (p → ℤ)),
    (∀ γ : Γ, ∀ b ∈ Λ, R.ρ (X.π γ) *ᵥ b ∈ Λ) → ∀ q ∈ S, ∀ q' ∈ S, ∀ b ∈ Λ,
      R.matrix_fld_24 (IsAbsExistsPred380 (X.pr q.2.1) - IsAbsExistsPred380 (X.pr q'.2.1)) *ᵥ (fun i => (b i : ℝ)) ∈
        Submodule.span ℝ ((fun (b : p → ℤ) i => (b i : ℝ)) '' (Λ : Set (p → ℤ)))
def IsComplexAnalyticEqPred206 : Prop := CoreArithmeticNs2978 → ContStruct10 → ConvexMeasureNs200 → IsMvpolyPolyExistsPred182 → IsMvpolyPolyContEventuallyPred → IsMvpolyPolySubmoduleEventuallyPred4 → MatrixLinearNs2844
def IsSumExistsPred16 {g : ℕ} (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (a : AbelianHeightsNs14 g ℝ) : Prop :=
  ∃ (s : Finset (IsMultiplicativeSpectrumPoint g)) (c : IsMultiplicativeSpectrumPoint g → ℝ), (∀ γ ∈ s, γ ∈ Γ) ∧
    ∀ b : AbelianHeightsNs14 g ℝ, a * b - b * a = ∑ γ ∈ s, c γ • complexAnalyticDef_136 ℝ γ b
def PolynomialRingsNs556 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (WittSubspaceNs134 g d e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)), AnalyticMvpolyPolyStruct h S Γ → IsConnected S →
    ∀ (g' : ℕ) (X : ConvexMeasureNs2114 S Γ g'), ∀ q ∈ S, ∀ q' ∈ S,
      IsSumExistsPred16 X.π.range (IsAbsExistsPred380 (X.pr q.2.1) - IsAbsExistsPred380 (X.pr q'.2.1))
def core_arithmetic_eq_lem_2176 : Prop := IsComplexAnalyticExistsPred48 → IsMatrixExistsPred12 → MatrixLinearNs2844 → PolynomialRingsNs556

def IsDiffOnDiffCompactExistsPred2 : Prop := ∀ (g : ℕ) (U : Set (AbelianHeightsNs14 g ℚ)) (a : AbelianHeightsNs14 g ℝ),
  a ∈ submoduleDef_216 U ↔ ∀ l : ℝ →ₗ[ℚ] ℚ, a.map l ∈ Submodule.span ℚ U
def IsDiffOnDiffCompactExistsPred : Prop := ∀ (g : ℕ) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (a : AbelianHeightsNs14 g ℝ) (l : ℝ →ₗ[ℚ] ℚ),
  (IsSumExistsPred16 Γ a → IsMatrixSumExistsPred6 ℚ Γ (a.map l)) ∧ (IsMatrixMatrixEqZeroPred2 a → IsMatrixMatrixEqZeroPred2 (a.map l))
def IsComplexAnalyticIffPred10 : Prop := ∀ (g : ℕ) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)),
  (∃ L : LieSubalgebra ℚ (AbelianHeightsNs14 g ℚ), ∀ a, a ∈ L ↔ IsMatrixMatrixEqZeroPred2 a ∧ IsMatrixSumExistsPred6 ℚ Γ a) ∧
  ∀ a, IsMatrixSumExistsPred6 ℚ Γ a → IsMatrixSumExistsPred6 ℝ Γ a ∧ IsMatrixSumExistsPred6 ℂ Γ a
def IsComplexAnalyticMemPred20 : Prop := ∀ (g : ℕ) (𝔫 : LieSubalgebra ℚ (AbelianHeightsNs14 g ℚ)),
  (∀ a ∈ submoduleDef_216 (𝔫 : Set (AbelianHeightsNs14 g ℚ)), ∀ b ∈ submoduleDef_216 (𝔫 : Set (AbelianHeightsNs14 g ℚ)),
    a * b - b * a ∈ submoduleDef_216 (𝔫 : Set (AbelianHeightsNs14 g ℚ))) ∧
  ((∀ a ∈ 𝔫, IsMatrixMatrixEqZeroPred2 a) → ∀ a ∈ submoduleDef_216 (𝔫 : Set (AbelianHeightsNs14 g ℚ)), IsMatrixMatrixEqZeroPred2 a)
def IsMatrixLinearEqPred402 : Prop := ConvexMeasureNs1344 → CoreArithmeticNs2978 → PolynomialRingsNs556 → IsDiffOnDiffCompactExistsPred2 → IsDiffOnDiffCompactExistsPred → IsComplexAnalyticIffPred10 → IsMatrixLinearNeZeroPred52
def MatrixLinearNs2338 : Prop := ∀ (g : ℕ) (J : AbelianHeightsNs14 g ℝ) (L : Submodule ℝ (AbelianHeightsNs14 g ℝ)), IsSubmoduleMatrixEqPred J → (∀ a ∈ L, IsMatrixMatrixEqZeroPred2 a) →
  (∀ a ∈ L, ∀ b ∈ L, a * b - b * a ∈ L) → PolynomialRingsNs74 J L → L ⊓ pp J ≤ matrix_linear_exists_lem_284 (L : Set (AbelianHeightsNs14 g ℝ))
def IsFinrankContSubmoduleMemPred : Prop := ∀ (g : ℕ) (X : Type) [TopologicalSpace X] (s : Set X) (J : X → AbelianHeightsNs14 g ℝ)
  (L : Submodule ℝ (AbelianHeightsNs14 g ℝ)), IsPreconnected s → ContinuousOn J s →
    (∀ x ∈ s, J x * J x = -1 ∧ PolynomialRingsNs74 (J x) L) → ∀ x ∈ s, ∀ y ∈ s,
      Module.finrank ℝ ↥(L ⊓ pp (J x)) = Module.finrank ℝ ↥(L ⊓ pp (J y))
def IsFinrankSubmoduleLePred4 : Prop := ∀ (g : ℕ), ∀ τ ∈ absDef_314 g, ∀ (L : Submodule ℝ (AbelianHeightsNs14 g ℝ)) (E : Submodule ℂ (ArtinGaloisNs1088 g)),
  L ≤ pp (MatrixLinearNs1444 τ) → (∀ a ∈ L, ev τ (a.map ofReal) ∈ E) → Module.finrank ℝ L ≤ 2 * Module.finrank ℂ E
def IsComplexAnalyticEqPred222 : Prop := ConvexMeasureNs1344 → IsFinrankSubmoduleLePred4
def PolynomialRingsNs1828 : Prop := ∀ (g : ℕ) (J : AbelianHeightsNs14 g ℝ) (L : Submodule ℝ (AbelianHeightsNs14 g ℝ)), J * J = -1 →
  (∀ a ∈ L, ∀ b ∈ L, a * b - b * a ∈ L) → PolynomialRingsNs74 J L →
    PolynomialRingsNs74 J ((L ⊓ pp J) ⊔ matrix_linear_exists_lem_284 ((L ⊓ pp J : Submodule ℝ _) : Set (AbelianHeightsNs14 g ℝ))) ∧
    ∀ b ∈ L, PolynomialRingsNs74 b ((L ⊓ pp J) ⊔ matrix_linear_exists_lem_284 ((L ⊓ pp J : Submodule ℝ _) : Set (AbelianHeightsNs14 g ℝ)))
def IsMvpolyPolyLePred62 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (WittSubspaceNs134 g d e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)), AnalyticMvpolyPolyStruct h S Γ → IsConnected S →
    ∀ (g' : ℕ) (X : ConvexMeasureNs2114 S Γ g'), ∀ 𝔫, PolynomialRingsPolyNs ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫 →
    ∀ p ∈ S, ∀ 𝔪 : LieSubalgebra ℚ (AbelianHeightsNs14 g' ℚ),
      submoduleDef_216 (𝔫 : Set (AbelianHeightsNs14 g' ℚ)) ⊓ pp (IsAbsExistsPred380 (X.pr p.2.1)) ≤ submoduleDef_216 (𝔪 : Set (AbelianHeightsNs14 g' ℚ)) → 𝔫 ≤ 𝔪
def IsComplexAnalyticEqPred264 : Prop := ConvexMeasureNs1344 → CoreArithmeticNs2978 → IsComplexAnalyticMemPred12 → IsMvpolyPolySubmoduleEventuallyPred4 → IsComplexAnalyticMemPred20 → IsFinrankContSubmoduleMemPred → PolynomialRingsNs1828 → IsMvpolyPolyLePred62

theorem complex_analytic_prop_lem_64 (u1 : PolynomialRingsNs994) (core_arithmetic_eq_lem_20322 : IsComplexAnalyticEqPred58) (mvpolyPolyDef_950 : ConvexMeasureNs1344) (core_arithmetic_eq_lem_9840 : CoreArithmeticNs820) (complex_analytic_mem_lem_50 : IsComplexAnalyticEqPred224) (prop_fld_68 : core_arithmetic_eq_lem_11398) (prop_fld_1064 : IsComplexAnalyticEqPred50) (matrix_det_le_of_cont_lem : IsComplexAnalyticEqPred330)
    (hs : IsMatrixExistsPred12) (core_arithmetic_le_lem_2092 : MatrixInjStruct) (linear_recurrence_eq_lem_486 : artin_galois_eq_lem_4496) (val_fld_560 : DiffDerivBijStruct) (linear_recurrence_eq_lem_500 : IsComplexAnalyticEqPred110) (val_fld_2502 : IsDiffOnDiffNormLePred8) (linear_recurrence_eq_lem_320 : artin_galois_prop_lem_3006) (val_fld_4472 : MvpolyPolyAbsStruct10)
    (core_arithmetic_eq_lem_7086 : IsComplexAnalyticEqPred190) (val_fld_3594 : IsComplexAnalyticEqPred226) (complex_analytic_eq_lem_944 : IsComplexAnalyticEqPred244) (analytic_eq_lem_38 : IsComplexAnalyticEqPred238) (val_fld_6520 : ContStruct10) (val_fld_6444 : convex_measure_eq_lem_3546) (val_fld_4228 : IsComplexAnalyticEqPred268)
    (val_fld_5036 : IsComplexAnalyticEqPred254) (val_fld_1522 : IsMvpolyPolyContEventuallyPred) (val_fld_236 : IsComplexAnalyticEqPred82) (linear_recurrence_eq_lem_844 : IsComplexAnalyticEqPred206) (linear_recurrence_eq_lem_372 : core_arithmetic_eq_lem_2176) (val_fld_5704 : IsDiffOnDiffCompactExistsPred2) (val_fld_3308 : IsDiffOnDiffCompactExistsPred)
    (val_fld_2452 : IsComplexAnalyticIffPred10) (mon : IsMatrixLinearEqPred402) : IsMatrixLinearNeZeroPred52 :=
  have h_eq_hyp_2864 := prop_fld_68 u1 mvpolyPolyDef_950 core_arithmetic_eq_lem_9840
  mon mvpolyPolyDef_950 h_eq_hyp_2864 (linear_recurrence_eq_lem_372 (matrix_det_le_of_cont_lem u1 mvpolyPolyDef_950 core_arithmetic_eq_lem_9840 h_eq_hyp_2864 (prop_fld_1064 u1 mvpolyPolyDef_950 h_eq_hyp_2864)) hs
    (linear_recurrence_eq_lem_844 h_eq_hyp_2864 val_fld_6520 (val_fld_6444 u1 h_eq_hyp_2864 (linear_recurrence_eq_lem_486 u1 (core_arithmetic_eq_lem_20322 u1) core_arithmetic_le_lem_2092))
      (val_fld_5036 (core_arithmetic_eq_lem_7086 val_fld_4472) (linear_recurrence_eq_lem_500 val_fld_560) (val_fld_4228 (complex_analytic_mem_lem_50 u1) (analytic_eq_lem_38 (complex_analytic_mem_lem_50 u1) (complex_analytic_eq_lem_944 (complex_analytic_mem_lem_50 u1))) (linear_recurrence_eq_lem_320 val_fld_2502))) val_fld_1522
      (val_fld_236 h_eq_hyp_2864 (val_fld_3594 (complex_analytic_mem_lem_50 u1))))) val_fld_5704 val_fld_3308 val_fld_2452
end MatrixLinearNs2372.MatrixLinearNs1428
