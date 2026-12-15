import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1428ConstantZero
import Proofs.MatrixLinear.MatrixLinearNs2372DiffOnDiff
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {g : ℕ}
def matrixLinearDef_320 (τ : ArtinGaloisNs1088 g) (y : PolynomialRingsNs1822 g → ℂ) (n : Fin g → ℤ) : ℂ :=
  ex ((fun j => (n j : ℂ) - y (.inr j)) ⬝ᵥ τ *ᵥ (fun j => (n j : ℂ) - y (.inr j)) / 2 +
    (fun j => (n j : ℂ) - y (.inr j)) ⬝ᵥ (fun j => y (.inl j)) + (fun j => y (.inr j)) ⬝ᵥ (fun j => y (.inl j)) / 2)
def artinGaloisDef_1422 (τ : ArtinGaloisNs1088 g) (y : PolynomialRingsNs1822 g → ℂ) : ℂ := ∑' n, matrixLinearDef_320 τ y n
def sumDef_598 (τ : ArtinGaloisNs1088 g) (y : PolynomialRingsNs1822 g → ℂ) (j : Fin g) : ℂ := ∑' n : Fin g → ℤ, ((n j : ℂ) - y (.inr j)) * matrixLinearDef_320 τ y n
def MatrixLinearNs466 (v : complexAnalyticDef_90 g) (X : ℝ) : Prop :=
  (∀ p, ‖v p‖ ≤ X) ∧ ∀ m : Fin g → ℝ, m ⬝ᵥ m ≤ X * (m ⬝ᵥ (sym v).map im *ᵥ m)
def CombinatoricsGraphNs754 (F : complexAnalyticDef_90 g → ℂ) : Prop := AnalyticOnNhd ℂ F (ArtinGaloisNs2080 g) ∧
  ∃ (C : ℝ) (n : ℕ), ∀ v ∈ ArtinGaloisNs2080 g, ∀ X : ℝ, 1 ≤ X → MatrixLinearNs466 v X → ‖F v‖ ≤ C * X ^ n
def towerBound (M : ℕ) (c₀ : MatrixLinearNs1568 g M) (T : Finset (MatrixLinearNs1568 g M)) : Set (complexAnalyticDef_90 g) :=
  {v ∈ ArtinGaloisNs2080 g | matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v) c₀ ≠ 0 ∧ polynomial_rings_prop_of_mvpoly_poly_lem_412 M T (sym v) ≠ 0}
def complexAnalyticDef_102 (M : ℕ) (c₀ : MatrixLinearNs1568 g M) (T : Finset (MatrixLinearNs1568 g M)) (v : complexAnalyticDef_90 g) (j : Option (MatrixLinearNs1568 g M)) : ℂ :=
  j.elim (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v) c₀ ^ 4 ^ g / polynomial_rings_prop_of_mvpoly_poly_lem_412 M T (sym v)) (artin_galois_eq_lem_56 M c₀ (sym v))
def IsComplexAnalyticEqPred308 {M : ℕ} (U : MatrixLinearNs1134 g (Option (MatrixLinearNs1568 g M))) (c₀ : MatrixLinearNs1568 g M) (T : Finset (MatrixLinearNs1568 g M)) : Prop :=
  U.Γ = artin_galois_exists_of_submodule_lem g M ∧ U.Ω = towerBound M c₀ T ∧ U.x = complexAnalyticDef_102 M c₀ T
variable {m : Type} [Fintype m]
structure ComplexAnalyticNs168 (U : MatrixLinearNs1134 g m) (f : complexAnalyticDef_106 g → m) (𝓜 : Subalgebra ℂ (complexAnalyticDef_90 g → ℂ)) : Prop where
  matrix_linear_eq_lem_6810 : ∀ φ ∈ 𝓜, AnalyticOnNhd ℂ φ U.Ω
  deriv_sum_eq_of_coeff_lem : ∀ φ ∈ 𝓜, ∀ z, (fun v => fderiv ℂ φ v z) ∈ 𝓜
  co : ∀ p, (fun v => v p) ∈ 𝓜 ∧ (fun v => U.x v (f p)) ∈ 𝓜
  alg : ∀ φ ∈ 𝓜, (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, φ (complexAnalyticDef_36 γ v) = φ v) → ComplexAnalyticNs22 U.Ω (fun v p => U.x v (f p)) φ
  abs_eq_lem_1334 : ∀ j, ComplexAnalyticNs22 U.Ω (fun v p => U.x v (f p)) fun v => U.x v j
structure AlgClosureLoc10 (U : MatrixLinearNs1134 g m) (𝓜 : Subalgebra ℂ (complexAnalyticDef_90 g → ℂ)) (v1 : complexAnalyticDef_90 g) (X : complexAnalyticDef_106 g → complexAnalyticDef_90 g → complexAnalyticDef_90 g)
    (G : complexAnalyticDef_90 g → AbelianHeightsNs14 g ℂ) : Prop where
  matrix_linear_mem_lem_2454 : ∀ p q, (fun v => X p v q) ∈ 𝓜
  prop_fld_1290 : ∀ i j, (fun v => G v i j) ∈ 𝓜
  deriv_mem_fld_4 : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∀ p, fderiv ℂ (complexAnalyticDef_36 γ) v (X p v) = X p (complexAnalyticDef_36 γ v)
  zmod_eq_lem_226 : ∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω, G (complexAnalyticDef_36 γ v) = ε • (complexAnalyticDef_30 ℂ γ * G v)
  flag : ∀ v ∈ U.Ω, (G v).toBlocks₁₂ = sym v * (G v).toBlocks₂₂
  ind : LinearIndependent ℂ fun p => X p v1
  det : (G v1).det ≠ 0
end

def HasSumDerivExpStruct : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (ι : Type) (c : ι → ℂ) (ℓ : ι → E →L[ℂ] ℂ)
  (v : E) (r : ℝ), 0 < r → Summable (fun n => ‖c n‖ * Real.exp ((ℓ n v).re + r * ‖ℓ n‖)) →
    AnalyticAt ℂ (fun y => ∑' n, c n * exp (ℓ n y)) v ∧
    ∀ z, HasSum (fun n => c n * ℓ n z * exp (ℓ n v)) (fderiv ℂ (fun y => ∑' n, c n * exp (ℓ n y)) v z)
def IsMatrixDerivMemPred2 : Prop := ∀ g : ℕ, (∀ (τ : ArtinGaloisNs1088 g) (y : PolynomialRingsNs1822 g → ℚ), mvpolyPolyDef_720 τ y = artinGaloisDef_1422 τ fun i => (y i : ℂ)) ∧
  ∀ v ∈ ArtinGaloisNs2080 g, ∀ y : PolynomialRingsNs1822 g → ℂ, AnalyticAt ℂ (fun p : complexAnalyticDef_90 g × (PolynomialRingsNs1822 g → ℂ) => artinGaloisDef_1422 (sym p.1) p.2) (v, y) ∧
    (∀ j, AnalyticAt ℂ (fun p : complexAnalyticDef_90 g × (PolynomialRingsNs1822 g → ℂ) => sumDef_598 (sym p.1) p.2 j) (v, y)) ∧
    (∀ η, fderiv ℂ (artinGaloisDef_1422 (sym v)) y η = -(2 * Real.pi * I) * (η ⬝ᵥ Matrix.J (Fin g) ℂ *ᵥ
      (fromRows (sym v) (1 : ArtinGaloisNs1088 g) *ᵥ sumDef_598 (sym v) y + (artinGaloisDef_1422 (sym v) y / 2) • y))) ∧
    ∀ t : Fin g → ℂ, ∃ κ : ℂ, κ ≠ 0 ∧
      sumDef_598 (sym v) (y + fromRows (sym v) (1 : ArtinGaloisNs1088 g) *ᵥ t) = κ • (sumDef_598 (sym v) y - artinGaloisDef_1422 (sym v) y • t)
def IsComplexAnalyticEqPred182 : Prop := HasSumDerivExpStruct → IsMatrixDerivMemPred2
def IsComplexAnalyticEqPred322 : Prop := ∀ (g : ℕ) (y : PolynomialRingsNs1822 g → ℚ), CombinatoricsGraphNs754 (fun v : complexAnalyticDef_90 g => mvpolyPolyDef_720 (sym v) y) ∧
  ∀ j, CombinatoricsGraphNs754 fun v : complexAnalyticDef_90 g => sumDef_598 (sym v) (fun i => (y i : ℂ)) j
def IsComplexAnalyticEqPred188 : Prop := IsMatrixDerivMemPred2 → IsComplexAnalyticEqPred322
def AnalyticStruct2 : Prop := ∀ (ι : Type) [Fintype ι] (f : (ι → ℂ) → ℂ), AnalyticOnNhd ℂ f Set.univ →
  (∀ y : ι → ℚ, f (fun i => (y i : ℂ)) = 0) → ∀ y, f y = 0
def IsDerivIffPred4 : Prop := ∀ g : ℕ, ∃ 𝓗 : Subalgebra ℂ (complexAnalyticDef_90 g → ℂ), (∀ F, F ∈ 𝓗 ↔ CombinatoricsGraphNs754 F) ∧ (∀ p, (fun v => v p) ∈ 𝓗) ∧
  ∀ F ∈ 𝓗, ∀ z, (fun v => fderiv ℂ F v z) ∈ 𝓗
def IsComplexAnalyticEqPred334 : Prop := CoreArithmeticNs2978 → IsDerivIffPred4
def IsComplexAnalyticExistsPred24 : Prop := ∀ g : ℕ, (∀ γ : IsMultiplicativeSpectrumPoint g, ∃ C : ℝ, ∀ v ∈ ArtinGaloisNs2080 g, ∀ X : ℝ, 1 ≤ X → MatrixLinearNs466 v X → MatrixLinearNs466 (complexAnalyticDef_36 γ v) (C * X ^ 6)) ∧
  ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ τ : ArtinGaloisNs1088 g, CombinatoricsGraphNs10 c τ → MatrixLinearNs466 (mvpolyPolySuppDef_10 τ) (C * (1 + sumDef_590 τ))
def IsComplexAnalyticEqPred174 : Prop := CoreArithmeticNs820 → CoreArithmeticNs2978 → IsComplexAnalyticExistsPred24
def IsComplexAnalyticLtPred : Prop := ∀ (g L : ℕ) (τ : ArtinGaloisNs1088 g) (y k : PolynomialRingsNs1822 g → ℤ), 0 < L →
  artinGaloisDef_1422 τ (fun i => (y i : ℂ) / L + 2 * L * k i) = artinGaloisDef_1422 τ (fun i => (y i : ℂ) / L) ∧
  sumDef_598 τ (fun i => (y i : ℂ) / L + 2 * L * k i) = sumDef_598 τ fun i => (y i : ℂ) / L
def IsComplexAnalyticExistsPred36 : Prop := ∀ (g : ℕ) (γ : IsMultiplicativeSpectrumPoint g), TensorLiouvilleNs68 4 γ.1 1 → ∀ v ∈ ArtinGaloisNs2080 g, ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y : PolynomialRingsNs1822 g → ℂ,
  artinGaloisDef_1422 (sym v) y = κ * artinGaloisDef_1422 (sym (complexAnalyticDef_36 γ v)) (complexAnalyticDef_30 ℂ γ *ᵥ y) ∧
  den γ.1 (sym v) *ᵥ sumDef_598 (sym v) y = κ • sumDef_598 (sym (complexAnalyticDef_36 γ v)) (complexAnalyticDef_30 ℂ γ *ᵥ y)
def IsComplexAnalyticEqPred302 : Prop := IsArtinGaloisMemPred24 → CoreArithmeticNs820 → IsComplexAnalyticEqPred162 → IsMatrixDerivMemPred2 → AnalyticStruct2 → IsComplexAnalyticExistsPred36
def IsDetExistsPred18 : Prop := ∀ g : ℕ, ∀ v ∈ ArtinGaloisNs2080 g, (∃ y, mvpolyPolyDef_720 (sym v) y ≠ 0) →
  ∃ y : Fin g → PolynomialRingsNs1822 g → ℚ, (of fun j a => sumDef_598 (sym v) (fun i => (y a i : ℂ)) j).det ≠ 0
def IsComplexAnalyticEqPred166 : Prop := IsMatrixDerivMemPred2 → AnalyticStruct2 → IsDetExistsPred18
def IsDetExistsPred30 : Prop := ∀ (g : ℕ) (y₀ : PolynomialRingsNs1822 g → ℚ), ∀ v1 ∈ ArtinGaloisNs2080 g, mvpolyPolyDef_720 (sym v1) y₀ ≠ 0 → ∃ (L₁ : ℕ) (W : complexAnalyticDef_90 g → ArtinGaloisNs1088 g), 0 < L₁ ∧
  (∀ i j, CombinatoricsGraphNs754 fun v => W v i j) ∧ (W v1).det ≠ 0 ∧ ∀ γ : IsMultiplicativeSpectrumPoint g, TensorLiouvilleNs68 (2 * L₁) γ.1 1 ∨ TensorLiouvilleNs68 (2 * L₁) γ.1 (-1) →
    ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ ArtinGaloisNs2080 g,
      mvpolyPolyDef_720 (sym v) y₀ • W (complexAnalyticDef_36 γ v) = (ε * mvpolyPolyDef_720 (sym (complexAnalyticDef_36 γ v)) y₀) • (den γ.1 (sym v) * W v)
def IsComplexAnalyticEqPred112 : Prop := IsMatrixDerivMemPred2 → IsComplexAnalyticEqPred322 → IsComplexAnalyticLtPred → IsComplexAnalyticExistsPred36 → IsDetExistsPred18 → IsDetExistsPred30
def IsDetExistsPred10 : Prop := ∀ g M 𝒯, ConvexMeasureCellNs8 g M 𝒯 → ∃ n : ℕ, 0 < n ∧ ∀ γ ∈ artin_galois_exists_of_submodule_lem g M, ∀ τ ∈ absDef_314 g, ∀ c,
  matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ) c ^ (2 * n) = (den γ.1 τ).det ^ n * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c ^ (2 * n)
def IsComplexAnalyticEqPred232 : Prop := MatrixLinearNs2372.MatrixLinearNs2 → IsDetExistsPred10
def LinearRecurrenceNs110 : Prop := ∀ g M 𝒯, ConvexMeasureCellNs8 g M 𝒯 → ∀ c₀, ∀ v ∈ ArtinGaloisNs2080 g, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v) c₀ ≠ 0 → ∃ f : complexAnalyticDef_106 g → MatrixLinearNs1568 g M,
  Function.Injective (fderiv ℂ (fun y p => artin_galois_eq_lem_56 M c₀ (sym y) (f p)) v)
def IsComplexAnalyticEqPred324 : Prop := CoreArithmeticNs820 → IsComplexAnalyticEqPred322 → LinearRecurrenceNs110
def CoreArithmeticNs180 : Prop := ∀ g M 𝒯, ConvexMeasureCellNs8 g M 𝒯 → ∀ c₀, ∀ T ∈ 𝒯, ∃ U : MatrixLinearNs1134 g (Option (MatrixLinearNs1568 g M)), IsComplexAnalyticEqPred308 U c₀ T
def IsCoreArithmeticEqPred1496 : Prop := MatrixLinearNs2372.MatrixLinearNs2 → IsCompactNormExistsPred → CoreArithmeticNs820 → IsComplexAnalyticEqPred162 → CoreArithmeticNs2978 → IsComplexAnalyticEqPred322 → LinearRecurrenceNs110 → CoreArithmeticNs180
def IsCardExistsPred68 : Prop := ∀ g, ∀ τ ∈ absDef_314 g, ∃ 𝔩 : Lie g, ArtinGaloisNs1668 𝔩 τ ∧ submoduleAbsDef 𝔩 τ = absDef_314 g ∧ finrankDef_12 𝔩 τ ≤ Fintype.card (complexAnalyticDef_106 g)
def IsComplexAnalyticEqPred186 : Prop := ConvexMeasureNs1344 → CoreArithmeticNs820 → IsDiffOnDiffCompactExistsPred2 → IsDiffOnDiffCompactExistsPred → IsFinrankSubmoduleLePred4 → IsCardExistsPred68
def MatrixLinearNs2616 : Prop := ∀ g M 𝒯, ConvexMeasureCellNs8 g M 𝒯 → ∀ (b : ℕ) (u : ArtinGaloisNs1088 g → ℂ) (c₀ : MatrixLinearNs1568 g M) (f : complexAnalyticDef_106 g → MatrixLinearNs1568 g M), NormStruct20 M b u →
  ComplexAnalyticNs22 {v ∈ ArtinGaloisNs2080 g | matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v) c₀ ≠ 0} (fun v p => artin_galois_eq_lem_56 M c₀ (sym v) (f p)) fun v => u (sym v) / matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v) c₀ ^ b
def IsComplexAnalyticEqPred236 : Prop := MatrixLinearNs2372.MatrixLinearNs2 → PolynomialRingsNs2220 → IsCardExistsPred68 → MatrixLinearNs2616
def MatrixLinearNs228 : Prop := ∀ g M 𝒯, ConvexMeasureCellNs8 g M 𝒯 → ∀ T ∈ 𝒯, ∀ (k : ℕ) (F : complexAnalyticDef_90 g → ℂ), CombinatoricsGraphNs754 F →
  (∀ γ ∈ artin_galois_exists_of_submodule_lem g M, ∀ v ∈ ArtinGaloisNs2080 g, ∀ s : ℂ, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym (complexAnalyticDef_36 γ v)) = s • matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v) → polynomial_rings_prop_of_mvpoly_poly_lem_412 M T (sym v) ≠ 0 →
    F (complexAnalyticDef_36 γ v) = s ^ k * F v) → NormStruct20 M (k + 4 ^ g) fun τ => polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ * F (mvpolyPolySuppDef_10 τ)
def IsComplexAnalyticEqPred266 : Prop := MatrixLinearNs2372.MatrixLinearNs2 → CoreArithmeticNs820 → IsComplexAnalyticEqPred162 → IsComplexAnalyticExistsPred24 → MatrixLinearNs228
def CoreArithmeticNs3696 : Prop := ∀ g M 𝒯, ConvexMeasureCellNs8 g M 𝒯 → ∀ c₀, ∀ T ∈ 𝒯, ∀ U : MatrixLinearNs1134 g (Option (MatrixLinearNs1568 g M)), IsComplexAnalyticEqPred308 U c₀ T →
  ∀ f : complexAnalyticDef_106 g → MatrixLinearNs1568 g M, ∃ 𝓜, ComplexAnalyticNs168 U (fun p => some (f p)) 𝓜 ∧ (∀ F, CombinatoricsGraphNs754 F → F ∈ 𝓜) ∧
    (fun v => (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v) c₀)⁻¹) ∈ 𝓜
def IsComplexAnalyticEqPred34 : Prop := MatrixLinearNs2372.MatrixLinearNs2 → CoreArithmeticNs820 → MatrixLinearNs996 → IsComplexAnalyticEqPred322 → IsDerivIffPred4 → MatrixLinearNs2616 → MatrixLinearNs228 → CoreArithmeticNs3696
def IsDetDerivNeZeroPred : Prop := ∀ (g : ℕ) (γ : IsMultiplicativeSpectrumPoint g) (v z : complexAnalyticDef_90 g), (den γ.1 (sym v)).det ≠ 0 →
  (den γ.1 (sym v))ᵀ * sym (fderiv ℂ (complexAnalyticDef_36 γ) v z) * den γ.1 (sym v) = sym z
def IsComplexAnalyticEqPred44 : Prop := PolynomialRingsNs994 → IsComplexAnalyticEqPred162 → IsDetDerivNeZeroPred
def IsDetExistsPred6 : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : MatrixLinearNs1134 g m) (f : complexAnalyticDef_106 g → m) 𝓜, ComplexAnalyticNs168 U f 𝓜 → ∀ v1 ∈ U.Ω,
  ∀ (W : complexAnalyticDef_90 g → ArtinGaloisNs1088 g) (ι : complexAnalyticDef_90 g → ℂ) (n : ℕ), 0 < n → (∀ i j, (fun v => W v i j) ∈ 𝓜) → ι ∈ 𝓜 →
    (W v1).det ≠ 0 → ι v1 ≠ 0 → (∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω,
      W (complexAnalyticDef_36 γ v) = ε • (den γ.1 (sym v) * W v) ∧ ι (complexAnalyticDef_36 γ v) * (den γ.1 (sym v)).det ^ n = ι v) →
    ∃ X G, AlgClosureLoc10 U 𝓜 v1 X G
def IsComplexAnalyticEqPred88 : Prop := PolynomialRingsNs994 → CoreArithmeticNs820 → IsComplexAnalyticEqPred162 → IsDetDerivNeZeroPred → IsDetExistsPred6
def IsDerivInjExistsPred10 : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : MatrixLinearNs1134 g m) (f : complexAnalyticDef_106 g → m) 𝓜, ComplexAnalyticNs168 U f 𝓜 → ∀ v1 ∈ U.Ω,
  Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1) → ∀ X G, AlgClosureLoc10 U 𝓜 v1 X G →
    ∃ C : ComplexAnalyticNs122 U v1, C.f = f ∧ C.IsPrimeAbsMemPred = G ∧ C.μ = 1
def IsComplexAnalyticEqPred326 : Prop := PolynomialRingsNs994 → IsComplexAnalyticEqPred162 → MatrixLinearNs996 → IsDerivInjExistsPred10
def IsConvexMeasureExistsPred152 : Prop := ∀ g M 𝒯, ConvexMeasureCellNs8 g M 𝒯 → ∀ c₀, ∀ v1 ∈ ArtinGaloisNs2080 g, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v1) c₀ ≠ 0 →
  ∃ (L : ℕ) (U : MatrixLinearNs1134 g (Option (MatrixLinearNs1568 g L))) (C : ComplexAnalyticNs122 U v1) (f : complexAnalyticDef_106 g → MatrixLinearNs1568 g M), U.Ω ⊆ ArtinGaloisNs2080 g ∧
    ∀ v p, U.x v (C.f p) = artin_galois_eq_lem_56 M c₀ (sym v) (f p)
def IsMatrixLinearEqPred940 : Prop := IsMatrixLinearExistsPred50 → CoreArithmeticNs820 → IsComplexAnalyticEqPred162 → IsDetExistsPred30 → IsDetExistsPred10 → CoreArithmeticNs180 → LinearRecurrenceNs110 → CoreArithmeticNs3696 → IsDetExistsPred6 → IsDerivInjExistsPred10 → IsConvexMeasureExistsPred152
def IsMatrixLinearEqPred1688 : Prop := IsMatrixLinearExistsPred50 → CoreArithmeticNs820 → IsComplexAnalyticMemPred20 → PolynomialRingsNs1402 → IsConvexMeasureExistsPred152 → IsMatrixLinearEventuallyPred34 → MatrixLinearNs2372.MatrixLinearNs1428

theorem complex_analytic_prop_lem_32 (galois_mem_lem_4 : IsArtinGaloisMemPred24) (polynomial_rings_prop_lem_952 : IsMatrixLinearExistsPred50) (a2 : MatrixLinearNs2372.MatrixLinearNs2) (a7 : PolynomialRingsNs2220) (loc : IsCompactNormExistsPred) (u1 : PolynomialRingsNs994) (mvpolyPolyDef_950 : ConvexMeasureNs1344) (core_arithmetic_eq_lem_9840 : CoreArithmeticNs820)
    (complex_analytic_mem_lem_50 : IsComplexAnalyticEqPred162) (prop_fld_68 : CoreArithmeticNs2978) (val_fld_5704 : IsDiffOnDiffCompactExistsPred2) (val_fld_3308 : IsDiffOnDiffCompactExistsPred) (val_fld_5562 : IsFinrankSubmoduleLePred4) (n0 : MatrixLinearNs996) (val_fld_114 : HasSumDerivExpStruct) (val_fld_3414 : IsComplexAnalyticEqPred182) (val_fld_3542 : IsComplexAnalyticEqPred188)
    (val_fld_2598 : AnalyticStruct2) (val_fld_78 : IsComplexAnalyticEqPred334) (val_fld_878 : IsComplexAnalyticEqPred174) (val_fld_3160 : IsComplexAnalyticLtPred) (val_fld_6122 : IsComplexAnalyticEqPred302) (val_fld_1732 : IsComplexAnalyticEqPred166) (val_fld_2680 : IsComplexAnalyticEqPred112)
    (val_fld_4528 : IsComplexAnalyticEqPred232) (abelian_heights_eq_lem_2914 : IsComplexAnalyticEqPred324) (log_sum_prod_exists_lem : IsCoreArithmeticEqPred1496) (full : IsComplexAnalyticEqPred186) (val_fld_1812 : IsComplexAnalyticEqPred236) (val_fld_5106 : IsComplexAnalyticEqPred266) (val_fld_4138 : IsComplexAnalyticEqPred34)
    (h_step_hyp_62000 : IsComplexAnalyticEqPred44) (h_step_hyp_43352 : IsComplexAnalyticEqPred88) (h_step_hyp_17560 : IsComplexAnalyticEqPred326) (conn : IsMatrixLinearEqPred940) : IsConvexMeasureExistsPred152 ∧ CoreArithmeticNs180 ∧ IsComplexAnalyticEqPred322 :=
  have b := val_fld_3414 val_fld_114
  have c := val_fld_3542 b
  have h_step_hyp_59498 := log_sum_prod_exists_lem a2 loc core_arithmetic_eq_lem_9840 complex_analytic_mem_lem_50 prop_fld_68 c (abelian_heights_eq_lem_2914 core_arithmetic_eq_lem_9840 c)
  ⟨conn polynomial_rings_prop_lem_952 core_arithmetic_eq_lem_9840 complex_analytic_mem_lem_50 (val_fld_2680 b c val_fld_3160 (val_fld_6122 galois_mem_lem_4 core_arithmetic_eq_lem_9840 complex_analytic_mem_lem_50 b val_fld_2598) (val_fld_1732 b val_fld_2598)) (val_fld_4528 a2) h_step_hyp_59498 (abelian_heights_eq_lem_2914 core_arithmetic_eq_lem_9840 c)
    (val_fld_4138 a2 core_arithmetic_eq_lem_9840 n0 c (val_fld_78 prop_fld_68) (val_fld_1812 a2 a7 (full mvpolyPolyDef_950 core_arithmetic_eq_lem_9840 val_fld_5704 val_fld_3308 val_fld_5562)) (val_fld_5106 a2 core_arithmetic_eq_lem_9840 complex_analytic_mem_lem_50 (val_fld_878 core_arithmetic_eq_lem_9840 prop_fld_68)))
    (h_step_hyp_43352 u1 core_arithmetic_eq_lem_9840 complex_analytic_mem_lem_50 (h_step_hyp_62000 u1 complex_analytic_mem_lem_50)) (h_step_hyp_17560 u1 complex_analytic_mem_lem_50 n0), h_step_hyp_59498, c⟩
end MatrixLinearNs2372.MatrixLinearNs1428
