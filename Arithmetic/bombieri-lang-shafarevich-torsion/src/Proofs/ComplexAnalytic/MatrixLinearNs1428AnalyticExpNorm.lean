import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428MvpolyPolyStruct162
import Proofs.ComplexAnalytic.OptimalSubvarietiesComplexAnalytic96
import Proofs.PolynomialRings.MatrixLinearNs1428MvpolyPolyEqPart2
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {G g r : ℕ} {m : Type} [Fintype m]
def IsAnalyticExpNormExistsPred2 (U : MatrixLinearNs1134 G m) (β : ℂ → complexAnalyticDef_90 G) : Prop := AnalyticOnNhd ℂ β MatrixLinearNs4 ∧ Set.MapsTo β MatrixLinearNs4 U.Ω ∧
  ∃ C : ℝ, ∀ u ∈ MatrixLinearNs4, ‖U.x (β u)‖ ≤ C * Real.exp (C * u.im)
def ArtinGaloisNs2378 (U : MatrixLinearNs1134 G m) (φ : complexAnalyticDef_90 G → ℂ) : Prop := ∀ β, IsAnalyticExpNormExistsPred2 U β → AbelianHeightsNs380 fun u => φ (β u)
def IsMvpolyPolyPrimeEqPred (U : MatrixLinearNs1134 G m) (P : Ideal (MvPolynomial m ℂ)) : Prop := P.IsPrime ∧ MvPolynomial.zeroLocus ℂ P = U.x '' U.Ω
def CoreArithmeticNs82 (U : MatrixLinearNs1134 G m) : Prop := ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → ∃ γ ∈ U.Γ, v' = complexAnalyticDef_36 γ v
structure MatrixLinearNs2462 (U : MatrixLinearNs1134 (g + r) m) : Prop where
  prop_fld_1120 : ∀ γ ∈ U.Γ, MatrixLinearNs1276 γ ∧ (TensorLiouvilleNs68 4 (artin_galois_mem_lem_1100 γ.1) 1 ∨ TensorLiouvilleNs68 4 (artin_galois_mem_lem_1100 γ.1) (-1))
  mem : ∀ v ∈ U.Ω, sym v ∈ absDef_574 g r
  submodule_mem_lem_284 : ∃ C : ℝ, ∀ v ∈ U.Ω, ∀ i j, |(matrixLinearDef_1370 (sym v) i j).im| ≤ C * Real.log (2 + ‖U.x v‖)
  sep : CoreArithmeticNs82 U
  conn : IsPreconnected U.Ω
structure Full (U : MatrixLinearNs1134 G m) {v1 : complexAnalyticDef_90 G} (C : ComplexAnalyticNs122 U v1) : Prop where
  all : C.W = U.Ω ∧ C.μ = 1
  sign : ∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω, C.IsPrimeAbsMemPred (complexAnalyticDef_36 γ v) = ε • (complexAnalyticDef_30 ℂ γ * C.IsPrimeAbsMemPred v)
  core_arithmetic_prop_of_prime_lem_8 : ∀ i j, ArtinGaloisNs2378 U fun v => C.IsPrimeAbsMemPred v i j
  mvpolyPolySuppDef_10 : ∀ k i j, ∃ n, ∀ v ∈ U.Ω, C.B k v i j = U.x v n
def MatrixLinearNs1970 (g r : ℕ) : Set (complexAnalyticDef_90 (g + r)) := {v | sym v ∈ absDef_574 g r}
def IsExpNormAbsLePred (v : complexAnalyticDef_90 (g + r)) (X : ℝ) : Prop := MatrixLinearNs2372.MatrixLinearNs1428.MatrixLinearNs466 (mvpolyPolySuppDef_10 (tau_2 (sym v))) X ∧ (∀ p, ‖v p‖ ≤ X) ∧
  ∀ i j, Real.exp |(matrixLinearDef_1370 (sym v) i j).im| ≤ X
def IsAnalyticNormExistsPred (F : complexAnalyticDef_90 (g + r) → ℂ) : Prop := AnalyticOnNhd ℂ F (MatrixLinearNs1970 g r) ∧
  ∃ (C : ℝ) (n : ℕ), ∀ v ∈ MatrixLinearNs1970 g r, ∀ X : ℝ, 1 ≤ X → IsExpNormAbsLePred v X → ‖F v‖ ≤ C * X ^ n
def absProdDef {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (𝒰 : Finset κ) : Set A := {T ∈ X | ∏ k ∈ 𝒰, θ T k ≠ 0}
def cardProdDef {A κ : Type} (θ : A → κ → ℂ) (c₀ : κ) (𝒰 : Finset κ) (T : A) (j : Option κ) : ℂ :=
  j.elim (θ T c₀ ^ 𝒰.card / ∏ k ∈ 𝒰, θ T k) (F.linear_recurrence_le_lem θ c₀ T)
def ContainsSpecialLinear {M : ℕ} (𝒯 : Finset (Finset (MatrixLinearNs1568 g M))) (𝒰 : Finset (tensorLiouvilleDef_74 g r M)) : Prop :=
  (∃ T ∈ 𝒯, ∀ c ∈ T, (none, c) ∈ 𝒰) ∧ ∀ o, ∃ c, (o, c) ∈ 𝒰
def IsComplexAnalyticEqPred328 {M : ℕ} (U : MatrixLinearNs1134 (g + r) (Option (tensorLiouvilleDef_74 g r M))) (c₀ : tensorLiouvilleDef_74 g r M) (𝒰 : Finset (tensorLiouvilleDef_74 g r M)) : Prop :=
  U.Γ = artin_galois_eq_lem_4852 g r M ∧ U.Ω = sym ⁻¹' absProdDef (absDef_574 g r) (co M) 𝒰 ∧ U.x = fun v => cardProdDef (co M) c₀ 𝒰 (sym v)
structure ComplexAnalyticNs30 (g r M L : ℕ) (c₀ : tensorLiouvilleDef_74 g r M) where
  n : ℕ
  U : MatrixLinearNs1134 (g + r) (Fin n)
  v1 : complexAnalyticDef_90 (g + r)
  C : ComplexAnalyticNs122 U v1
  P : Ideal (MvPolynomial (Fin n) ℂ)
  ι : tensorLiouvilleDef_74 g r M → Fin n
  mu : MatrixLinearNs2462 U
  full : Full U C
  complex_analytic_exists_of_deriv_inj_lem : IsMvpolyPolyPrimeEqPred U P
  artinGaloisDef_1432 : U.Γ = artin_galois_eq_lem_4852 g r L
  rat : ∀ v ∈ U.Ω, co M (sym v) c₀ ≠ 0 ∧ ∀ k, U.x v (ι k) = F.linear_recurrence_le_lem (co M) c₀ (sym v) k
  cf : ∀ p, ∃ k, C.f p = ι k
end

def IsPolyDiffExistsPred : Prop := ∀ (G : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : MatrixLinearNs1134 G m) (Q : ComplexAnalyticNs60 d (m ⊕ e))
  (S : Set (WittSubspaceNs134 G d e)) β, (∀ p ∈ S, CoreArithmeticOneNs U Q p.1 p.2) → Lift Q.h S β →
    IsAnalyticExpNormExistsPred2 U (fun u => (β u).2.1) ∧ ∀ j, AbelianHeightsNs380 fun u => (β u).2.2 j
def AnalyticConvexAbsStruct : Prop := ∀ (κ : Type) [Fintype κ] (D : Set (κ → ℂ)) (f : (κ → ℂ) → ℂ), IsOpen D → Convex ℝ D →
  AnalyticOnNhd ℂ f D → IsPreconnected {v ∈ D | f v ≠ 0}
def MvpolyPolyIdealStruct112 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (𝒰 : Finset κ), ∀ c₀ ∈ 𝒰,
  (∀ f : MvPolynomial (Option κ) ℂ, ∃ Φ ∈ F.polynomial_rings_iff_lem_218 θ, ∀ T ∈ X,
    (Φ T ≠ 0 ↔ T ∈ absProdDef X θ 𝒰 ∧ MvPolynomial.eval (cardProdDef θ c₀ 𝒰 T) f ≠ 0)) ∧
  ((∀ x : κ → ℂ, ∏ k ∈ 𝒰, x k ≠ 0 → (∀ k (P : MvPolynomial κ ℂ), P.IsHomogeneous k →
      (∀ T ∈ X, MvPolynomial.eval (θ T) P = 0) → MvPolynomial.eval x P = 0) → ∃ T ∈ X, ConvexMeasureNs1122 (θ T) x) →
    ∀ W, F.Subvariety X (F.polynomial_rings_iff_lem_218 θ) W → (W ∩ absProdDef X θ 𝒰).Nonempty → ∃ P : Ideal (MvPolynomial (Option κ) ℂ), P.IsPrime ∧
      MvPolynomial.zeroLocus ℂ P ⊆ cardProdDef θ c₀ 𝒰 '' absProdDef X θ 𝒰 ∧
      ∀ T ∈ absProdDef X θ 𝒰, (cardProdDef θ c₀ 𝒰 T ∈ MvPolynomial.zeroLocus ℂ P ↔ T ∈ W))
def IsZmodEqPred : Prop := ∀ g r : ℕ, IsOpen (MatrixLinearNs1970 g r) ∧ Convex ℝ (MatrixLinearNs1970 g r) ∧ ∃ 𝓗 : Subalgebra ℂ (complexAnalyticDef_90 (g + r) → ℂ),
  (∀ F, F ∈ 𝓗 ↔ IsAnalyticNormExistsPred F) ∧ (∀ p, (fun v => v p) ∈ 𝓗) ∧ (∀ F ∈ 𝓗, ∀ z, (fun v => fderiv ℂ F v z) ∈ 𝓗) ∧
    (∀ M k, (fun v => co M (sym v) k) ∈ 𝓗) ∧ ∀ F : complexAnalyticDef_90 g → ℂ, CombinatoricsGraphNs754 F → (fun v => F (mvpolyPolySuppDef_10 (tau_2 (sym v)))) ∈ 𝓗
def IsComplexAnalyticEqPred86 : Prop := CoreArithmeticNs2978 → OptimalSubvarieties.WittSubspaceNs1172 → IsZmodEqPred
def IsDerivInjExistsPred8 : Prop := ∀ g r M c 𝒯, CoreArithmeticNs3170 g M c 𝒯 → (∀ c₀, ∀ v ∈ MatrixLinearNs1970 g r, co M (sym v) c₀ ≠ 0 → ∃ f : complexAnalyticDef_106 (g + r) → tensorLiouvilleDef_74 g r M,
    Function.Injective (fderiv ℂ (fun y p => F.linear_recurrence_le_lem (co M) c₀ (sym y) (f p)) v)) ∧
  ∀ 𝒰, ContainsSpecialLinear 𝒯 𝒰 → ∀ c₀ ∈ 𝒰, ∃ U : MatrixLinearNs1134 (g + r) (Option (tensorLiouvilleDef_74 g r M)), IsComplexAnalyticEqPred328 U c₀ 𝒰 ∧ MatrixLinearNs2462 U ∧ (U.Ω.Nonempty → ∃ P, IsMvpolyPolyPrimeEqPred U P)
def IsComplexAnalyticEqPred126 : Prop := ArtinGaloisNs94 → IsMatrixLinearIffPred122 → IsMatrixLinearIffPred138 → IsDetIffPred6 → IsMatrixLinearIffPred6 → IsComplexAnalyticEqPred162 → ConvexMeasureNs1604 → CoreArithmeticNs2082 → AnalyticConvexAbsStruct → MvpolyPolyIdealStruct112 → IsZmodEqPred → IsDerivInjExistsPred8
def IsNormExistsPred36 : Prop := ∀ g M 𝒯, ConvexMeasureCellNs8 g M 𝒯 → ∃ (C : ℝ) (n : ℕ), ∀ v ∈ ArtinGaloisNs2080 g, ∀ X : ℝ, 1 ≤ X → MatrixLinearNs2372.MatrixLinearNs1428.MatrixLinearNs466 v X →
  ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v)‖⁻¹ ≤ C * X ^ n
def IsComplexAnalyticEqPred314 : Prop := MatrixLinearNs2372.MatrixLinearNs2 → CoreArithmeticNs820 → IsComplexAnalyticEqPred162 → IsNormExistsPred36
def IsDiscrFinrankLogExistsPred22 : Prop := ∀ (g r : ℕ) (m : Type) [Fintype m] (U : MatrixLinearNs1134 (g + r) m), MatrixLinearNs2462 U → ∀ β, IsAnalyticExpNormExistsPred2 U β →
  ∃ C : ℝ, 1 ≤ C ∧ ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im → IsExpNormAbsLePred (β u) (C * Real.exp (C * u.im))
def IsComplexAnalyticEqPred46 : Prop := IsMatrixLinearIffPred138 → IsAnalyticNormAbsExistsPred2 → IsDiscrFinrankLogExistsPred22
def IsAnalyticDerivInjMemPred : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : MatrixLinearNs1134 G m) P (f : complexAnalyticDef_106 G → m), IsMvpolyPolyPrimeEqPred U P → IsPreconnected U.Ω →
  (∀ j, ComplexAnalyticNs22 U.Ω (fun v p => U.x v (f p)) fun v => U.x v j) ∧
  ∀ v1 ∈ U.Ω, Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1) → ∀ φ, AnalyticOnNhd ℂ φ U.Ω →
    (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, φ (complexAnalyticDef_36 γ v) = φ v) → ArtinGaloisNs2378 U φ → ComplexAnalyticNs22 U.Ω (fun v p => U.x v (f p)) φ
def IsComplexAnalyticEqPred208 : Prop := ComplexAnalyticStruct24 → MvpolyPolyStruct14 → DerivInjStruct → MatrixLinearNs2372.MatrixLinearNs1428.SchemesCurvesNs34 → PolynomialRingsNs1186 → MatrixLinearNs1124 → PolynomialRingsNs2176 → IsPolyDiffExistsPred → IsMvpolyPolyMemPred2 → IsAnalyticDerivInjMemPred
def IsDerivInjAbsExistsPred : Prop := ∀ g r M c 𝒯, CoreArithmeticNs3170 g M c 𝒯 → ∀ 𝒰, ContainsSpecialLinear 𝒯 𝒰 → ∀ c₀ ∈ 𝒰, ∀ U : MatrixLinearNs1134 (g + r) (Option (tensorLiouvilleDef_74 g r M)),
  IsComplexAnalyticEqPred328 U c₀ 𝒰 → MatrixLinearNs2462 U → ∃ 𝓜 : Subalgebra ℂ (complexAnalyticDef_90 (g + r) → ℂ), (∀ F, IsAnalyticNormExistsPred F → F ∈ 𝓜) ∧
    (∀ k ∈ 𝒰, (fun v => (co M (sym v) k)⁻¹) ∈ 𝓜) ∧ (∀ φ ∈ 𝓜, ArtinGaloisNs2378 U φ ∧ IsPreconnected {v ∈ U.Ω | φ v ≠ 0}) ∧
    ∀ P (f : complexAnalyticDef_106 (g + r) → tensorLiouvilleDef_74 g r M), IsMvpolyPolyPrimeEqPred U P → (∃ v1 ∈ U.Ω, Function.Injective
      (fderiv ℂ (fun y p => U.x y (some (f p))) v1)) → ComplexAnalyticNs168 U (fun p => some (f p)) 𝓜
def IsComplexAnalyticEqPred130 : Prop := OptimalSubvarieties.WittSubspaceNs1172 → AnalyticConvexAbsStruct → IsZmodEqPred → IsNormExistsPred36 → IsDiscrFinrankLogExistsPred22 → IsAnalyticDerivInjMemPred → IsDerivInjAbsExistsPred
def IsDetExistsPred4 : Prop := ∀ g M, 0 < M → 2 ∣ M → (∀ v ∈ ArtinGaloisNs2080 g, ∃ y : Fin g → MatrixLinearNs1568 g M,
    (of fun j a => sumDef_598 (sym v) (fun i => ((y a i : ℕ) : ℂ) / M) j).det ≠ 0) ∧
  ∀ (γ : IsMultiplicativeSpectrumPoint g) (ε : ℤ), ε = 1 ∨ ε = -1 → TensorLiouvilleNs68 (2 * M ^ 2) γ.1 (ε • 1) → ∀ v ∈ ArtinGaloisNs2080 g, ∀ c₀ c : MatrixLinearNs1568 g M,
    matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v) c₀ • sumDef_598 (sym (complexAnalyticDef_36 γ v)) (fun i => ((c i : ℕ) : ℂ) / M) =
      (ε * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym (complexAnalyticDef_36 γ v)) c₀) • (den γ.1 (sym v) *ᵥ sumDef_598 (sym v) fun i => ((c i : ℕ) : ℂ) / M)
def IsComplexAnalyticEqPred210 : Prop := MvpolyPolyIdealStruct148 → IsMatrixDerivMemPred2 → IsComplexAnalyticLtPred → IsComplexAnalyticExistsPred36 → IsDetExistsPred4
def ArtinGaloisNs1126 {g r : ℕ} (M : ℕ) (c₀ : MatrixLinearNs1568 g M) (y : Fin g → MatrixLinearNs1568 g M) (c : Fin r → MatrixLinearNs1568 g M) (v : complexAnalyticDef_90 (g + r)) : ArtinGaloisNs1088 (g + r) :=
  of fun a => Fin.addCases
    (fun b => Fin.addCases (fun j => sumDef_598 (tau_2 (sym v)) (fun i => ((y b i : ℕ) : ℂ) / M) j / matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 (sym v)) c₀)
      (fun _ => 0) a)
    fun i => fderiv ℂ (fun x => F.linear_recurrence_le_lem (co M) (none, c₀) (sym x) (some ⟨(i, i), le_rfl⟩, c i)) v
      (mvpolyPolySuppDef_10 (single a (Fin.natAdd g i) 1 + single (Fin.natAdd g i) a 1))
def IsDetExistsPred28 : Prop := ∀ g r M L c 𝒯, CoreArithmeticNs3170 g L c 𝒯 → 0 < M → 2 ∣ M → M ^ 2 ∣ L → ∀ c₀ y (k : Fin r → MatrixLinearNs1568 g M),
  (∀ γ ∈ artin_galois_eq_lem_4852 g r L, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ MatrixLinearNs1970 g r, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 (sym v)) c₀ ≠ 0 →
    ArtinGaloisNs1126 M c₀ y k (complexAnalyticDef_36 γ v) = ε • (den γ.1 (sym v) * ArtinGaloisNs1126 M c₀ y k v)) ∧
  (∀ v ∈ MatrixLinearNs1970 g r, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 (sym v)) c₀ ≠ 0 → (∀ i, co M (sym v) (some ⟨(i, i), le_rfl⟩, k i) ≠ 0) →
    (of fun j a => sumDef_598 (tau_2 (sym v)) (fun i => ((y a i : ℕ) : ℂ) / M) j).det ≠ 0 → (ArtinGaloisNs1126 M c₀ y k v).det ≠ 0) ∧
  ∃ n, 0 < n ∧ ∀ γ ∈ artin_galois_eq_lem_4852 g r L, ∀ v ∈ MatrixLinearNs1970 g r,
    matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 (sym (complexAnalyticDef_36 γ v))) c₀ ^ (2 * n) = (den γ.1 (sym v)).det ^ n * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 (sym v)) c₀ ^ (2 * n)
def IsComplexAnalyticEqPred150 : Prop := ArtinGaloisNs94 → IsMatrixLinearIffPred122 → IsMatrixLinearIffPred138 → IsComplexAnalyticEqPred162 → IsDetDerivNeZeroPred → OptimalSubvarieties.WittSubspaceNs1172 → ConvexMeasureNs1604 → IsZmodEqPred → IsDetExistsPred4 → IsDetExistsPred28
def IsDetDerivInjExistsPred : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : MatrixLinearNs1134 G m) (f : complexAnalyticDef_106 G → m) 𝓜, ComplexAnalyticNs168 U f 𝓜 →
  ∀ (W : complexAnalyticDef_90 G → ArtinGaloisNs1088 G) (ι : complexAnalyticDef_90 G → ℂ) (n : ℕ), 0 < n → (∀ i j, (fun v => W v i j) ∈ 𝓜) → ι ∈ 𝓜 →
    (∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω,
      W (complexAnalyticDef_36 γ v) = ε • (den γ.1 (sym v) * W v) ∧ ι (complexAnalyticDef_36 γ v) * (den γ.1 (sym v)).det ^ n = ι v) →
    ∃ δ ∈ 𝓜, (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, δ (complexAnalyticDef_36 γ v) = δ v) ∧ (∀ v ∈ U.Ω, (W v).det ≠ 0 → ι v ≠ 0 →
      Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v) → δ v ≠ 0) ∧
      ∀ v1 ∈ U.Ω, δ v1 ≠ 0 → ∃ C : ComplexAnalyticNs122 U v1, C.f = f ∧ C.μ = 1 ∧ C.W = {v ∈ U.Ω | δ v ≠ 0} ∧
        (∀ i j, (fun v => C.IsPrimeAbsMemPred v i j) ∈ 𝓜) ∧ ∀ γ ∈ U.Γ, (∀ v ∈ C.W, ∀ k, C.B k (complexAnalyticDef_36 γ v) = C.B k v) ∧
          ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω, C.IsPrimeAbsMemPred (complexAnalyticDef_36 γ v) = ε • (complexAnalyticDef_30 ℂ γ * C.IsPrimeAbsMemPred v)
def IsComplexAnalyticEqPred298 : Prop := IsComplexAnalyticEqPred162 → IsDetDerivNeZeroPred → MatrixLinearNs996 → IsDetDerivInjExistsPred
def IsAnalyticAbsExistsPred4 : Prop := ∀ (G : ℕ) (m κ : Type) [Fintype m] [Fintype κ] (U : MatrixLinearNs1134 G m) (δ : complexAnalyticDef_90 G → ℂ) (ψ : complexAnalyticDef_90 G → κ → ℂ),
  AnalyticOnNhd ℂ δ U.Ω → AnalyticOnNhd ℂ ψ {v ∈ U.Ω | δ v ≠ 0} →
    (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, δ v ≠ 0 → δ (complexAnalyticDef_36 γ v) = δ v ∧ ψ (complexAnalyticDef_36 γ v) = ψ v) →
    ∃ U' : MatrixLinearNs1134 G (m ⊕ Option κ), U'.Γ = U.Γ ∧ U'.Ω = {v ∈ U.Ω | δ v ≠ 0} ∧
      U'.x = fun v => Sum.elim (U.x v) fun o => o.elim (δ v)⁻¹ (ψ v)
def DiffOnDiffAnalyticStruct : Prop := ∀ (κ : Type) [Fintype κ] (f : (κ → ℂ) → ℂ) (D : Set (κ → ℂ)), IsOpen D → DifferentiableOn ℂ f D →
  AnalyticOnNhd ℂ f D
def IsAnalyticAbsExistsPred6 : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : MatrixLinearNs1134 G m) v1 (C : ComplexAnalyticNs122 U v1) (δ : complexAnalyticDef_90 G → ℂ),
  AnalyticOnNhd ℂ δ U.Ω → C.W = {v ∈ U.Ω | δ v ≠ 0} → ComplexAnalyticNs22 C.W (fun v p => U.x v (C.f p)) δ →
    (∀ γ ∈ U.Γ, ∀ v ∈ C.W, δ (complexAnalyticDef_36 γ v) = δ v ∧ ∀ k, C.B k (complexAnalyticDef_36 γ v) = C.B k v) →
    ∃ (n : ℕ) (U' : MatrixLinearNs1134 G (Fin n)) (C' : ComplexAnalyticNs122 U' v1) (ι : m → Fin n), U'.Γ = U.Γ ∧ U'.Ω = C.W ∧ C'.W = C.W ∧
      C'.μ = C.μ ∧ C'.IsPrimeAbsMemPred = C.IsPrimeAbsMemPred ∧ C'.f = ι ∘ C.f ∧ (∀ v j, U'.x v (ι j) = U.x v j) ∧
      ∀ k i j, ∃ l, ∀ v, C'.B k v i j = U'.x v l
def IsComplexAnalyticEqPred96 : Prop := MatrixLinearNs996 → IsAnalyticAbsExistsPred4 → IsAnalyticAbsExistsPred6
def IsDerivInjExistsPred6 : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : MatrixLinearNs1134 G m) (f : complexAnalyticDef_106 G → m), IsPreconnected U.Ω →
  (∃ v1 ∈ U.Ω, Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1)) →
    (∀ j, ComplexAnalyticNs22 U.Ω (fun v p => U.x v (f p)) fun v => U.x v j) → ∃ P, IsMvpolyPolyPrimeEqPred U P
def IsComplexAnalyticEqPred102 : Prop := MvpolyPolyIdealStruct116 → DerivInjStruct → MatrixLinearNs1124 → IsDerivInjExistsPred6
def IsComplexAnalyticExistsPred46 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∀ r (c₀ : tensorLiouvilleDef_74 g r M), ∃ L, 0 < L ∧ M ∣ L ∧ ∃ 𝒞 : Set (ComplexAnalyticNs30 g r M L c₀), 𝒞.Finite ∧
  ∀ v ∈ MatrixLinearNs1970 g r, co M (sym v) c₀ ≠ 0 → ∃ X ∈ 𝒞, v ∈ X.U.Ω
def IsComplexAnalyticEqPred194 : Prop := IsAbelianHeightsLtPred4 → OptimalSubvarieties.WittSubspaceNs1172 → ConvexMeasureNs1604 → IsComplexAnalyticEqPred322 → IsZmodEqPred → IsDerivInjExistsPred8 → IsDerivInjAbsExistsPred → IsDetExistsPred4 → IsDetExistsPred28 → IsDetDerivInjExistsPred → IsAnalyticAbsExistsPred6 → IsDerivInjExistsPred6 → IsComplexAnalyticExistsPred46

end OptimalSubvarieties.MatrixLinearNs1428
