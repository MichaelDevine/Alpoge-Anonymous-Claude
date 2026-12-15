import Proofs.ConvexMeasure.AMatrixLinearEq
import Proofs.ConvexMeasure.ACoreArithmeticNs146
import Proofs.ConvexMeasure.ZConvexMeasureNs106

set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs2250.V
open MvPolynomial Filter Topology Classical DynamicalSetting PolynomialRingsNs2250.A Metric
open Function (Injective)
open Module (finrank)

def CoreArithmeticNs1934 {ι : Type} (T : Set (ι → ℂ)) : Set (ι → ℂ) := {x | ∀ P : CoreArithmeticNs226 ι, (∀ y ∈ T, eval y P = 0) → eval x P = 0}
def IsComplexAnalyticEqZeroPred {ι : Type} {n : ℕ} (Z : Set (ι → ℂ)) (c : Fin n → ι) : Prop := ∀ A : CoreArithmeticNs226 (Fin n), (∀ x ∈ Z, eval (x ∘ c) A = 0) → A = 0
def IsCardExistsPred108 : Prop := ∀ (ι : Type) [Fintype ι] (Z : Set (ι → ℂ)), (∀ n (c : Fin n → ι), IsComplexAnalyticEqZeroPred Z c → n ≤ dim Z) ∧ (Z.Nonempty → ∃ c : Fin (dim Z) → ι, IsComplexAnalyticEqZeroPred Z c) ∧
  (∀ Z', Z' ⊆ CoreArithmeticNs1934 Z → dim Z' ≤ dim Z) ∧ (∀ p : Ideal (CoreArithmeticNs226 ι), p.IsPrime → (∀ P, P ∈ p ↔ ∀ x ∈ Z, eval x P = 0) → ConvexMeasureNs106 p (dim Z)) ∧
  ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (y : ι → Ω), (∀ P : CoreArithmeticNs226 ι, aeval y P = 0 ↔ ∀ x ∈ Z, eval x P = 0) → ArtinGaloisNs3042.mvpoly_poly_eq_lem_4 ℂ (Set.range y) = dim Z
def ComplexAnalyticStruct2 : Prop := ∀ (ι Ω : Type) [Fintype ι] [Field Ω] [Algebra ℂ Ω] (Z : Set (ι → ℂ)) (y : ι → Ω), y ≠ 0 → (∀ x ∈ Z, ∀ c : ℂ, c ≠ 0 → c • x ∈ Z) →
  (∀ e (P : CoreArithmeticNs226 ι), P.IsHomogeneous e → (aeval y P = 0 ↔ ∀ x ∈ Z, eval x P = 0)) → ArtinGaloisNs3042.mvpoly_poly_eq_lem_4 ℂ (ArtinGaloisNs3042.linear_recurrence_le_lem y) + 1 = dim Z
def IsPolynomialRingsEqPred1054 (P : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E], Prop) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E], P E
def IsDiffAnalyticSubmoduleNeZeroPred : Prop := IsPolynomialRingsEqPred1054 fun E _ _ _ => (IsPolynomialRingsEqPred1054 fun F _ _ _ => ∀ f : E → F, Differentiable ℂ f → AnalyticOnNhd ℂ f Set.univ) ∧ ∀ f : E → ℂ, Differentiable ℂ f →
  (f ≠ 0 → Dense {x | f x ≠ 0}) ∧ ∀ (M : AddSubgroup E) x, (∀ v ∈ M, ∀ n : ℕ, ((n : ℂ) + 1)⁻¹ • v ∈ M) → (∀ v ∈ M, f (x + v) = 0) →
    ∀ v ∈ Submodule.span ℂ (M : Set E), f (x + v) = 0
def artinGaloisDef_56 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F) (p : E) : ℕ :=
  finrank ℂ (LinearMap.range (fderiv ℂ f p).toLinearMap)
def IsDiffDerivInjEventuallyPred : Prop := IsPolynomialRingsEqPred1054 fun E _ _ _ => IsPolynomialRingsEqPred1054 fun F _ _ _ => ∀ f : E → F, Differentiable ℂ f → ∃ (p : E) (π : F →L[ℂ] Fin (artinGaloisDef_56 f p) → ℂ) (h : (Fin (artinGaloisDef_56 f p) → ℂ) → F),
  AnalyticAt ℂ h (π (f p)) ∧ (∀ᶠ x in 𝓝 p, f x = h (π (f x))) ∧ ((∀ᶠ x in 𝓝 p, f x = f p → x = p) → Injective (fderiv ℂ f p))
def IsDiffLePred : Prop := IsPolynomialRingsEqPred1054 fun E _ _ _ => ∀ (ι : Type) [Fintype ι] (f : E → ι → ℂ), Differentiable ℂ f → ∀ p, artinGaloisDef_56 f p ≤ dim (Set.range f)
def PolynomialRingsNs410 {X ι : Type} (f : X → ι → ℂ) (g : X → ℂ) : Prop := ∃ Q : Polynomial (CoreArithmeticNs226 ι), (∀ x, Q.eval₂ (eval (f x)) (g x) = 0) ∧ ∃ x, Q.map (eval (f x)) ≠ 0
def IsIdealDiffPrimeIffPred : Prop := IsPolynomialRingsEqPred1054 fun E _ _ _ => ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (f : E → ι → ℂ) (w : E → κ → ℂ), Differentiable ℂ f → Differentiable ℂ w →
  (∃ p : Ideal (CoreArithmeticNs226 ι), p.IsPrime ∧ ∀ P, P ∈ p ↔ ∀ x, eval (f x) P = 0) ∧ ((∀ k, PolynomialRingsNs410 f (w · k)) → dim (Set.range w) ≤ dim (Set.range f)) ∧
  dim (Set.range fun x => Sum.elim (f x) (w x)) ≤ dim (Set.range f) + Fintype.card κ ∧
  (dim (Set.range fun x => Sum.elim (f x) (w x)) ≤ dim (Set.range f) → ∀ k, PolynomialRingsNs410 f (w · k)) ∧
  ∀ k, PolynomialRingsNs410 f (w · k) → (∃ x, w x k ≠ 0) → ∃ P : CoreArithmeticNs226 ι, (∃ x, eval (f x) P ≠ 0) ∧ ∀ x, w x k = 0 → eval (f x) P = 0
def PolynomialRingsStruct452 : Prop := IsPolynomialRingsEqPred1054 fun E _ _ _ => ∀ (ι : Type) [Fintype ι] (p : Ideal (CoreArithmeticNs226 ι)), ConvexMeasureNs106 p (finrank ℂ E) → ∃ w ∉ p, ∀ (γ : E → ι → ℂ) z, AnalyticAt ℂ γ z →
  (∀ᶠ u in 𝓝 z, γ u ∈ IsMvpolyPolyIdealLePred6 p) → Injective (fderiv ℂ γ z) → eval (γ z) w ≠ 0 → map γ (𝓝 z) = 𝓝[IsMvpolyPolyIdealLePred6 p] γ z

abbrev ComplexAnalyticNs18 (g : ℕ) := Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)
abbrev MatrixLinearNs2444 {g : ℕ} (b : ComplexAnalyticNs18 g) : Submodule ℤ (Fin g → ℂ) := .span ℤ (Set.range b)
section core_arithmetic_eq_lem_17954
variable {g : ℕ} {τ ι : Type} [Fintype τ] [Fintype ι] (b : ComplexAnalyticNs18 g) (χ : ι → τ → ℤ) (Ψ : (Fin g → ℂ) × (τ → ℂ) → ι → ℂ)
def CoreArithmeticNs2718 (l : Fin g → ℂ) (a : (Fin g → ℂ) →ᵃ[ℂ] τ → ℂ) : Prop := ∀ z u, Ψ (z + l, u + a z) = Ψ (z, u)
structure SchemesCurvesNs872 : Prop where
  artin_galois_prop_lem_1672 : Differentiable ℂ Ψ
  norm_le_of_matrix_abs_lem_2 : ∀ z u s i, Ψ (z, u + s) i = Complex.exp (∑ j, χ i j * s j) * Ψ (z, u) i
  convex_measure_exists_lem_240 : ∀ l ∈ MatrixLinearNs2444 b, ∃ a, CoreArithmeticNs2718 Ψ l a
def AbelianHeightsNs314 (x : ι → ℂ) : Prop := ∀ z (w : τ → ℝ), (∀ i, Ψ (z, 0) i ≠ 0 → ∑ j, χ i j * w j ≤ 0) → (∀ i, x i ≠ 0 → 0 ≤ ∑ j, χ i j * w j) → w = 0
end core_arithmetic_eq_lem_17954
def IsPolynomialRingsEqPred1400 (P : ∀ {g : ℕ} {τ ι : Type} [Fintype τ] [Fintype ι], ComplexAnalyticNs18 g → (ι → τ → ℤ) → ((Fin g → ℂ) × (τ → ℂ) → ι → ℂ) → Prop) : Prop :=
  ∀ g (τ ι : Type) [Fintype τ] [Fintype ι] (b : ComplexAnalyticNs18 g) (χ : ι → τ → ℤ) Ψ, SchemesCurvesNs872 b χ Ψ → P b χ Ψ
def IsLinIndepExistsPred20 : Prop := ∀ g (τ ι : Type) (b : ComplexAnalyticNs18 g) (Ψ : (Fin g → ℂ) × (τ → ℂ) → ι → ℂ), (∀ l, ∃ a, CoreArithmeticNs2718 Ψ (b l) a) → ∀ l ∈ MatrixLinearNs2444 b, ∃ a, CoreArithmeticNs2718 Ψ l a
def IsTotDegNormExistsPred : Prop := IsPolynomialRingsEqPred1400 fun {_ _ ι _ _} _ _ Ψ => ∀ p, ∃ R > (0 : ℝ), ∃ C : ℕ, ∀ (P : CoreArithmeticNs226 ι) (M : ℝ), (∀ x ∈ closedBall p R, ‖eval (Ψ x) P‖ ≤ M) →
  ∀ x ∈ ball p (3 * R), ‖eval (Ψ x) P‖ ≤ 2 ^ (C * P.totalDegree) * M
def IsComplexAnalyticExistsPred80 : Prop := IsPolynomialRingsEqPred1400 fun _ _ Ψ => ∃ p, dim (Set.range Ψ) ≤ artinGaloisDef_56 Ψ p
def IsComplexAnalyticEqPred274 : Prop := IsCardExistsPred108 → IsDiffAnalyticSubmoduleNeZeroPred → IsDiffDerivInjEventuallyPred → IsTotDegNormExistsPred → IsComplexAnalyticExistsPred80
def IsDerivInjExistsPred4 : Prop := IsPolynomialRingsEqPred1400 fun {_ τ _ _ _} b χ Ψ => ∀ p₀, Injective (fderiv ℂ Ψ p₀) → ∃ (J : _ → Unit → ℂ) (m : Unit → τ → ℤ),
  SchemesCurvesNs872 b (Sum.elim χ m) (fun p => Sum.elim (Ψ p) (J p)) ∧ J p₀ () ≠ 0 ∧ ∀ p, J p () ≠ 0 → Injective (fderiv ℂ Ψ p)
def IsCompactEventuallyPred : Prop := IsPolynomialRingsEqPred1400 fun b χ Ψ => ∀ x, AbelianHeightsNs314 χ Ψ x → (x ∈ closure (Set.range Ψ) → x ∈ Set.range Ψ) ∧ ∃ K, IsCompact K ∧ ∀ᶠ x' in 𝓝 x, ∀ z u, Ψ (z, u) = x' →
  ∃ l ∈ MatrixLinearNs2444 b, ∃ a, CoreArithmeticNs2718 Ψ l a ∧ (z + l, u + a z) ∈ K
def IsCardExistsPred62 : Prop := IsPolynomialRingsEqPred1400 fun {g τ _ _ _} _ χ Ψ => dim (Set.range Ψ) = g + Fintype.card τ → (∃ x ∈ CoreArithmeticNs1934 (Set.range Ψ), AbelianHeightsNs314 χ Ψ x) → CoreArithmeticNs1934 (Set.range Ψ) ⊆ closure (Set.range Ψ)
def IsComplexAnalyticEqPred48 : Prop := IsCardExistsPred108 → IsDiffAnalyticSubmoduleNeZeroPred → IsIdealDiffPrimeIffPred → PolynomialRingsStruct452 → IsComplexAnalyticExistsPred80 → IsDerivInjExistsPred4 → IsCompactEventuallyPred → Z.IsConvexMeasureExistsPred152 → IsCardExistsPred62
def IsInjExistsPred22 : Prop := ∀ g (b : ComplexAnalyticNs18 g) (ψ : (Fin g → ℂ) →ₗ[ℝ] Fin g → ℂ), Injective ψ → (∀ l ∈ MatrixLinearNs2444 b, ψ l ∈ MatrixLinearNs2444 b) → ∃ N : ℕ, 0 < N ∧ ∀ z, ψ z ∈ MatrixLinearNs2444 b → N • z ∈ MatrixLinearNs2444 b
def IsSubmoduleSumExistsPred4 : Prop := ∀ t (L : Submodule ℂ (Fin t → ℂ)), ∃ (r N : ℕ) (n m : Fin r → Fin t → ℤ), 0 < N ∧ (∀ k k', ∑ j, n k j * m k' j = if k = k' then (N : ℤ) else 0) ∧
  (∀ k, ∀ s ∈ L, ∑ j, n k j * s j = 0) ∧ ∀ s : Fin t → ℂ, (∀ k, ∑ j, n k j * s j = 0) → ∀ n' : Fin t → ℤ, (∀ s' ∈ L, ∑ j, n' j * s' j = 0) → ∑ j, n' j * s j = 0
def SubmoduleSumStruct6 : Prop := ∀ t (ι : Type) [Fintype ι] (χ : ι → Fin t → ℤ) (x : ι → ℂ) (L : Submodule ℂ (Fin t → ℂ)) (s : Fin t → ℂ),
  (∀ n : Fin t → ℤ, (∀ s' ∈ L, ∑ j, n j * s' j = 0) → ∑ j, n j * s j = 0) → let e := fun (s : Fin t → ℂ) i => Complex.exp (∑ j, χ i j * s j) * x i; e s ∈ CoreArithmeticNs1934 (e '' L)

def ComplexAnalyticStruct12 : Prop := ∀ (ι : Type) [Fintype ι] d (F : ι → CoreArithmeticNs226 ι), 0 < d → (∀ i, (F i).IsHomogeneous d) → (∀ x, ev F x = 0 → x = 0) →
  (bind₁ F : CoreArithmeticNs226 ι →ₐ[ℂ] CoreArithmeticNs226 ι).toRingHom.IsIntegral ∧ ∀ x ≠ 0, ∀ᶠ x' in 𝓝 x, (∃ c : ℂ, ev F x' = c • ev F x) → ∃ c : ℂ, x' = c • x
def IsPolynomialRingsLePred174 : Prop := ∀ (ι κ : Type) [Fintype κ] (w : ι → κ) (Q : Ideal (CoreArithmeticNs226 ι)), Q.IsPrime → ∃ Q' : Ideal (CoreArithmeticNs226 ι), Q'.IsPrime ∧
  ∀ P, P ∈ Q' ↔ ∀ c : κ → ℂ, (∀ k, c k ≠ 0) → bind₁ (fun i => C (c (w i)) * X i) P ∈ Q
def ArtinGaloisNs636 {R : Type} [CommRing R] (φ : R →+* R) : Prop := ∀ P Q : Ideal R, P.IsPrime → Q.IsPrime → Q ≤ P.comap φ → ∃ P' ≤ P, P'.IsPrime ∧ P'.comap φ = Q
def MatrixLinearNs2598 : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] (φ : R →ₐ[ℂ] R), φ.toRingHom.IsIntegral →
  ∃ (R' : Type) (_ : CommRing R') (_ : Algebra ℂ R') (i : R →ₐ[ℂ] R') (φ' : R' →+* R'), Algebra.FiniteType ℂ R' ∧ Injective i ∧ i.toRingHom.IsIntegral ∧
    (∀ x, φ' (i x) = i (φ x)) ∧ ArtinGaloisNs636 φ'
def MatrixLinearNs2128 {X : Type} (f : X → X) (x : X) : Prop := ∃ a b, a < b ∧ f^[b] x = f^[a] x
def CoreArithmeticNs2920 : Prop := ∀ (A R : Type) [CommRing A] [CommRing R] [IsNoetherianRing R] (j : A →+* R) (ψ : A →+* A) (φ : R →+* R) (m : Ideal A) (P : Ideal R),
  ψ.IsIntegral → (∀ x, φ (j x) = j (ψ x)) → ArtinGaloisNs636 φ → m.IsMaximal → MatrixLinearNs2128 (Ideal.comap ψ) m → P ∈ (m.map j).minimalPrimes → MatrixLinearNs2128 (Ideal.comap φ) P
def IdealPrimeStruct62 : Prop := ∀ (κ R : Type) [Fintype κ] [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] (φ : R →ₐ[ℂ] R) (j : CoreArithmeticNs226 κ →ₐ[ℂ] R) (θ : κ → CoreArithmeticNs226 κ)
  (Q : Ideal R), φ.toRingHom.IsIntegral → (bind₁ θ : CoreArithmeticNs226 κ →ₐ[ℂ] CoreArithmeticNs226 κ).toRingHom.IsIntegral → (∀ x, φ (j x) = j (bind₁ θ x)) → Q ∈ ((Q.comap j).map j).minimalPrimes →
  (∃ᶠ s in gen (Q.comap j), MatrixLinearNs2128 (ev θ) s) → ∀ a ∉ Q, ∃ P : Ideal R, P.IsPrime ∧ Q ≤ P ∧ a ∉ P ∧ MatrixLinearNs2128 (Ideal.comap φ) P
def IsComplexAnalyticEqPred192 : Prop := IdealClosedMatrixStruct → MatrixLinearNs1186 → MatrixLinearNs2598 → CoreArithmeticNs2920 → IdealPrimeStruct62
def IdealPrimeStruct14 : Prop := ∀ (ι : Type) [Fintype ι] d (F : ι → CoreArithmeticNs226 ι) (p : Ideal (CoreArithmeticNs226 ι)), 2 ≤ d → (∀ i, (F i).IsHomogeneous d) → (∀ x, ev F x = 0 → x = 0) → p.IsPrime →
  (∀ x ∈ IsMvpolyPolyIdealLePred6 p, ∀ c : ℂ, c • x ∈ IsMvpolyPolyIdealLePred6 p) → p.comap (bind₁ F) = p → ∃ᶠ x in gen p, ∃ π > 0, ∃ c : ℂ, (ev F)^[π] x = c • x
def IsIdealPrimeAbsExistsPred : Prop := ∀ N d (f : PolynomialRingsNs582 ℂ N d) (p : Ideal (CoreArithmeticNs226 (Fin (N + 1)))), 2 ≤ d → p.IsPrime → MatrixLinearNs2128 (Ideal.comap (bind₁ f.F)) p → ∀ A ∉ p,
  ∃ x ∈ f.IsAbsExistsPred370, eval x A ≠ 0 ∧ x ∈ CoreArithmeticNs1934 {y | ∃ c : ℂ, c ≠ 0 ∧ c • y ∈ IsMvpolyPolyIdealLePred6 p}
def IsComplexAnalyticEqPred152 : Prop := IdealClosedMatrixStruct → MatrixLinearNs1186 → IsPolynomialRingsLePred174 → IdealPrimeStruct14 → IsIdealPrimeAbsExistsPred
def IsIdealPrimeEqZeroPred : Prop := ∀ N M (Γ Z : Set (Fin (N + 1) ⊕ Fin (M + 1) → ℂ)) S, IsArtinGaloisNeZeroPred Γ → SchemesCurvesPointsNs S → Maximal (fun Z' => IsArtinGaloisNeZeroPred Z' ∧ Z' ⊆ Γ ∧ ∀ p ∈ Z', p ∘ Sum.inr ∈ S) Z →
  ∀ Q : Ideal (CoreArithmeticNs226 _), Q.IsPrime → (∀ P, (∀ x ∈ Γ, eval x P = 0) → P ∈ Q) → (∀ P, (∀ x ∈ S, eval x P = 0) → rename Sum.inr P ∈ Q) → (∀ P ∈ Q, ∀ x ∈ Z, eval x P = 0) →
    ∀ P, (∀ x ∈ Z, eval x P = 0) → P ∈ Q
def IsPrimeInjExistsPred : Prop := ∀ N d (f : PolynomialRingsNs582 ℂ N d) Y, 2 ≤ d → SchemesCurvesPointsNs Y → (IsMvpolyPolyEqZeroPred34 f.IsAbsExistsPred370 Y → IsMvpolyPolyEqZeroPred34 {x | MatrixLinearNs2128 f.matrix_linear_exists_lem_20 x} Y) ∧
  ∀ n, IsMvpolyPolyEqZeroPred34 f.IsAbsExistsPred370 (CoreArithmeticNs1934 (f.matrix_linear_exists_lem_20^[n] '' Y)) → IsMvpolyPolyEqZeroPred34 f.IsAbsExistsPred370 Y
def IdealSubmodulePrimeStruct2 : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [Algebra ℂ R] (L : Submodule ℂ R) n (G : Fin n → R), ∃ h : Fin n → R, (∀ i, h i ∈ L) ∧
  ∀ P : Ideal R, P.IsPrime → (∀ i, G i + h i ∈ P) → (∃ x ∈ L, x ∉ P) → n ≤ P.height
def IsComplexAnalyticEqPred : Prop := IdealSubmodulePrimeStruct2 → IsConvexMeasureEventuallyPred16
end PolynomialRingsNs2250.V
