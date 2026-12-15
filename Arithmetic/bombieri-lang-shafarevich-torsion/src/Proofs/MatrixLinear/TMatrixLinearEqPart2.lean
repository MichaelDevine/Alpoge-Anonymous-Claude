import Proofs.MatrixLinear.TMatrixLinearExists
import Proofs.MatrixLinear.VHomContExistsPred12
import Proofs.PolynomialRings.ACoreArithmeticNs3204

set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs2250.T
open MvPolynomial MeasureTheory Filter Topology Classical DynamicalSetting PolynomialRingsNs2250.A IntermediateField Metric
open ArtinGaloisNs3042 (polyIdealPrimeDef mvpoly_poly_eq_lem_4 linear_recurrence_le_lem)
open Complex (exp I)
open Module (finrank)
open Function (Injective)
open scoped ComplexOrder Matrix

abbrev matrix_linear_eq_lem_2250 {α β γ : Type} (x : α × β → γ) : α → β → γ := Function.curry x
def matrix_linear_eq_lem_128 {κ : Type} [Fintype κ] [DecidableEq κ] {g : ℕ} (v : (κ → ℂ) → Fin g → ℂ) (z : κ → ℂ) : Matrix κ (Fin g) ℂ := fun a i => fderiv ℂ v z (Pi.single a 1) i
section
variable {M D : ℕ} {θ : PolynomialRingsNs582 ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : Homogeneous2 θ B)
def MatrixLinearNs2194 : Set (Fin (M + 1) → ℂ) := {x | ∃ z, ∃ c : ℂ, x = c • matrixLinearDef_184 H z}
def idealSumDef {R : Type} [Zero R] (J : Finset (Fin H.t)) (x : Fin (M + 1) → R) : Fin (M + 1) → R := fun i => if ∀ j ∉ J, H.χ i j = 0 then x i else 0
def tensorPower {R : Type} [Zero R] (m : Fin H.t → ℤ) (x : Fin (M + 1) → R) : Fin (M + 1) → R := fun i => if H.χ i = m then x i else 0
def matrixLinearDef_900 (j : Fin H.t) (x : Fin (M + 1) → ℂ) : ℝ := Real.log ‖tensorPower H (Pi.single j 1) x‖ - Real.log ‖tensorPower H 0 x‖
def MatrixLinearNs2466 (L : Submodule ℂ (V.V H)) : Prop := L.restrictScalars ℝ ≤ .span ℝ ((L : Set _) ∩ polynomial_rings_ne_zero_of_matrix_abs_lem H)
def IsIdealMemPred2 (e : V.V H →ₗ[ℂ] V.V H) : Prop := ∀ l ∈ polynomial_rings_ne_zero_of_matrix_abs_lem H, e l ∈ polynomial_rings_ne_zero_of_matrix_abs_lem H
def PolynomialRingsNs1906 (p : Ideal (CoreArithmeticNs226 (Fin (M + 1)))) (r : ℕ) : Prop := ConvexMeasureNs106 p r ∧ ∃ i, ∀ x ∈ IsMvpolyPolyIdealLePred6 p, x ∈ MatrixLinearNs2194 H ∧ x i = 1
def CoreArithmeticNs3580 (o : V.V H) (p : Ideal (CoreArithmeticNs226 (Fin (M + 1)))) (k : Fin (M + 1)) : Set (Fin 3 × Fin (M + 1) → ℂ) :=
  {x | matrix_linear_eq_lem_2250 x ∈ abelian_heights_lt_lem_46 H o ∧ matrix_linear_eq_lem_2250 x 0 ∈ IsMvpolyPolyIdealLePred6 p ∧ matrix_linear_eq_lem_2250 x 1 ∈ IsMvpolyPolyIdealLePred6 p ∧ x (2, k) = 1}
def SchemesCurvesNs922 {κ : Type} [Fintype κ] (U : Set (κ → ℂ)) (γ : (κ → ℂ) → Fin (M + 1) → ℂ) (v : (κ → ℂ) → V.V H) (a : (κ → ℂ) → ℂ) : Prop :=
  AnalyticOnNhd ℂ v U ∧ AnalyticOnNhd ℂ a U ∧ ∀ z ∈ U, a z ≠ 0 ∧ γ z = a z • matrixLinearDef_184 H (v z)
structure MatrixLinearNs1586 (A : ArtinGaloisNs1916) {Ω : Type} [Field Ω] [Algebra ℂ Ω] (x : Fin (M + 1) → Ω) (o : Fin (M + 1)) (e : Fin H.t → Fin (M + 1)) : Prop where
  ho : H.χ o = 0 ∧ x o = 1
  he : ∀ j, H.χ (e j) = Pi.single j 1 ∧ x (e j) ≠ 0
  sub : ∀ y ∈ IsMvpolyPolyIdealLePred6 (polyIdealPrimeDef ℂ x), y ∈ B ∧ ((∀ j, y (e j) ≠ 0) → ∃ p, ∃ c : ℂ, y = c • H.Φ p)
  small : ∀ ε > 0, ∃ᶠ y in gen (polyIdealPrimeDef ℂ x), complexAnalyticDef_2 A (combinatoricsGraphDef_36 θ) y < ε
end
abbrev idealDef_4 (A : ArtinGaloisNs1916) {M D : ℕ} (θ : PolynomialRingsNs582 ℂ M D) {ι : Type} (p : Ideal (CoreArithmeticNs226 ι)) (s : Fin (M + 1) → CoreArithmeticNs226 ι) := matrix_linear_le_lem_2338 A p (fun _ : Unit => combinatoricsGraphDef_36 θ) fun _ => s
def ComplexAnalyticNs36 (P : ∀ {M D : ℕ} {θ : PolynomialRingsNs582 ℂ M D} {B : Set (Fin (M + 1) → ℂ)}, Homogeneous2 θ B → Prop) : Prop := IsMatrixLinearLePred62 fun H => Std H → P H
def IsMatrixLinearPropPred94 (P : ∀ {M D : ℕ} {θ : PolynomialRingsNs582 ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : Homogeneous2 θ B), ArtinGaloisNs1916 → ∀ {Ω : Type} [Field Ω] [Algebra ℂ Ω],
    (Fin (M + 1) → Ω) → (Fin H.t → Fin (M + 1)) → Prop) : Prop :=
  ComplexAnalyticNs36 fun H => ∀ A (Ω : Type) [Field Ω] [Algebra ℂ Ω] (x : _ → Ω) o e, MatrixLinearNs1586 H A x o e → P H A x e

def IsDiffCompactExistsPred : Prop := ComplexAnalyticNs36 fun H => Differentiable ℂ (matrixLinearDef_184 H) ∧ (∀ z u, tensorPower H 0 (H.Φ (z, u)) = matrixLinearDef_184 H z ∧ ∀ j, tensorPower H (Pi.single j 1) (H.Φ (z, u)) ≠ 0) ∧
  (∀ l ∈ polynomial_rings_ne_zero_of_matrix_abs_lem H, ∃ b : V.V H →ᵃ[ℂ] ℂ, ∀ z, matrixLinearDef_184 H (z + l) = exp (b z) • matrixLinearDef_184 H z) ∧ (∀ z z' u (c : ℂ), matrixLinearDef_184 H z' = c • matrixLinearDef_184 H z → ∃ u', H.Φ (z', u') = c • H.Φ (z, u)) ∧
  (∃ Γ : Set ((V.V H × V.U H) →ᵃ[ℂ] V.V H × V.U H), Γ.Countable ∧ ∀ p p' (c : ℂ), H.Φ p' = c • H.Φ p → ∃ γ ∈ Γ, p' = γ p) ∧
  MatrixLinearNs2466 H ⊤ ∧ ∀ L, MatrixLinearNs2466 H L → ∃ K ⊆ (L : Set _), IsCompact K ∧ ∀ v ∈ L, ∃ l ∈ polynomial_rings_ne_zero_of_matrix_abs_lem H, v - l ∈ K
def IsMatrixLinearEqPred592 : Prop := V.IsDiffAbsExistsPred → IsDiffCompactExistsPred
def IsMatrixLinearExistsPred464 : Prop := ComplexAnalyticNs36 fun {_ D θ _} H => (∀ z, ∃ c : ℂ, c ≠ 0 ∧ θ.matrix_linear_exists_lem_20 (matrixLinearDef_184 H z) = c • matrixLinearDef_184 H (H.φ z)) ∧ ∀ A, let η := complexAnalyticDef_2 A (combinatoricsGraphDef_36 θ)
  (∀ J p, idealSumDef H J (H.Φ p) ≠ 0 ∧ η (idealSumDef H J (H.Φ p)) ≤ η (H.Φ p)) ∧ (∀ z, η (matrixLinearDef_184 H (H.φ z)) = D * η (matrixLinearDef_184 H z)) ∧ ∀ z u, η (matrixLinearDef_184 H z) ≤ η (H.Φ (z, u)) ∧
    ∀ u', ((∀ j, IsOfFinOrder (exp (u j - u' j))) → η (H.Φ (z, u)) = η (H.Φ (z, u'))) ∧ ∀ j, A.h ![1, exp (u j - u' j)] ≤ η (H.Φ (z, u)) + η (H.Φ (z, u'))
def IsMatrixLinearEqPred780 : Prop := IsIntegrableMatrixLogNeZeroPred → IsMatrixLinearExistsPred430 → V.IsDiffAbsExistsPred → IsMatrixLinearExistsPred464
def IsMatrixLinearExistsPred606 : Prop := ComplexAnalyticNs36 fun {_ D θ _} H => ∃ q, CoreArithmeticNs2110 q ∧ (∀ z, matrixLinearDef_1292 θ.F D (matrixLinearDef_184 H z) = q z) ∧ (∀ v ≠ 0, 0 < derivDef_60 q v) ∧
  ∀ v, Bornology.IsBounded (Set.range (H.φ^[·] v)) → v = 0
def IsMatrixLinearEqPred878 : Prop := ContClosedLogStruct → IsMatrixLinearExistsPred16 → V.IsContExistsPred12 → IsDiffCompactExistsPred → IsMatrixLinearExistsPred606
def IsAbsExistsPred54 : Prop := ComplexAnalyticNs36 fun {_ D _ _} H => ∃ (κ : V.V H → Fin H.t → ℝ) (c : ℝ), (∀ j, CoreArithmeticNs2110 (κ · j)) ∧ ∀ z, κ (H.φ z) = (D : ℝ) • κ z ∧ κ (I • z) = κ z ∧
  ∀ u j, |matrixLinearDef_900 H j (H.Φ (z, u)) - ((u j).re - κ z j)| ≤ c
def IsMatrixLinearEqPred996 : Prop := ContClosedLogStruct → IsMatrixLinearExistsPred16 → V.IsContExistsPred12 → V.IsDiffAbsExistsPred → IsDiffCompactExistsPred → IsAbsExistsPred54
def IsDiffContNormExistsPred : Prop := ComplexAnalyticNs36 fun H => ∃ ω : V.V H →ₗ[ℝ] V.V H →ₗ[ℝ] ℝ, (∀ v w, ω (I • v) (I • w) = ω v w) ∧ (∀ v ≠ 0, ω v (I • v) ≠ 0) ∧ ∀ l ∈ polynomial_rings_ne_zero_of_matrix_abs_lem H, ∀ l' ∈ polynomial_rings_ne_zero_of_matrix_abs_lem H, ∃ n : ℤ, ω l l' = n
def IsMatrixLinearEqPred978 : Prop := ContClosedLogStruct → IsDiffCompactExistsPred → IsMatrixLinearExistsPred606 → IsDiffContNormExistsPred
def IsSubmoduleAbsExistsPred28 : Prop := ComplexAnalyticNs36 fun {M _ _ _} H => ∀ r n (ψ : Fin n → (Fin r → ℂ) →ᵃ[ℂ] V.V H) (Λ : Set (Fin r → ℂ)), Submodule.span ℝ Λ = ⊤ → (∀ i, ∀ l ∈ Λ, (ψ i).linear l ∈ polynomial_rings_ne_zero_of_matrix_abs_lem H) →
  (∀ v, (∀ i, (ψ i).linear v = 0) → v = 0) → Closed2 Set.univ {x : Fin n × Fin (M + 1) → ℂ | ∃ (z : _) (c : Fin n → ℂ), ∀ i j, x (i, j) = c i * matrixLinearDef_184 H (ψ i z) j}
def IsMatrixLinearEqPred900 : Prop := IsDiffExistsPred10 → V.IsDiffLePred → IsDiffCompactExistsPred → IsSubmoduleAbsExistsPred28
def IsAbsEventuallyPred4 : Prop := ComplexAnalyticNs36 fun {M _ _ _} H => (∀ z₀ L, MatrixLinearNs2466 H L → Closed2 Set.univ {x | ∃ v ∈ L, ∃ c : ℂ, x = c • matrixLinearDef_184 H (z₀ + v)}) ∧ Closed2 Set.univ (MatrixLinearNs2194 H) ∧ ∀ e e', IsIdealMemPred2 H e → IsIdealMemPred2 H e' →
  Closed2 Set.univ {x : Fin 3 × Fin (M + 1) → ℂ | ∃ (z z' : _) (c : Fin 3 → ℂ), matrix_linear_eq_lem_2250 x = ![c 0 • matrixLinearDef_184 H z, c 1 • matrixLinearDef_184 H z', c 2 • matrixLinearDef_184 H (e z - e' z')]}
def IsMatrixLinearEqPred1792 : Prop := IsDiffCompactExistsPred → IsSubmoduleAbsExistsPred28 → IsAbsEventuallyPred4
def IsMatrixLinearEqPred1206 : Prop := V.IsDiffAbsExistsPred → IsMatrixLinearEqPred1328 → IsDiffCompactExistsPred → IsMatrixLinearExistsPred464 → IsMatrixLinearExistsPred606 → IsAbsEventuallyPred4 → IsMatrixLinearIffPred150
def IsPrimeExistsPred26 : Prop := ComplexAnalyticNs36 fun {M D θ B} H => CombinatoricsGraphNs618 H → ∀ τ : MatrixLinearNs34, ∃ (θ' : PolynomialRingsNs582 ℂ M D) (H' : Homogeneous2 θ' ((τ ∘ ·) '' B)) (o : _), θ'.F = absDef_436 τ θ.F ∧ Std H' ∧ MatrixLinearNs2194 H' = (τ ∘ ·) '' MatrixLinearNs2194 H ∧
  ∀ k, (matrixLinearDef_184 H 0 k ≠ 0 → matrixLinearDef_184 H' o k ≠ 0) ∧ ∀ p, p.IsPrime → CoreArithmeticNs3580 H' o (mvpolyPolyIdealDef_84 τ p) k = (τ ∘ ·) '' CoreArithmeticNs3580 H 0 p k
def IsMatrixLinearEqPred1748 : Prop := IsConvexMeasureIffPred22 → IsPolynomialRingsIffPred → IsDiffCompactExistsPred → IsMatrixLinearIffPred150 → IsPrimeExistsPred26
def IsMatrixLinearExistsPred482 : Prop := ComplexAnalyticNs36 fun {M _ _ _} H => ∀ k (γ : (Fin k → ℂ) → Fin (M + 1) → ℂ) s, AnalyticAt ℂ γ s → γ s ≠ 0 → (∀ᶠ z in 𝓝 s, γ z ∈ MatrixLinearNs2194 H) → ∃ v a, ∃ U ∈ 𝓝 s, SchemesCurvesNs922 H U γ v a
def IsMatrixLinearEqPred1702 : Prop := V.IsDiffAnalyticSubmoduleNeZeroPred → IsDiffCompactExistsPred → IsMatrixLinearExistsPred482
def IsMatrixLinearExistsPred194 : Prop := ComplexAnalyticNs36 fun {_ _ θ _} H => ∀ A, let η := fun z => complexAnalyticDef_2 A (combinatoricsGraphDef_36 θ) (matrixLinearDef_184 H z)
  (∃ c ≥ (0 : ℝ), ∀ z z', η (z - z') ≤ c * (η z + η z')) ∧ ∀ e, IsIdealMemPred2 H e → ∃ c ≥ (0 : ℝ), ∀ z, η (e z) ≤ c * η z + c
def IsMatrixLinearEqPred1448 : Prop := IsIntegrableMatrixLogNeZeroPred → submoduleMatrixDef → IsMatrixLinearExistsPred430 → PolySeparableInjStruct → IsDiffCompactExistsPred → IsMatrixLinearExistsPred464 → IsAbsEventuallyPred4 → IsMatrixLinearExistsPred194

def CoreArithmeticNs2332 : Prop := ComplexAnalyticNs36 fun {M D θ _} H => ∃ h : Matrix (Fin H.g) (Fin H.g) ℂ, h.PosDef ∧ Z.ConvexMeasureStruct96 fun {ι _} k Y => ∀ (J : Type) [Fintype J] [Nonempty J] (s : J → Fin (M + 1) → CoreArithmeticNs226 ι)
  (U : Set (Fin k → ℂ)) γ (v : J → _) (a : J → _), let u := fun i z => matrixLinearDef_1292 θ.F D (ev (s i) z); (∀ i, Z.MatrixLinearNs1324 Y (u i) ∧ SchemesCurvesNs922 H U (ev (s i) ∘ γ) (v i) (a i)) → Z.CoreArithmeticNs812 Y U γ →
    let ρ := fun z => K.coreArithmeticDef_1216 fun _ => ∑ i, matrix_linear_eq_lem_128 (v i) z * h * (matrix_linear_eq_lem_128 (v i) z)ᴴ; ContinuousOn ρ U ∧ (∀ z, 0 ≤ ρ z) ∧
      ∀ T ⊆ U, MeasurableSet T → (Z.MatrixLinearSizeNs Y fun (_ : Fin k) z => ∑ i, u i z) (γ '' T) = ∫⁻ z in T, .ofReal (ρ z)
def IsMatrixLinearEqPred1340 : Prop := ContClosedLogStruct → K.IsFinrankSubmoduleMatrixEqZeroPred → K.IsMatrixDerivMemPred → K.IsAnalyticMatrixLogIffPred → K.IsMatrixLinearSubsetPred4 → Z.MvpolyPolyTendstoStruct → Z.IsMeasurableAbsEqZeroPred → ArtinGaloisRelNs → IsMatrixLinearExistsPred606 → CoreArithmeticNs2332
def IsMatrixLinearExistsPred326 : Prop := IsMatrixLinearEqPred320 fun A _ _ _ _ _ p r C s => ContainsSpecialLinear p (sum_iff_lem_44 C s 0) → ∃ δ μ, CombinatoricsGraphNs838 (coreArithmeticDef_62 p (sum_iff_lem_44 C s 0)) r δ ∧ IsTendstoIdealEqPred A p (matrix_linear_le_lem_2338 A p C s) μ
def IsMatrixLinearEqPred1110 : Prop := IsConvexMeasureExistsPred56 → MatrixLinearNs2462 → K.IsMatrixLinearNeZeroPred4 → K.IsAnalyticMatrixLogIffPred → K.IsMatrixLinearSubsetPred4 → IsMatrixLinearExistsPred326
def IsMatrixLinearNeZeroPred34 : Prop := ComplexAnalyticNs36 fun {M _ θ _} H => CombinatoricsGraphNs618 H → ConvexMeasureStruct96 fun ι _ p _ => ∀ A (s : Fin (M + 1) → CoreArithmeticNs226 ι) o μ, (∀ x ∈ IsMvpolyPolyIdealLePred6 p, ev s x ∈ MatrixLinearNs2194 H ∧ ev s x o = 1) → ContainsSpecialLinear p s → (idealDef_4 A θ p s).NeBot →
  IsTendstoIdealEqPred A p (idealDef_4 A θ p s) μ → ∀ᵐ τ ∂A.P, ∀ O, IsOpen O → (O ∩ IsMvpolyPolyIdealLePred6 (mvpolyPolyIdealDef_84 τ p)).Nonempty → μ τ O ≠ 0
def IsMatrixLinearEqPred318 : Prop := IdealClosedMatrixStruct → IsConvexMeasureIffPred22 → IdealFinrankPrimeStruct → IsFinrankExistsPred134 → IsConvexMeasureExistsPred56 → IsPolynomialRingsNeZeroPred48 → Z.MvpolyPolyMatrixStruct36 → IsPolynomialRingsIffPred → IsPolynomialRingsExistsPred436 → IsMatrixExistsPred44 → IsDiffCompactExistsPred → IsPrimeExistsPred26 → IsMatrixLinearExistsPred482 → CoreArithmeticNs2332 → IsMatrixLinearNeZeroPred34
def IsDerivInjExistsPred2 : Prop := ComplexAnalyticNs36 fun H => ∀ p r o k, PolynomialRingsNs1906 H p r → matrixLinearDef_184 H o k ≠ 0 → ∃ (c : Fin r → ℂ) (e : ℝ) (γ v a : _), 0 < e ∧ Z.CoreArithmeticNs812 (IsMvpolyPolyIdealLePred6 p) (ball c e) γ ∧ SchemesCurvesNs922 H (ball c e) γ v a ∧
  ∀ s ∈ ball c e, Injective (fderiv ℂ v s) ∧ ∀ s' ∈ ball c e, matrixLinearDef_184 H (v s - v s' + o) k ≠ 0
def IsMatrixLinearEqPred1976 : Prop := IdealClosedMatrixStruct → IsPolynomialRingsExistsPred436 → IsDiffCompactExistsPred → IsMatrixLinearExistsPred482 → IsDerivInjExistsPred2
def IsDerivInjExistsPred : Prop := ComplexAnalyticNs36 fun {M _ _ _} H => ∀ p r o k, PolynomialRingsNs1906 H p r → matrixLinearDef_184 H o k ≠ 0 → ∃ (U : Set (Fin (r + r) → ℂ)) (Γ : _) (v : Fin 3 → _) (a : Fin 3 → _), K.WittSubspaceNs114 U Γ (CoreArithmeticNs3580 H o p k) ∧ IsConnected U ∧
  Set.InjOn Γ U ∧ (∀ z ∈ U, Injective (fderiv ℂ Γ z)) ∧ (∀ i, SchemesCurvesNs922 H U (fun z => matrix_linear_eq_lem_2250 (Γ z) i) (v i) (a i)) ∧
  (∃ z ∈ U, (matrix_linear_eq_lem_128 (v 2) z).rank ≤ r ∧ ∀ ξ, ξ ᵥ* matrix_linear_eq_lem_128 (v 0) z = 0 → ξ ᵥ* matrix_linear_eq_lem_128 (v 1) z = 0 → ξ = 0) ∧ ∀ g : CoreArithmeticNs226 (Fin (M + 1) ⊕ Fin (M + 1)),
    (∀ z ∈ U, eval (Sum.elim (matrix_linear_eq_lem_2250 (Γ z) 0) (matrix_linear_eq_lem_2250 (Γ z) 1)) g = 0) → ∀ x ∈ IsMvpolyPolyIdealLePred6 p, ∀ x' ∈ IsMvpolyPolyIdealLePred6 p, eval (Sum.elim x x') g = 0
def IsMatrixLinearEqPred1358 : Prop := V.IsDiffAnalyticSubmoduleNeZeroPred → IsDiffCompactExistsPred → IsDerivInjExistsPred2 → IsDerivInjExistsPred
def IsIdealFrequentlyPred2 : Prop := ComplexAnalyticNs36 fun {M _ _ _} H => ∀ p r k, PolynomialRingsNs1906 H p r → matrixLinearDef_184 H 0 k ≠ 0 → ∃ P : Ideal (CoreArithmeticNs226 (Fin 3 × Fin (M + 1))), ConvexMeasureNs106 P (r + r) ∧ IsMvpolyPolyIdealLePred6 P = CoreArithmeticNs3580 H 0 p k ∧
  ContainsSpecialLinear P (fun i : Fin (M + 1) × Fin (M + 1) => X (0, i.1) * X (1, i.2)) ∧ ∀ T : Set (Fin (M + 1) → ℂ), (∃ᶠ x in gen p, x ∈ T) → ∃ᶠ x in gen P, matrix_linear_eq_lem_2250 x 0 ∈ T ∧ matrix_linear_eq_lem_2250 x 1 ∈ T
def IsMatrixLinearEqPred1548 : Prop := IdealClosedMatrixStruct → MatrixLinearNs1186 → IsConvexMeasureExistsPred150 → IsPolynomialRingsIffPred → AbsStruct34 → IdealFinrankAnalyticStruct → IsPolynomialRingsIffPred22 → IsDiffCompactExistsPred → IsAbsEventuallyPred4 → IsDerivInjExistsPred → IsIdealFrequentlyPred2
def matrixLinearDef_1554 (b : ℕ) : Fin 2 ⊕ Fin b → Fin 3 := Sum.elim Fin.castSucc fun _ => 2
def IsIdealNeZeroPred : Prop := ComplexAnalyticNs36 fun {M D θ _} H => ∀ p r o k (P : Ideal (CoreArithmeticNs226 (Fin 3 × Fin (M + 1)))) (δ : ℕ → ℕ) (μ : Measure (Fin 3 × Fin (M + 1) → ℂ)), PolynomialRingsNs1906 H p r → matrixLinearDef_184 H o k ≠ 0 → ConvexMeasureNs106 P (r + r) → IsMvpolyPolyIdealLePred6 P = CoreArithmeticNs3580 H o p k →
  let u := fun i (z : Fin 3 × Fin (M + 1) → ℂ) => matrixLinearDef_1292 θ.F D (matrix_linear_eq_lem_2250 z i); (∀ i, Z.MatrixLinearNs1324 (IsMvpolyPolyIdealLePred6 P) (u i)) →
  (∀ b, (Z.MatrixLinearSizeNs (IsMvpolyPolyIdealLePred6 P) fun (_ : Fin (r + r)) z => ∑ i, u (matrixLinearDef_1554 b i) z) = δ b • μ) → ∃ c : ℝ, ∀ b : ℕ, δ b ≤ c * (b + 1) ^ r
def IsMatrixLinearEqPred1338 : Prop := IdealClosedMatrixStruct → IsPolynomialRingsIffPred → IdealFinrankAnalyticStruct → IsMatrixExistsPred44 → CoreArithmeticNs2332 → IsDerivInjExistsPred → IsIdealNeZeroPred
def IsIdealFrequentlyPred4 : Prop := ComplexAnalyticNs36 fun {M _ θ _} H => CombinatoricsGraphNs618 H → ∀ A p r k, PolynomialRingsNs1906 H p r → matrixLinearDef_184 H 0 k ≠ 0 → (∀ ε > 0, ∃ᶠ y in gen p, complexAnalyticDef_2 A (combinatoricsGraphDef_36 θ) y < ε) →
  ∃ Q : Ideal (CoreArithmeticNs226 (Fin (M + 1))), ∃ j ≤ r, ConvexMeasureNs106 Q j ∧ ∀ x ∈ CoreArithmeticNs3580 H 0 p k, matrix_linear_eq_lem_2250 x 2 ∈ IsMvpolyPolyIdealLePred6 Q
def IsMatrixLinearEqPred648 : Prop := IdealClosedMatrixStruct → IsConvexMeasureIffPred22 → IdealFinrankPrimeStruct → IsFinrankExistsPred134 → IsConvexMeasureExistsPred56 → IsMvpolyPolyMatrixEventuallyPred → IsPolynomialRingsNeZeroPred48 → IsMatrixLinearExistsPred430 → IsPolynomialRingsIffPred → IsMatrixLinearExistsPred326 → IsPrimeExistsPred26 → IsMatrixLinearExistsPred194 → IsIdealFrequentlyPred2 → IsIdealNeZeroPred → IsIdealFrequentlyPred4
def IsIdealFinrankSubmoduleFrequentlyPred : Prop := ComplexAnalyticNs36 fun {M _ _ _} H => ∀ p r k (Q : Ideal (CoreArithmeticNs226 (Fin (M + 1)))) j (S : Set (Fin (M + 1) → ℂ)), PolynomialRingsNs1906 H p r → matrixLinearDef_184 H 0 k ≠ 0 → j ≤ r → ConvexMeasureNs106 Q j → (∀ x ∈ CoreArithmeticNs3580 H 0 p k, matrix_linear_eq_lem_2250 x 2 ∈ IsMvpolyPolyIdealLePred6 Q) → SchemesCurvesPointsNs S → IsMvpolyPolyIdealLePred6 p ⊆ S →
  ∃ (z₀ : _) (L : Submodule ℂ (V.V H)), finrank ℂ L = r ∧ (∀ v ∈ L, matrixLinearDef_184 H (z₀ + v) ∈ S) ∧ ∃ᶠ y in gen p, y ∈ co ((matrixLinearDef_184 H <| z₀ + ·) '' L)
def IsMatrixLinearEqPred1840 : Prop := IdealClosedMatrixStruct → V.IsDiffAnalyticSubmoduleNeZeroPred → IdealFinrankAnalyticStruct → IsDiffCompactExistsPred → IsDerivInjExistsPred2 → IsIdealFinrankSubmoduleFrequentlyPred
def IsFinrankSubmoduleLePred : Prop := ComplexAnalyticNs36 fun {M _ _ _} H => ∀ (S : Set (Fin (M + 1) → ℂ)) z₀ (L : Submodule ℂ (V.V H)), SchemesCurvesPointsNs S → (∀ v ∈ L, matrixLinearDef_184 H (z₀ + v) ∈ S) → dim S ≤ finrank ℂ L + 1 → MatrixLinearNs2466 H L
def IsMatrixLinearEqPred28 : Prop := MvpolyPolyAnalyticStruct4 → V.IsCardExistsPred108 → V.IsDiffAnalyticSubmoduleNeZeroPred → V.IsDiffLePred → IsDiffCompactExistsPred → IsFinrankSubmoduleLePred
def IsMatrixLinearExistsPred116 : Prop := ComplexAnalyticNs36 fun {_ _ θ _} H => ∀ A z₀ L, MatrixLinearNs2466 H L → (∀ ε > 0, ∃ v ∈ L, complexAnalyticDef_2 A (combinatoricsGraphDef_36 θ) (matrixLinearDef_184 H (z₀ + v)) < ε) → ∃ v ∈ L, V.ArtinGaloisNs2632 H (z₀ + v)
def IsMatrixLinearEqPred562 : Prop := submoduleMatrixDef → IsMatrixLinearExistsPred430 → V.IsInjExistsPred22 → V.IsDiffAbsExistsPred → FinrankMeasurableSubmoduleStruct → IsMatrixLinearExistsPred464 → IsMatrixLinearExistsPred606 → IsDiffContNormExistsPred → IsMatrixLinearExistsPred194 → IsMatrixLinearExistsPred116
def IsFinrankSubmoduleAbsExistsPred10 : Prop := ComplexAnalyticNs36 fun {_ _ θ _} H => CombinatoricsGraphNs618 H → ∀ A S, S ⊆ MatrixLinearNs2194 H → SchemesCurvesPointsNs S → IsAbsLtPred16 A θ S →
  ∃ (z₀ : V.V H) (L : Submodule ℂ (V.V H)), V.ArtinGaloisNs2632 H z₀ ∧ MatrixLinearNs2466 H L ∧ dim S = finrank ℂ L + 1 ∧ S = co ((matrixLinearDef_184 H <| z₀ + ·) '' L)
def IsMatrixLinearEqPred1514 : Prop := IsMatrixLinearExistsPred430 → IsPolynomialRingsIffPred → IsMatrixLinearIffPred116 → IsAbsEventuallyPred4 → IsIdealFrequentlyPred4 → IsIdealFinrankSubmoduleFrequentlyPred → IsFinrankSubmoduleLePred → IsMatrixLinearExistsPred116 → IsFinrankSubmoduleAbsExistsPred10

def IsArtinGaloisExistsPred278 : Prop := IsMatrixLinearPropPred94 fun H _ _ _ _ x e => IsPolynomialRingsNeZeroPred2 (tensorPower H 0 x) ⊆ MatrixLinearNs2194 H ∧ ∀ i, WittSubspaceNs1056 (Set.range (tensorPower H 0 x)) {x i / ∏ j, x (e j) ^ H.χ i j}
def IsMatrixLinearEqPred1656 : Prop := IdealClosedMatrixStruct → MatrixLinearNs1186 → AbsStruct34 → IsMatrixLinearIffPred116 → IsDiffCompactExistsPred → IsAbsEventuallyPred4 → IsArtinGaloisExistsPred278
def IsMatrixLinearEventuallyPred12 : Prop := IsMatrixLinearPropPred94 fun {_ _ θ _} H A _ _ _ x _ => ∀ J, WittSubspaceNs1056 (Set.range (idealSumDef H J x)) (Set.range x) → ∀ ε > 0, ∃ δ > 0, ∀ᶠ y in gen (polyIdealPrimeDef ℂ x), complexAnalyticDef_2 A (combinatoricsGraphDef_36 θ) (idealSumDef H J y) < δ → complexAnalyticDef_2 A (combinatoricsGraphDef_36 θ) y < ε
def IsMatrixLinearEqPred510 : Prop := IdealClosedMatrixStruct → IdealFinrankPrimeStruct → IsConvexMeasureExistsPred150 → IsMvpolyPolyMatrixEventuallyPred → IsMatrixLinearExistsPred430 → IsPolynomialRingsIffPred → IsMatrixLinearExistsPred464 → IsMatrixLinearEventuallyPred12
def IsMatrixLinearFrequentlyPred : Prop := IsMatrixLinearPropPred94 fun {M _ _ _} H A _ _ _ x e => ∀ (J : Finset (Fin H.t)) N (k : Type) [Field k] [Algebra ℂ k] (y : Option (Fin N) × Fin (M + 1) → k), WittSubspaceNs1056 (Set.range (idealSumDef H J x)) (Set.range x) →
  (∀ i, polyIdealPrimeDef ℂ (matrix_linear_eq_lem_2250 y i) = polyIdealPrimeDef ℂ x ∧ tensorPower H 0 (matrix_linear_eq_lem_2250 y i) = tensorPower H 0 (matrix_linear_eq_lem_2250 y none)) →
  AlgebraicIndependent (adjoin ℂ (Set.range (matrix_linear_eq_lem_2250 y none))) (fun i : Fin N × J => y (some i.1, e i.2) / y (none, e i.2)) →
    ∀ ε > 0, ∃ᶠ z in gen (polyIdealPrimeDef ℂ y), ∀ i j, A.h ![z (some i, e j), z (none, e j)] < ε
def IsMatrixLinearEqPred992 : Prop := IdealClosedMatrixStruct → MatrixLinearNs1186 → IsIntegrableMatrixLogNeZeroPred → ConvexMeasureStruct12 → IsMatrixLinearExistsPred430 → IsPolynomialRingsIffPred → IsDiffCompactExistsPred → IsMatrixLinearExistsPred464 → IsMatrixLinearEventuallyPred12 → IsMatrixLinearFrequentlyPred
def IsProdExistsPred12 : Prop := IsMatrixLinearPropPred94 fun H _ _ _ _ x e => ∀ J : Finset (Fin H.t), let a := Set.range (tensorPower H 0 x); adjoin ℂ (Set.range x) = ⊤ → AlgebraicIndependent (adjoin ℂ a) (fun j : J => x (e j)) →
  WittSubspaceNs1056 (a ∪ (x ∘ e) '' J) (Set.range x) → ∀ k ∉ J, ∃ n : Fin H.t → ℤ, n k ≠ 0 ∧ (∀ j ∉ J, j ≠ k → n j = 0) ∧ WittSubspaceNs1056 a {∏ j, x (e j) ^ n j}
def IsMatrixLinearEqPred838 : Prop := IsPolynomialRingsIffPred → IsProdFrequentlyPred → IsMatrixLinearExistsPred550 → IsProdEqPred12 → IsMatrixLinearFrequentlyPred → IsProdExistsPred12
def IsAbsEventuallyPred16 : Prop := ComplexAnalyticNs36 fun {_ _ θ B} H => ∀ τ : MatrixLinearNs34, ∃ c : ℝ, ∀ x ∈ (τ ∘ ·) '' B, ∀ j, let y := fun l : ℕ => (ev (absDef_436 τ θ.F))^[l] x
  (∀ l, tensorPower H 0 (y l) ≠ 0 ∧ tensorPower H (Pi.single j 1) (y l) ≠ 0) → (∀ᶠ l : ℕ in atTop, |matrixLinearDef_900 H j (y l)| ≤ l ^ 2) → |matrixLinearDef_900 H j x| ≤ c
def IsMatrixLinearEqPred910 : Prop := IdealClosedMatrixStruct → IsConvexMeasureIffPred22 → IsMatrixLinearExistsPred80 → V.IsDiffAbsExistsPred → IsPolynomialRingsIffPred22 → IsMatrixLinearIffPred116 → IsDiffCompactExistsPred → IsAbsExistsPred54 → IsAbsEventuallyPred16
def IsAbsExistsPred138 : Prop := IsMatrixLinearPropPred94 fun {_ _ θ _} H A _ _ _ x _ => ∀ μ, IsTendstoIdealEqPred A (polyIdealPrimeDef ℂ x) (idealDef_4 A θ (polyIdealPrimeDef ℂ x) X) μ → ∀ᵐ τ ∂A.P, ∃ c : ℝ, ∀ᵐ z ∂μ τ,
  tensorPower H 0 z ≠ 0 ∧ ∀ j, tensorPower H (Pi.single j 1) z ≠ 0 ∧ |matrixLinearDef_900 H j z| ≤ c
def IsMatrixLinearEqPred1288 : Prop := IdealClosedMatrixStruct → IsConvexMeasureIffPred22 → IsIntegrableMatrixLogNeZeroPred → submoduleMatrixDef → IsMatrixLinearExistsPred430 → IsPolynomialRingsIffPred → V.IsDiffAbsExistsPred → IsIdealExpNormEventuallyPred → IsDiffCompactExistsPred → IsAbsEventuallyPred16 → IsAbsExistsPred138
def MvpolyPolyTotDegStruct32 : Prop := IsMatrixLinearPropPred94 fun {M _ θ _} H A _ _ _ x _ => CombinatoricsGraphNs618 H → ∀ (κ : Type) [Fintype κ] (α β : κ → CoreArithmeticNs226 (Fin (M + 1))) k μ, aeval x (β k) ≠ 0 →
  WittSubspaceNs1056 (Set.range (tensorPower H 0 x)) (Set.range fun i => aeval x (Sum.elim α β i) / aeval x (β k)) → IsTendstoIdealEqPred A (polyIdealPrimeDef ℂ x) (idealDef_4 A θ (polyIdealPrimeDef ℂ x) X) μ →
  (∀ᵐ τ ∂A.P, ∃ c : ℝ, ∀ᵐ z ∂μ τ, ‖ev (absDef_436 τ α) z‖ ≤ c * ‖ev (absDef_436 τ β) z‖) → IsNormIdealExistsPred (polyIdealPrimeDef ℂ x) α β
def IsPolynomialRingsEqPred232 : Prop := IdealClosedMatrixStruct → MatrixLinearNs1186 → IdealFinrankPrimeStruct → IsConvexMeasureExistsPred150 → IsTendstoEventuallyPred2 → IsMatrixLinearExistsPred430 → IsPolynomialRingsIffPred → IsPolynomialRingsIffPred22 → IsMatrixLinearIffPred116 → IsDiffCompactExistsPred → IsMatrixLinearExistsPred464 → IsMatrixLinearExistsPred326 → IsMatrixLinearNeZeroPred34 → IsArtinGaloisExistsPred278 → MvpolyPolyTotDegStruct32
def IsZmodLePred2 : Prop := IsMatrixLinearPropPred94 fun H _ _ _ _ x e => CombinatoricsGraphNs618 H → ∀ n : Fin H.t → ℤ, WittSubspaceNs1056 (Set.range (tensorPower H 0 x)) {∏ j, x (e j) ^ n j} →
  ∃ c : ℝ, ∀ y ∈ IsMvpolyPolyIdealLePred6 (polyIdealPrimeDef ℂ x), (∀ j, y (e j) ≠ 0) → ∑ j, n j * matrixLinearDef_900 H j y ≤ c
def IsMatrixLinearEqPred1194 : Prop := IdealClosedMatrixStruct → IdealFinrankPrimeStruct → IsConvexMeasureExistsPred150 → IsMatrixLinearExistsPred430 → IsPolynomialRingsIffPred → IsMatrixLinearExistsPred326 → IsArtinGaloisExistsPred278 → IsAbsExistsPred138 → MvpolyPolyTotDegStruct32 → IsZmodLePred2
def IsMatrixEventuallyPred2 : Prop := IsMatrixLinearPropPred94 fun H _ _ _ _ x e => CombinatoricsGraphNs618 H → ∀ z₀ (L : Submodule ℂ (V.V H)) (n : Fin H.t → ℤ), (∀ v ∈ L, matrixLinearDef_184 H (z₀ + v) ∈ IsPolynomialRingsNeZeroPred2 (tensorPower H 0 x)) → WittSubspaceNs1056 (Set.range (tensorPower H 0 x)) {∏ j, x (e j) ^ n j} →
  ∃ (h : V.V H →ₗ[ℂ] ℂ) (G : Set ℂ), G.Finite ∧ ∀ᶠ y in gen (polyIdealPrimeDef ℂ x), ∀ v ∈ L, ∀ (u : V.U H) (c : ℂ), y = c • H.Φ (z₀ + v, u) → exp (∑ j, n j * u j - h v) ∈ G
def IsMatrixLinearEqPred608 : Prop := IdealClosedMatrixStruct → MatrixLinearNs1186 → V.IsContExistsPred12 → PolyNatDegStruct8 → IsMvpolyPolyExistsPred142 → IsMatrixLinearIffPred116 → IsDiffCompactExistsPred → IsAbsExistsPred54 → IsZmodLePred2 → IsMatrixEventuallyPred2
def IsFinrankPrimeValExistsPred : Prop := ComplexAnalyticNs36 fun {M _ _ _} H => ∀ z₀ L (T : Set (Fin (M + 1) → ℂ)) (R : Set (V.V H × V.U H)), MatrixLinearNs2466 H L → IsClosed R → (∀ y ∈ T, (∃ v ∈ L, ∃ u, ∃ c : ℂ, y = c • H.Φ (z₀ + v, u)) ∧
  ∀ v ∈ L, ∀ u (c : ℂ), y = c • H.Φ (z₀ + v, u) → (v, u) ∈ R) → ∀ p, H.Φ p ∈ closure T → ∃ v ∈ L, ∃ u, ∃ c : ℂ, H.Φ p = c • H.Φ (z₀ + v, u) ∧ (v, u) ∈ R
def IsArtinGaloisEqPred2000 : Prop := V.IsDiffAbsExistsPred → IsDiffCompactExistsPred → IsFinrankPrimeValExistsPred
def PrimeInjStruct : Prop := IsMatrixLinearPropPred94 fun H _ _ _ _ x e => ∀ z₀ (L : Submodule ℂ (V.V H)) (J : Finset (Fin H.t)), IsPolynomialRingsNeZeroPred2 (tensorPower H 0 x) = co ((matrixLinearDef_184 H <| z₀ + ·) '' L) →
  AlgebraicIndependent (adjoin ℂ (Set.range (tensorPower H 0 x))) (fun j : J => x (e j)) → ∀ T ∈ gen (polyIdealPrimeDef ℂ x), ∃ O : Set (V.V H × V.U H), IsOpen O ∧ (∃ p ∈ O, p.1 ∈ L) ∧
    ∀ p ∈ O, p.1 ∈ L → ∃ (u : V.U H) (c : ℂ), (∀ j ∈ J, u j = p.2 j) ∧ c • H.Φ (z₀ + p.1, u) ∈ T
def IsMatrixLinearEqPred544 : Prop := IdealClosedMatrixStruct → MatrixLinearNs1186 → V.IsDiffAbsExistsPred → IsMatrixLinearIffPred116 → IsDiffCompactExistsPred → PrimeInjStruct
def IsFinrankNcardAbsLePred8 : Prop := IsMatrixLinearPropPred94 fun {_ _ θ _} H _ _ _ _ x _ => ∀ J z₀ (u₀ u₁ : V.U H) (L : Submodule ℂ (V.V H × V.U H)), WittSubspaceNs1056 (Set.range (idealSumDef H J x)) (Set.range x) → H.Φ (z₀, u₁) ∈ θ.IsAbsExistsPred370 → (∀ j ∈ J, u₀ j = u₁ j) →
  (∀ v ∈ L, H.Φ ((z₀, u₀) + v) ∈ IsPolynomialRingsNeZeroPred2 x) → IsMvpolyPolyEqZeroPred34 {y | ∃ v ∈ L, ∃ c : ℂ, y = c • H.Φ ((z₀, u₀) + v)} (IsPolynomialRingsNeZeroPred2 x) → dim (IsPolynomialRingsNeZeroPred2 x) = finrank ℂ L + 1 → H.Φ (z₀, u₀) ∈ θ.IsAbsExistsPred370
def IsMatrixLinearEqPred1774 : Prop := IdealClosedMatrixStruct → IsIntegrableMatrixLogNeZeroPred → submoduleMatrixDef → IsMatrixLinearEqPred1664 → IsMatrixLinearExistsPred430 → V.IsDiffAbsExistsPred → IsMatrixLinearIffPred116 → IsMatrixLinearExistsPred464 → IsMatrixLinearEventuallyPred12 → IsFinrankNcardAbsLePred8
def IsFinrankSubmoduleCardEventuallyPred : Prop := IsMatrixLinearPropPred94 fun H _ _ _ _ x e => CombinatoricsGraphNs618 H → adjoin ℂ (Set.range x) = ⊤ → ∃ (z₀ : V.V H) (L : Submodule ℂ (V.V H)) (J : Finset (Fin H.t)) (n : Fin H.t → Fin H.t → ℤ) (h : Fin H.t → V.V H →ₗ[ℂ] ℂ) (G : Set ℂ), V.ArtinGaloisNs2632 H z₀ ∧ MatrixLinearNs2466 H L ∧
  IsPolynomialRingsNeZeroPred2 (tensorPower H 0 x) = co ((matrixLinearDef_184 H <| z₀ + ·) '' L) ∧ AlgebraicIndependent (adjoin ℂ (Set.range (tensorPower H 0 x))) (fun j : J => x (e j)) ∧ WittSubspaceNs1056 (Set.range (idealSumDef H J x)) (Set.range x) ∧
  dim (IsPolynomialRingsNeZeroPred2 x) = finrank ℂ L + J.card + 1 ∧ G.Finite ∧ (∀ k ∉ J, n k k ≠ 0 ∧ ∀ j ∉ J, j ≠ k → n k j = 0) ∧ ∀ᶠ y in gen (polyIdealPrimeDef ℂ x), (∃ v ∈ L, ∃ u, ∃ c : ℂ, y = c • H.Φ (z₀ + v, u)) ∧
    ∀ v ∈ L, ∀ u (c : ℂ), y = c • H.Φ (z₀ + v, u) → ∀ k ∉ J, exp (∑ j, n k j * u j - h k v) ∈ G
def IsMatrixLinearEqPred300 : Prop := IdealClosedMatrixStruct → MatrixLinearNs1186 → IsMatrixLinearExistsPred430 → IsPolynomialRingsIffPred → IsMatrixLinearIffPred116 → IsDiffCompactExistsPred → IsMatrixLinearExistsPred464 → IsFinrankSubmoduleAbsExistsPred10 → IsArtinGaloisExistsPred278 → IsProdExistsPred12 → IsMatrixEventuallyPred2 → IsFinrankSubmoduleCardEventuallyPred
def IsFinrankExistsPred4 : Prop := ComplexAnalyticNs36 fun {_ _ θ B} H => CombinatoricsGraphNs618 H → ∀ A S, SchemesCurvesPointsNs S → S ⊆ B → (∃ p, H.Φ p ∈ S) → IsAbsLtPred16 A θ S → H.Torsion2 S ∧
  ∃ 𝒜 : Set (AffineSubspace ℂ (V.V H × V.U H)), 𝒜.Countable ∧ (∀ E ∈ 𝒜, finrank ℂ E.direction + 1 ≤ dim S) ∧ ∀ p, H.Φ p ∈ S → ∃ E ∈ 𝒜, p ∈ E
def IsMatrixLinearEqPred1598 : Prop := IdealClosedMatrixStruct → IsMatrixLinearExistsPred80 → IsFinrankSubmoduleAbsLePred → IsMatrixLinearIffPred50 → V.IsCardExistsPred108 → V.IsDiffAnalyticSubmoduleNeZeroPred → V.IsDiffAbsExistsPred → IsMatrixLinearExistsPred430 → IsPolynomialRingsIffPred → IsFinrankSubmoduleCardIffPred → IsMatrixLinearIffPred116 → IsDiffCompactExistsPred → IsFinrankPrimeValExistsPred → PrimeInjStruct → IsFinrankNcardAbsLePred8 → IsFinrankSubmoduleCardEventuallyPred → IsFinrankExistsPred4
end PolynomialRingsNs2250.T
