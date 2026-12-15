import Proofs.ConvexMeasure.AMatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs2250.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal
open DynamicalSetting
def CoreArithmeticNs2110 {g : ℕ} (q : (Fin g → ℂ) → ℝ) : Prop := ∃ (B : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ) (l : (Fin g → ℂ) →ᵃ[ℝ] ℝ), ∀ z, q z = B z z + l z
def derivDef_60 {g : ℕ} (q : (Fin g → ℂ) → ℝ) (v : Fin g → ℂ) : ℝ := q v + q (-v) + q (Complex.I • v) + q (-(Complex.I • v)) - 4 * q 0
section hom
variable {M D : ℕ} {θ : PolynomialRingsNs582 ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : Homogeneous2 θ B)
def polynomial_rings_ne_zero_of_matrix_abs_lem : Submodule ℤ (Fin H.g → ℂ) := .span ℤ (Set.range H.basis)
def IsAbsSumExistsPred (q : (Fin H.g → ℂ) → ℝ) (κ : (Fin H.g → ℂ) → Fin H.t → ℝ) : Prop := CoreArithmeticNs2110 q ∧ (∀ j, CoreArithmeticNs2110 (κ · j)) ∧ (∀ z, κ (H.φ z) = (D : ℝ) • κ z) ∧
  (∀ z u, IsGreatest {x | ∃ i, H.ϑ i z ≠ 0 ∧ x = ∑ j, H.χ i j * ((u j).re - κ z j)} (matrixLinearDef_1292 θ.F D (H.Φ (z, u)) - q z)) ∧
  (∀ i, H.ϑ i ≠ 0 → ∀ v, 0 ≤ derivDef_60 (fun z => q z - ∑ j, H.χ i j * κ z j) v) ∧ (∀ v, derivDef_60 q (H.φ v) = D * derivDef_60 q v) ∧
  (∀ v ≠ 0, ∃ i, H.ϑ i ≠ 0 ∧ 0 < derivDef_60 (fun z => q z - ∑ j, H.χ i j * κ z j) v) ∧
  ∀ z (w : Fin H.t → ℝ), w ≠ 0 → ∀ i, H.ϑ i ≠ 0 → ∃ i', H.ϑ i' z ≠ 0 ∧ ∑ j, H.χ i j * w j ≤ ∑ j, H.χ i' j * w j ∧ ∃ i'', H.ϑ i'' z ≠ 0 ∧ ∑ j, H.χ i'' j * w j < ∑ j, H.χ i' j * w j
def matrixLinearDef_184 (z : Fin H.g → ℂ) : Fin (M + 1) → ℂ := fun i => if H.χ i = 0 then H.ϑ i z else 0
def abelian_heights_lt_lem_46 (o : Fin H.g → ℂ) : Set (Fin 3 → Fin (M + 1) → ℂ) := {x | ∃ (z z' : _) (c : Fin 3 → ℂ), x = ![c 0 • matrixLinearDef_184 H z, c 1 • matrixLinearDef_184 H z', c 2 • matrixLinearDef_184 H (z - z' + o)]}
def Std : Prop := (∀ i j, 0 ≤ H.χ i j) ∧ (∀ z, matrixLinearDef_184 H z ≠ 0 ∧ (∀ z' (c : ℂ), matrixLinearDef_184 H z' = c • matrixLinearDef_184 H z → z' - z ∈ polynomial_rings_ne_zero_of_matrix_abs_lem H) ∧ ∀ j, ∃ i, H.χ i = Pi.single j 1 ∧ H.ϑ i z ≠ 0) ∧
  (∀ q κ, IsAbsSumExistsPred H q κ → ∀ z, κ (Complex.I • z) = κ z) ∧ (∀ z v, v ≠ 0 → LinearIndependent ℂ ![matrixLinearDef_184 H z, fderiv ℂ (matrixLinearDef_184 H) z v]) 
def CombinatoricsGraphNs618 : Prop := ∀ τ : MatrixLinearNs34, ∃ (θ' : PolynomialRingsNs582 ℂ M D) (H' : Homogeneous2 θ' ((τ ∘ ·) '' B)), θ'.F = absDef_436 τ θ.F ∧ Std H' ∧ ∀ i, H'.χ i = 0 ↔ H.χ i = 0
def MatrixLinearNs332 (T : Set (Fin (M + 1) → ℂ)) : Set (Fin (M + 1) → ℂ) := {x | x ≠ 0 ∧ ∀ P, (∀ y ∈ T, ∀ c : ℂ, eval (c • y) P = 0) → eval x P = 0}
end hom
def IsMatrixLinearLePred62 (P : ∀ {M D : ℕ} {θ : PolynomialRingsNs582 ℂ M D} {B : Set (Fin (M + 1) → ℂ)}, Homogeneous2 θ B → Prop) : Prop :=
  ∀ M D (θ : PolynomialRingsNs582 ℂ M D) B (H : Homogeneous2 θ B), 2 ≤ D → P H
def CoreArithmeticNs1748 {g : ℕ} (b : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)) (β : Fin (2 * g) → (Fin g → ℂ) →ᵃ[ℂ] ℂ) : Set ((Fin g → ℂ) → ℂ) :=
  {η | Differentiable ℂ η ∧ ∀ l z, η (z + b l) = Complex.exp (β l z) * η z}
def IsMatrixLinearExistsPred644 : Prop := ∀ g b β, ∀ η ∈ CoreArithmeticNs1748 (g := g) b β, η ≠ 0 → ∃ q, CoreArithmeticNs2110 q ∧ (∀ l z, q (z + b l) = q z + (β l z).re) ∧ (∀ v, 0 ≤ derivDef_60 q v) ∧
  ∀ v, derivDef_60 q v = 0 → ∃ (a : (Fin g → ℂ) →ᵃ[ℂ] ℂ) (c : ℂ), ∀ η' ∈ CoreArithmeticNs1748 b β, ∀ z (s : ℂ), η' (z + s • v) = Complex.exp (s * a z + c * s ^ 2) * η' z
def IsContNormAbsExistsPred : Prop := ∀ g (b : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)), ∃ c : ℝ, ∀ β, ∀ η ∈ CoreArithmeticNs1748 b β, ∀ (q : (Fin g → ℂ) → ℝ) (K : ℝ) (m : ℕ), Continuous q →
  (∀ l z, q (z + b l) = q z + (β l z).re) → (∀ z, |q z| ≤ K * (1 + ‖z‖ ^ 2)) → c * K < m → η =O[𝓝 0] (‖·‖ ^ m) → η = 0
def IsMatrixLinearExistsPred16 : Prop := IsMatrixLinearLePred62 fun H => ∃ q κ, IsAbsSumExistsPred H q κ
def IsFinrankSubmoduleAbsLePred : Prop := IsMatrixLinearLePred62 fun H => ∀ p₀ (L : Submodule ℂ ((Fin H.g → ℂ) × (Fin H.t → ℂ))), SchemesCurvesPointsNs (MatrixLinearNs332 ((H.Φ <| p₀ + ·) '' L)) ∧ Module.finrank ℂ L + 1 ≤ dim (MatrixLinearNs332 ((H.Φ <| p₀ + ·) '' L))
def IsMatrixLinearIffPred50 : Prop := IsMatrixLinearLePred62 fun {_ _ θ _} H => ∃ α : (Fin H.g → ℂ) → Fin H.t → ℂ, (∀ j, CoreArithmeticNs2110 (fun z => (α z j).re) ∧ CoreArithmeticNs2110 fun z => (α z j).im) ∧ α 0 = 0 ∧
  (∀ l ∈ polynomial_rings_ne_zero_of_matrix_abs_lem H, ∃ a : (Fin H.g → ℂ) →ₗ[ℂ] Fin H.t → ℂ, (∀ z u, ∃ c : ℂ, H.Φ (z + l, u + a z + α l) = c • H.Φ (z, u)) ∧
    (∀ j, IsOfFinOrder (Complex.exp ((α l - α (-l)) j))) ∧ ∀ l' ∈ polynomial_rings_ne_zero_of_matrix_abs_lem H, ∀ j, IsOfFinOrder (Complex.exp ((α (l + l') - α l - α l' - a l') j))) ∧
  ∀ z u, H.Φ (z, u) ∈ θ.IsAbsExistsPred370 ↔ (∃ n : ℕ, 0 < n ∧ n • z ∈ polynomial_rings_ne_zero_of_matrix_abs_lem H) ∧ ∀ j, IsOfFinOrder (Complex.exp (u j - α z j))
def MvpolyPolyAnalyticStruct4 : Prop := ∀ g (b : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)) (L : Submodule ℝ (Fin g → ℂ)), let Λ := Submodule.span ℤ (Set.range b)
  L ≤ .span ℝ ((L : Set _) ∩ Λ) ∨ ∃ L', L < L' ∧ (L' : Set (Fin g → ℂ)) ⊆ closure {x | ∃ v ∈ L, x - v ∈ Λ}
def IsMatrixLinearEqPred1664 : Prop := IsMatrixLinearLePred62 fun {_ _ θ _} H => ∀ S, H.Torsion2 S → IsMvpolyPolyEqZeroPred34 θ.IsAbsExistsPred370 S
def IsFinrankSubmoduleCardFrequentlyPred : Prop := ∀ (A : ArtinGaloisNs1916) (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (a b : κ → CoreArithmeticNs226 ι),
  (∀ k, aeval y (a k) ≠ 0 ∧ aeval y (b k) ≠ 0) → (∀ ε > 0, ∃ᶠ x in gen (ArtinGaloisNs3042.polyIdealPrimeDef ℂ y), ∀ k, A.h ![eval x (a k), eval x (b k)] < ε) →
    ∃ Λ : Submodule ℤ (κ → ℤ), ArtinGaloisNs3042.mvpoly_poly_eq_lem_4 ℂ (Set.range fun k => aeval y (a k) / aeval y (b k)) + Module.finrank ℤ Λ = Fintype.card κ ∧
      ∀ n ∈ Λ, IsOfFinOrder (∏ k, (aeval y (a k) / aeval y (b k)) ^ n k)
def IsDiffExistsPred10 : Prop := ∀ g n m (b : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)) (ϑ : Fin n → (Fin g → ℂ) → Fin m → ℂ), (∀ i, Differentiable ℂ (ϑ i) ∧ (∀ z, ϑ i z ≠ 0) ∧
  ∀ l, ∃ β : (Fin g → ℂ) →ᵃ[ℂ] ℂ, ∀ z, ϑ i (z + b l) = Complex.exp (β z) • ϑ i z) → let E := {x : Fin n × Fin m → ℂ | ∃ (z : _) (c : Fin n → ℂ), ∀ i j, x (i, j) = c i * ϑ i z j}
  dim E ≤ g + n ∧ (dim E = g + n → Closed2 Set.univ E)
def IsMatrixLinearIffPred150 : Prop := IsMatrixLinearLePred62 fun {M D θ B} H => Std H → ∀ (τ : MatrixLinearNs34) (θ' : PolynomialRingsNs582 ℂ M D) (H' : Homogeneous2 θ' ((τ ∘ ·) '' B)), θ'.F = absDef_436 τ θ.F → Std H' → (∀ i, H'.χ i = 0 ↔ H.χ i = 0) →
  ∃ o, abelian_heights_lt_lem_46 H' o = (fun x i => τ ∘ x i) '' abelian_heights_lt_lem_46 H 0
def IsMatrixLinearExistsPred80 : Prop := IsMatrixLinearLePred62 fun {_ _ _ B} H => Std H → ∀ x ∈ B, (∃ i, H.χ i = 0 ∧ x i ≠ 0) → (∀ j, ∃ i, H.χ i = Pi.single j 1 ∧ x i ≠ 0) → ∃ p, ∃ c : ℂ, x = c • H.Φ p
def IsIdealAbsExistsPred4 : Prop := ∀ (A : ArtinGaloisNs1916) (κ κ' : Type) [Fintype κ] [Fintype κ'] (J : Ideal (CoreArithmeticNs226 (κ ⊕ κ'))) (J' : Ideal (CoreArithmeticNs226 κ)),
  (∀ x y (c c' : ℂ), Sum.elim x y ∈ IsMvpolyPolyIdealLePred6 J → Sum.elim (c • x) (c' • y) ∈ IsMvpolyPolyIdealLePred6 J) → (∀ x ∉ IsMvpolyPolyIdealLePred6 J', ∀ k, {y | Sum.elim x y ∈ IsMvpolyPolyIdealLePred6 J ∧ y k = 1}.Finite) →
    ∃ c : ℝ, ∀ x ∉ IsMvpolyPolyIdealLePred6 J', ∀ y, x ≠ 0 → y ≠ 0 → Sum.elim x y ∈ IsMvpolyPolyIdealLePred6 J → A.h y ≤ c * A.h x + c
def CoreArithmeticNs192 : Prop := IsMatrixLinearLePred62 fun {_ _ θ _} H => Std H → CombinatoricsGraphNs618 H → ∀ A V, SchemesCurvesPointsNs V → V ⊆ MatrixLinearNs332 (Set.range (matrixLinearDef_184 H)) → IsAbsLtPred16 A θ V → ∃ (z₀ : _) (n : ℕ) (L : Submodule ℂ _), 0 < n ∧ n • z₀ ∈ polynomial_rings_ne_zero_of_matrix_abs_lem H ∧
  L.restrictScalars ℝ ≤ .span ℝ ((L : Set _) ∩ polynomial_rings_ne_zero_of_matrix_abs_lem H) ∧ V = {x | ∃ v ∈ L, ∃ c : ℂ, c ≠ 0 ∧ x = c • matrixLinearDef_184 H (z₀ + v)}
def MvpolyPolyMatrixStruct24 : Prop := IsMatrixLinearLePred62 fun {M _ θ _} H => Std H → CombinatoricsGraphNs618 H → ∀ (A : ArtinGaloisNs1916) (Ω : Type) [Field Ω] [Algebra ℂ Ω] (a : Fin (M + 1) → Ω) (c : Ω), a ≠ 0 → c ≠ 0 →
  (∀ P, (∀ x ∈ MatrixLinearNs332 (Set.range (matrixLinearDef_184 H)), eval x P = 0) → aeval a P = 0) → WittSubspaceNs1056 (ArtinGaloisNs3042.linear_recurrence_le_lem a) {c} →
  (∀ ε > 0, ∃ᶠ x in gen (ArtinGaloisNs3042.polyIdealPrimeDef ℂ fun o : Option (Fin (M + 1)) => o.elim c a), complexAnalyticDef_2 A (combinatoricsGraphDef_36 θ) (x ∘ some) < ε ∧ A.h ![1, x none] < ε) → IsOfFinOrder c
def CoreArithmeticNs3660 : Prop := IsMatrixLinearLePred62 fun {_ _ θ B} H => Std H → CombinatoricsGraphNs618 H → ∀ A S, SchemesCurvesPointsNs S → S ⊆ B → (∃ p, H.Φ p ∈ S) → IsAbsLtPred16 A θ S → H.Torsion2 S ∧
  ∃ (p₀ : _) (L : Submodule ℂ ((Fin H.g → ℂ) × (Fin H.t → ℂ))), dim S = Module.finrank ℂ L + 1 ∧ ∀ p, H.Φ p ∈ S ↔ ∃ v ∈ L, ∃ l ∈ polynomial_rings_ne_zero_of_matrix_abs_lem H,
    ∃ a : (Fin H.g → ℂ) →ᵃ[ℂ] Fin H.t → ℂ, (∀ z u, ∃ c : ℂ, H.Φ (z + l, u + a z) = c • H.Φ (z, u)) ∧ p = p₀ + v + (l, a (p₀ + v).1)

end PolynomialRingsNs2250.A
