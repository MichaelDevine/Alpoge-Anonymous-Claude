import Proofs.MatrixLinear.AHomCoreArithmeticNs2110
import Proofs.ConvexMeasure.AMatrixLinearNs1734
import Proofs.ComplexAnalytic.VCoreArithmeticNs1934

set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs2250.V
open MvPolynomial Filter Topology Classical DynamicalSetting PolynomialRingsNs2250.A
open Function (Bijective)
open Complex (exp)
open Module (finrank)

def IsContExistsPred12 : Prop := ∀ g (q : (Fin g → ℂ) → ℝ), CoreArithmeticNs2110 q → (∀ q' (c c' : ℝ), CoreArithmeticNs2110 q' → CoreArithmeticNs2110 fun z => q z + c * q' z + c') ∧ Continuous q ∧
  (∀ φ : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ, CoreArithmeticNs2110 (q ∘ φ)) ∧ (∀ (s : ℝ) v, derivDef_60 q (s • v) = s ^ 2 * derivDef_60 q v) ∧ (∀ b : ComplexAnalyticNs18 g, (∀ l z, q (z + b l) = q z) → ∀ z, q z = q 0) ∧
  ∀ z v, ∃ a c : ℝ, ∀ s : ℝ, q (z + s • v) = q z + s * a + s ^ 2 * c
def IsMatrixLinearExistsPred588 : Prop := ∀ g b β, ∀ η ∈ CoreArithmeticNs1748 (g := g) b β, η ≠ 0 → ∃ q, CoreArithmeticNs2110 q ∧ (∀ l z, q (z + b l) = q z + (β l z).re) ∧ (∀ v, 0 ≤ derivDef_60 q v) ∧
  ∀ v, derivDef_60 q v = 0 → ∃ (a : (Fin g → ℂ) →ᵃ[ℂ] ℂ) (c : ℂ), (∀ η' ∈ CoreArithmeticNs1748 b β, ∀ z (s : ℂ), η' (z + s • v) = exp (s * a z + c * s ^ 2) * η' z) ∧
    ∀ z (s : ℂ), (s * a z + c * s ^ 2).re = q (z + s • v) - q z
theorem matrix_linear_eq_lem_4018 (h : IsMatrixLinearExistsPred588) : IsMatrixLinearExistsPred644 := fun g b β η m n => (h g b β η m n).imp fun _ ⟨a, b, c, d⟩ => ⟨a, b, c, fun v e => (d v e).imp fun _ => .imp fun _ => And.left⟩
def IsLogNormNeZeroPred : Prop := ∀ g b β, ∀ η ∈ CoreArithmeticNs1748 (g := g) b β, (∀ z, η z ≠ 0) → CoreArithmeticNs2110 (fun z => Real.log ‖η z‖) ∧ ∀ v, derivDef_60 (fun z => Real.log ‖η z‖) v = 0
def IsPolyDiffExistsPred : Prop := IsPolynomialRingsEqPred1054 fun E _ _ _ => ∀ (ι : Type) [Fintype ι] (h : E → ι → ℂ) (Q : Polynomial (CoreArithmeticNs226 ι)) (W : ℕ → E → ℂ), Differentiable ℂ h → (∀ i, Differentiable ℂ (W i)) →
  (∃ x, Q.map (eval (h x)) ≠ 0) → (∀ i x, Q.eval₂ (eval (h x)) (W i x) = 0) → ∃ i i', i < i' ∧ W i = W i'
def MatrixLinearSizeNs2 {t : ℕ} (n : ℕ) (s : Fin t → ℂ) : Prop := ∀ j, exp (n * s j) = 1

section hom
variable {M D : ℕ} {θ : PolynomialRingsNs582 ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : Homogeneous2 θ B)
abbrev V := Fin H.g → ℂ
abbrev U := Fin H.t → ℂ
def ArtinGaloisNs394 (l : V H) (a : V H → U H) : Prop := ∀ z u, ∃ c : ℂ, H.Φ (z + l, u + a z) = c • H.Φ (z, u)
def PolynomialRingsNs8 (l : V H) (a : V H → U H) (b : V H → ℂ) : Prop := ∀ z u, H.Φ (z + l, u + a z) = exp (b z) • H.Φ (z, u)
def MatrixLinearNs62 (p : V H × U H) : Prop := ∀ᶠ p' in 𝓝 p, (∃ c : ℂ, H.Φ p' = c • H.Φ p) → p' = p
def PolynomialRingsNs402 (p : V H × U H) : V H × U H := (H.φ p.1, (D : ℂ) • p.2)
def ArtinGaloisNs2456 (p : V H × (Option (Fin H.t) → ℂ)) : Fin (M + 1) → ℂ := exp (p.2 none) • H.Φ (p.1, p.2 ∘ some)
def polynomial_rings_prop_of_mvpoly_poly_lem_412 (i : Fin (M + 1)) (o : Option (Fin H.t)) : ℤ := o.elim 1 (H.χ i)
def ArtinGaloisNs2632 (z : V H) : Prop := ∃ n : ℕ, 0 < n ∧ n • z ∈ polynomial_rings_ne_zero_of_matrix_abs_lem H
variable (q : V H → ℝ) (κ : V H → Fin H.t → ℝ)
def sumDef_142 (i : Fin (M + 1)) (z : V H) : ℝ := q z - ∑ j, H.χ i j * κ z j
def CoreArithmeticNs2152 : Prop := CoreArithmeticNs2110 q ∧ (∀ j, CoreArithmeticNs2110 (κ · j)) ∧ (∀ l ∈ polynomial_rings_ne_zero_of_matrix_abs_lem H, ∀ (a : V H →ᵃ[ℂ] U H) (b : V H →ᵃ[ℂ] ℂ), PolynomialRingsNs8 H l a b → ∀ z, q (z + l) = q z + (b z).re ∧ ∀ j, κ (z + l) j = κ z j + (a z j).re) ∧
  (∀ i, H.ϑ i ≠ 0 → ∀ v, 0 ≤ derivDef_60 (sumDef_142 H q κ i) v) ∧ ∀ v ≠ 0, ∃ i, H.ϑ i ≠ 0 ∧ 0 < derivDef_60 (sumDef_142 H q κ i) v
def CoreArithmeticNs1616 : Prop := CoreArithmeticNs2152 H q κ ∧ (∀ z, κ (H.φ z) = (D : ℝ) • κ z) ∧ (∀ v, derivDef_60 q (H.φ v) = D * derivDef_60 q v) ∧
  ∀ z u, ∃ c : ℂ, θ.matrix_linear_exists_lem_20 (H.Φ (z, u)) = c • H.Φ (PolynomialRingsNs402 H (z, u)) ∧ ‖c‖ = Real.exp (D * q z - q (H.φ z))
variable (S : Set (Fin (M + 1) → ℂ)) (p₀ : V H × U H) (L : Submodule ℂ (V H × U H))
def WittSubspaceNs24 : Prop := H.Φ p₀ ∈ θ.IsAbsExistsPred370 ∧ SchemesCurvesPointsNs S ∧ (∀ v ∈ L, H.Φ (p₀ + v) ∈ S) ∧ IsMvpolyPolyEqZeroPred34 {x | ∃ v ∈ L, ∃ c : ℂ, x = c • H.Φ (p₀ + v)} S ∧ dim S = finrank ℂ L + 1
def IsFinrankSumSubmoduleIffPred (L' : Submodule ℂ (V H)) (σ : V H →ₗ[ℂ] U H) {r : ℕ} (N : ℕ) (n m : Fin r → Fin H.t → ℤ) : Prop := 0 < N ∧ (∀ k k', ∑ j, n k j * m k' j = if k = k' then (N : ℤ) else 0) ∧
  (∀ z u, (z, u) ∈ L ↔ z ∈ L' ∧ ∀ k, ∑ j, n k j * (u - σ z) j = 0) ∧ finrank ℂ L + r = finrank ℂ L' + H.t
end hom

def IsAbsExistsPred292 : Prop := ∀ M (T : Set (Fin (M + 1) → ℂ)), MatrixLinearNs332 T = CoreArithmeticNs1934 {x | ∃ y ∈ T, ∃ c : ℂ, x = exp c • y} \ {0} ∧ ∀ S, SchemesCurvesPointsNs S → T ⊆ S → MatrixLinearNs332 T ⊆ S
def IsDiffAbsExistsPred : Prop := IsMatrixLinearLePred62 fun {_ _ θ B} H => SchemesCurvesNs872 H.basis (polynomial_rings_prop_of_mvpoly_poly_lem_412 H) (ArtinGaloisNs2456 H) ∧ Set.range (ArtinGaloisNs2456 H) = {x | ∃ p, ∃ c : ℂ, c ≠ 0 ∧ x = c • H.Φ p} ∧ CoreArithmeticNs1934 (Set.range (ArtinGaloisNs2456 H)) = insert 0 B ∧
  dim (Set.range (ArtinGaloisNs2456 H)) = H.g + H.t + 1 ∧ Differentiable ℂ H.Φ ∧ (∀ p, H.Φ p ≠ 0) ∧ (∀ l ∈ polynomial_rings_ne_zero_of_matrix_abs_lem H, H.φ l ∈ polynomial_rings_ne_zero_of_matrix_abs_lem H ∧ ∃ (a : V H →ᵃ[ℂ] U H) (b : V H →ᵃ[ℂ] ℂ), PolynomialRingsNs8 H l a b) ∧
  (∀ s, MatrixLinearSizeNs2 1 s → PolynomialRingsNs8 H 0 (fun _ => s) 0) ∧ (∀ k p, ∃ c : ℂ, c ≠ 0 ∧ θ.matrix_linear_exists_lem_20^[k] (H.Φ p) = c • H.Φ ((PolynomialRingsNs402 H)^[k] p)) ∧ ∀ x ∈ θ.IsAbsExistsPred370, ∀ c : ℂ, c • x ∈ θ.IsAbsExistsPred370
def IsDerivBijAbsEventuallyPred : Prop := IsMatrixLinearLePred62 fun H => (∃ p₀, (∀ᶠ p in 𝓝 p₀, MatrixLinearNs62 H p) ∧ ∀ v (c : ℂ), fderiv ℂ H.Φ p₀ v = c • H.Φ p₀ → v = 0) ∧
  (∀ (w : U H) (c : ℂ), (∀ i, H.ϑ i ≠ 0 → ∑ j, H.χ i j * w j = c) → w = 0) ∧ Bijective H.φ ∧ Dense {z | ∀ i, H.ϑ i ≠ 0 → H.ϑ i z ≠ 0}
def IsMatrixLinearEqPred526 : Prop := IsDiffAnalyticSubmoduleNeZeroPred → IsComplexAnalyticExistsPred80 → ComplexAnalyticStruct12 → IsDiffAbsExistsPred → IsDerivBijAbsEventuallyPred
def IsMatrixLinearExistsPred648 : Prop := IsMatrixLinearLePred62 fun {_ D _ _} H => ∃ N > 0, ∀ l ∈ polynomial_rings_ne_zero_of_matrix_abs_lem H, ∀ a : V H →ᵃ[ℂ] U H, ArtinGaloisNs394 H l a → (∃ b : V H →ᵃ[ℂ] ℂ, PolynomialRingsNs8 H l a b) ∧
  (∀ a' : V H →ᵃ[ℂ] U H, ArtinGaloisNs394 H l a' → ∃ s, MatrixLinearSizeNs2 N s ∧ ∀ z, a' z = a z + s) ∧ ∃ a' : V H →ᵃ[ℂ] U H, ArtinGaloisNs394 H (H.φ l) a' ∧ ∀ z, a' (H.φ z) = (D : ℂ) • a z
def IsMatrixLinearEqPred1392 : Prop := IsDiffAbsExistsPred → IsDerivBijAbsEventuallyPred → IsMatrixLinearExistsPred648
def IsMatrixLinearExistsPred178 : Prop := IsMatrixLinearLePred62 fun H => ∃ q κ, CoreArithmeticNs2152 H q κ
def IsMatrixLinearEqPred1112 : Prop := IsContExistsPred12 → IsMatrixLinearExistsPred588 → IsDiffAbsExistsPred → IsDerivBijAbsEventuallyPred → IsMatrixLinearExistsPred178
def IsDiffExistsPred4 : Prop := IsMatrixLinearLePred62 fun {_ _ θ _} H => ∃ c : V H → ℂ, Differentiable ℂ c ∧ ∀ z, c z ≠ 0 ∧ ∀ u, θ.matrix_linear_exists_lem_20 (H.Φ (z, u)) = c z • H.Φ (PolynomialRingsNs402 H (z, u))
def IsMatrixLinearEqPred586 : Prop := IsDiffAbsExistsPred → IsDerivBijAbsEventuallyPred → IsDiffExistsPred4
def IsMatrixLinearExistsPred620 : Prop := IsMatrixLinearLePred62 fun H => ∃ q κ, CoreArithmeticNs1616 H q κ
def IsMatrixLinearEqPred1316 : Prop := IsContExistsPred12 → IsLogNormNeZeroPred → IsDiffAbsExistsPred → IsMatrixLinearExistsPred648 → IsMatrixLinearExistsPred178 → IsDiffExistsPred4 → IsMatrixLinearExistsPred620
def IsMatrixLinearEqZeroPred36 : Prop := IsMatrixLinearLePred62 fun {_ D _ _} H => (∀ X : Set (V H), X.Nonempty → (∀ z ∈ X, ∀ l ∈ polynomial_rings_ne_zero_of_matrix_abs_lem H, z + l ∈ X) → (∀ z, H.φ z ∈ X → z ∈ X) → Dense X) ∧
  (∀ m > 0, ∀ z, H.φ^[m] z = z → z = 0) ∧ ∀ z, H.φ z = (D : ℂ) • z → z = 0
def IsMatrixLinearEqPred1254 : Prop := IsContExistsPred12 → IsDerivBijAbsEventuallyPred → IsMatrixLinearExistsPred620 → IsMatrixLinearEqZeroPred36
def MatrixLinearNs1846 : Prop := IsMatrixLinearLePred62 fun H => (∀ z (w : Fin H.t → ℝ) i, H.ϑ i ≠ 0 → ∃ i', H.ϑ i' z ≠ 0 ∧ ∑ j, H.χ i j * w j ≤ ∑ j, H.χ i' j * w j) ∧ ∀ p, AbelianHeightsNs314 (polynomial_rings_prop_of_mvpoly_poly_lem_412 H) (ArtinGaloisNs2456 H) (H.Φ p)
def IsMatrixLinearEqPred1822 : Prop := ContClosedLogStruct → IsDiffAbsExistsPred → IsDerivBijAbsEventuallyPred → IsDiffExistsPred4 → IsMatrixLinearEqZeroPred36 → MatrixLinearNs1846
def IsMatrixLinearEqPred1178 : Prop := ContClosedLogStruct → IsContExistsPred12 → IsDiffAbsExistsPred → IsDerivBijAbsEventuallyPred → IsMatrixLinearExistsPred620 → MatrixLinearNs1846 → IsMatrixLinearExistsPred16
def IsMatrixLinearEqPred1560 : Prop := IsMatrixLinearLePred62 fun H => ∀ p, MatrixLinearNs62 H p
def IsMatrixLinearEqPred1480 : Prop := ComplexAnalyticStruct12 → IsDiffAbsExistsPred → IsDerivBijAbsEventuallyPred → IsMatrixLinearEqZeroPred36 → IsMatrixLinearEqPred1560
def IsMatrixLinearEqPred1140 : Prop := IsAbsExistsPred292 → IsCardExistsPred108 → IsDiffDerivInjEventuallyPred → IsDiffLePred → IsIdealDiffPrimeIffPred → IsDiffAbsExistsPred → IsMatrixLinearEqPred1560 → IsFinrankSubmoduleAbsLePred
def IsMatrixLinearExistsPred388 : Prop := IsMatrixLinearLePred62 fun H => ∀ p₀, ∃ F : Set (V H × U H), F.Finite ∧ ∀ z u (c : ℂ), H.Φ (z, u) = c • H.Φ p₀ →
  ∃ l ∈ polynomial_rings_ne_zero_of_matrix_abs_lem H, ∃ a : V H →ᵃ[ℂ] U H, ArtinGaloisNs394 H l a ∧ (z + l, u + a z) ∈ F
def IsMatrixLinearEqPred964 : Prop := IsCompactEventuallyPred → IsDiffAbsExistsPred → MatrixLinearNs1846 → IsMatrixLinearEqPred1560 → IsMatrixLinearExistsPred388
def IsMatrixLinearExistsPred308 : Prop := IsMatrixLinearLePred62 fun H => ∃ (β : V H →ₗ[ℝ] V H →ₗ[ℝ] U H) (ℓ : V H →ₗ[ℝ] U H) (A : V H →ₗ[ℝ] V H →ₗ[ℂ] U H), ∀ l ∈ polynomial_rings_ne_zero_of_matrix_abs_lem H,
  ArtinGaloisNs394 H l (fun z => A l z + (β l l + ℓ l)) ∧ ∀ l' ∈ polynomial_rings_ne_zero_of_matrix_abs_lem H, ArtinGaloisNs394 H 0 fun _ => β l l' + β l' l - A l l'
def IsMatrixLinearEqPred546 : Prop := IsDiffAbsExistsPred → IsMatrixLinearExistsPred308
def IsMatrixLinearExistsPred54 : Prop := IsMatrixLinearLePred62 fun {_ D _ _} H => ∃ α : V H → U H, (∀ j, CoreArithmeticNs2110 (fun z => (α z j).re) ∧ CoreArithmeticNs2110 fun z => (α z j).im) ∧ α 0 = 0 ∧
  (∀ l ∈ polynomial_rings_ne_zero_of_matrix_abs_lem H, ∃ a : V H →ₗ[ℂ] U H, (∀ z u, ∃ c : ℂ, H.Φ (z + l, u + a z + α l) = c • H.Φ (z, u)) ∧
    (∀ j, IsOfFinOrder (exp ((α l - α (-l)) j))) ∧ ∀ l' ∈ polynomial_rings_ne_zero_of_matrix_abs_lem H, ∀ j, IsOfFinOrder (exp ((α (l + l') - α l - α l' - a l') j))) ∧
  ∀ n > 0, ∃ N > 0, ∀ z, n • z ∈ polynomial_rings_ne_zero_of_matrix_abs_lem H → MatrixLinearSizeNs2 N (α (H.φ z) - (D : ℂ) • α z) ∧ ∀ l ∈ polynomial_rings_ne_zero_of_matrix_abs_lem H, ∀ a : V H →ᵃ[ℂ] U H, ArtinGaloisNs394 H l a → MatrixLinearSizeNs2 N (α (z + l) - α z - a z)
def IsMatrixLinearEqPred508 : Prop := IsInjExistsPred22 → IsDiffAbsExistsPred → IsMatrixLinearExistsPred648 → IsMatrixLinearEqZeroPred36 → IsMatrixLinearExistsPred308 → IsMatrixLinearExistsPred54
def IsMatrixLinearEqPred1032 : Prop := IsInjExistsPred22 → IsDiffAbsExistsPred → IsDerivBijAbsEventuallyPred → IsMatrixLinearEqZeroPred36 → IsMatrixLinearExistsPred388 → IsMatrixLinearExistsPred54 → IsMatrixLinearIffPred50
def IsMatrixLinearExistsPred540 : Prop := IsMatrixLinearLePred62 fun H => ∀ S p₀ L, WittSubspaceNs24 H S p₀ L → ∃ L' σ r N, ∃ n m : Fin r → _, IsFinrankSumSubmoduleIffPred H L L' σ N n m
def IsSubmoduleEqPred16 : Prop := IsAbsExistsPred292 → IsCardExistsPred108 → IsSubmoduleSumExistsPred4 → SubmoduleSumStruct6 → IsDiffAbsExistsPred → IsFinrankSubmoduleAbsLePred → IsMatrixLinearExistsPred540
def IsSubmodulePropPred4 (P : ∀ {M D : ℕ} {θ : PolynomialRingsNs582 ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : Homogeneous2 θ B), V H × U H → Submodule ℂ (V H × U H) → Submodule ℂ (V H) →
    (V H →ₗ[ℂ] U H) → ∀ {r : ℕ}, (Fin r → Fin H.t → ℤ) → Prop) : Prop :=
  IsMatrixLinearLePred62 fun H => ∀ S p₀ L L' σ r N (n m : Fin r → _), WittSubspaceNs24 H S p₀ L → IsFinrankSumSubmoduleIffPred H L L' σ N n m → P H p₀ L L' σ n
def PolynomialRingsNs1492 : Prop := IsSubmodulePropPred4 fun H p₀ _ L' σ _ n => dim (MatrixLinearNs332 ((H.Φ <| p₀ + ·) '' {v | v.1 ∈ L'})) ≤ finrank ℂ L' + H.t + 1 ∧
  ∀ k, PolynomialRingsNs410 (fun x : L' × U H × ℂ => exp x.2.2 • H.Φ (p₀ + (x.1.1, x.2.1))) fun x => exp (∑ j, n k j * (x.2.1 - σ x.1) j)
def IsMatrixLinearEqPred1806 : Prop := IsAbsExistsPred292 → IsCardExistsPred108 → IsIdealDiffPrimeIffPred → IsDiffAbsExistsPred → IsFinrankSubmoduleAbsLePred → PolynomialRingsNs1492
def ArtinGaloisNs2896 : Prop := IsMatrixLinearLePred62 fun H => ∀ p₀ (L' : Submodule ℂ (V H)), dim (MatrixLinearNs332 ((H.Φ <| p₀ + ·) '' {v | v.1 ∈ L'})) ≤ finrank ℂ L' + H.t + 1 →
  L'.restrictScalars ℝ ≤ .span ℝ ((L' : Set _) ∩ polynomial_rings_ne_zero_of_matrix_abs_lem H)
def IsMatrixLinearEqPred22 : Prop := IsAbsExistsPred292 → IsCardExistsPred108 → IsDiffAnalyticSubmoduleNeZeroPred → MvpolyPolyAnalyticStruct4 → IsDiffAbsExistsPred → IsFinrankSubmoduleAbsLePred → ArtinGaloisNs2896
def AbelianHeightsNs494 : Prop := IsSubmodulePropPred4 fun {_ _ θ _} H p₀ L L' _ _ _ => ∀ z ∈ L', ArtinGaloisNs2632 H z → ∃ u, (z, u) ∈ L ∧ ∀ s, ∀ N > 0, MatrixLinearSizeNs2 N s → H.Φ (p₀ + (z, u + s)) ∈ θ.IsAbsExistsPred370
def IsMatrixLinearEqPred1332 : Prop := IsContExistsPred12 → IsPolyDiffExistsPred → IsDiffAbsExistsPred → IsMatrixLinearIffPred50 → PolynomialRingsNs1492 → AbelianHeightsNs494
def IsMatrixLinearEqPred1648 : Prop := IsDiffAnalyticSubmoduleNeZeroPred → IsDiffAbsExistsPred → IsMatrixLinearExistsPred540 → PolynomialRingsNs1492 → ArtinGaloisNs2896 → AbelianHeightsNs494 → IsMatrixLinearEqPred1664
def IsMatrixLinearEqPred1564 : Prop := IsCardExistsPred108 → IsLinIndepExistsPred20 → IsComplexAnalyticExistsPred80 → IsCardExistsPred62 → IsDiffExistsPred10
def IsMatrixLinearEqPred274 : Prop := IsCompactEventuallyPred → IsCardExistsPred62 → IsDiffAbsExistsPred → IsMatrixLinearExistsPred80
def IsMatrixLinearEqPred542 : Prop := IdealClosedMatrixStruct → ComplexAnalyticStruct12 → IsIdealPrimeEqZeroPred → IsPrimeInjExistsPred → IdealPrimeStruct62 → IsIdealPrimeAbsExistsPred → IsMatrixLinearEqPred1664 → IsConvexMeasureLePred74

theorem all (convex_measure_eq_lem_6468 : IdealClosedMatrixStruct) (dom : MatrixLinearNs1186) (core_arithmetic_eq_lem_8278 : ContClosedLogStruct) (rat : MvpolyPolyAnalyticStruct4) (conn : Z.IsConvexMeasureExistsPred152) (dim : IsCardExistsPred108) (schemes_curves_eq_zero_of_diff_on_diff_lem : IsDiffAnalyticSubmoduleNeZeroPred) (fact : IsDiffAnalyticSubmoduleNeZeroPred → IsDiffDerivInjEventuallyPred) (matrix_linear_eq_lem_9946 : IsDiffAnalyticSubmoduleNeZeroPred → IsCardExistsPred108 → IsDiffLePred) (h_step_hyp_44756 : IsDiffAnalyticSubmoduleNeZeroPred → IsCardExistsPred108 → IsIdealDiffPrimeIffPred)
    (measurableDef_2 : Z.IsConvexMeasureIffPred6) (val_lt_lem_294 : Z.IsConvexMeasureIffPred6 → PolynomialRingsStruct452) (artin_galois_le_of_submodule_sum_lem : IsLinIndepExistsPred20)
    (matrixDef_316 : IsTotDegNormExistsPred) (thm : IsComplexAnalyticEqPred274) (h_step_hyp_1090 : IsDiffAnalyticSubmoduleNeZeroPred → IsDerivInjExistsPred4) (matrix_linear_prop_lem_1924 : IsCompactEventuallyPred) (complex_analytic_iff_of_mvpoly_poly_lem_6 : IsComplexAnalyticEqPred48) (matrixDef_52 : IsInjExistsPred22) (h_step_hyp_57076 : IsSubmoduleSumExistsPred4) (char : SubmoduleSumStruct6) (h_integrable_hyp_88 : ComplexAnalyticStruct12) (core : IsPolynomialRingsLePred174) (norm_integral_eq_of_measurable_lem : MatrixLinearNs2598) (tac_step_4 : CoreArithmeticNs2920)
    (h_step_hyp_59100 : IsComplexAnalyticEqPred192) (matrix_linear_eq_lem_458 : IdealClosedMatrixStruct → IdealPrimeStruct14) (core_arithmetic_eq_of_tendsto_lem : IsComplexAnalyticEqPred152) (matrix_linear_prop_of_diff_lem_2 : IdealClosedMatrixStruct → IsPolynomialRingsLePred174 → IsIdealPrimeEqZeroPred) (mvpolyPolyIdealDef_66 : IdealClosedMatrixStruct → MatrixLinearNs1186 → IsPrimeInjExistsPred) (core_arithmetic_eq_lem_9110 : IdealSubmodulePrimeStruct2) (matrixDef_710 : IsComplexAnalyticEqPred) (core_arithmetic_eq_lem_20068 : IsContExistsPred12) 
    (core_arithmetic_exists_lem_182 : IsContExistsPred12 → IsDiffAnalyticSubmoduleNeZeroPred → IsMatrixLinearExistsPred588) (triv : IsContExistsPred12 → IsMatrixLinearExistsPred588 → IsLogNormNeZeroPred) (root : IsDiffAnalyticSubmoduleNeZeroPred → IsPolyDiffExistsPred)
    (zc : IsAbsExistsPred292) (cone : IsLinIndepExistsPred20 → IsCardExistsPred108 → IsDiffAbsExistsPred) (core_arithmetic_eq_lem_19028 : IsMatrixLinearEqPred526) (grp : IsMatrixLinearEqPred1392) (sqrt_norm_le_lem_4 : IsMatrixLinearEqPred1112) (submoduleDef_248 : IsMatrixLinearEqPred586) (core_arithmetic_le_lem_5074 : IsMatrixLinearEqPred1316) (mvpoly_poly_supp_mem_lem_26 : IsMatrixLinearEqPred1254) (hz : IsMatrixLinearEqPred1822) (val_fld_1168 : IsMatrixLinearEqPred1178) (matrix_linear_eq_lem_10600 : IsMatrixLinearEqPred1480) (rk : IsMatrixLinearEqPred1140)
    (matrix_linear_eq_lem_12450 : IsMatrixLinearEqPred964) (abelianHeightsDef_700 : IsMatrixLinearEqPred546) (combinatoricsGraphDef_160 : IsMatrixLinearEqPred508) (pre : IsMatrixLinearEqPred1032) (abs_mem_lem_204 : IsSubmoduleEqPred16) (matrix_linear_prop_lem_2426 : IsMatrixLinearEqPred1806) (abs_exists_lem_314 : IsMatrixLinearEqPred22) (h_step_hyp_3174 : IsMatrixLinearEqPred1332) (matrix_linear_le_lem_368 : IsMatrixLinearEqPred1648) (norm_exists_lem_134 : IsMatrixLinearEqPred1564)
    (val_fld_5344 : IsMatrixLinearEqPred274) (conv : IsMatrixLinearEqPred542) : IsMatrixLinearExistsPred644 ∧ IsMatrixLinearExistsPred16 ∧ IsFinrankSubmoduleAbsLePred ∧ IsMatrixLinearIffPred50 ∧ IsMatrixLinearEqPred1664 ∧ IsConvexMeasureLePred74 ∧ IsDiffExistsPred10 ∧ IsMatrixLinearExistsPred80 ∧ IsConvexMeasureEventuallyPred16 := by
  have fact := fact schemes_curves_eq_zero_of_diff_on_diff_lem
  have h_step_hyp_44756 := h_step_hyp_44756 schemes_curves_eq_zero_of_diff_on_diff_lem dim
  have core_arithmetic_exists_lem_182 := core_arithmetic_exists_lem_182 core_arithmetic_eq_lem_20068 schemes_curves_eq_zero_of_diff_on_diff_lem
  have cone := cone artin_galois_le_of_submodule_sum_lem dim
  have thm := thm dim schemes_curves_eq_zero_of_diff_on_diff_lem fact matrixDef_316
  have complex_analytic_iff_of_mvpoly_poly_lem_6 := complex_analytic_iff_of_mvpoly_poly_lem_6 dim schemes_curves_eq_zero_of_diff_on_diff_lem h_step_hyp_44756 (val_lt_lem_294 measurableDef_2) thm (h_step_hyp_1090 schemes_curves_eq_zero_of_diff_on_diff_lem) matrix_linear_prop_lem_1924 conn
  have core_arithmetic_eq_lem_19028 := core_arithmetic_eq_lem_19028 schemes_curves_eq_zero_of_diff_on_diff_lem thm h_integrable_hyp_88 cone
  have grp := grp cone core_arithmetic_eq_lem_19028
  have submoduleDef_248 := submoduleDef_248 cone core_arithmetic_eq_lem_19028
  have core_arithmetic_le_lem_5074 := core_arithmetic_le_lem_5074 core_arithmetic_eq_lem_20068 (triv core_arithmetic_eq_lem_20068 core_arithmetic_exists_lem_182) cone grp (sqrt_norm_le_lem_4 core_arithmetic_eq_lem_20068 core_arithmetic_exists_lem_182 cone core_arithmetic_eq_lem_19028) submoduleDef_248
  have mvpoly_poly_supp_mem_lem_26 := mvpoly_poly_supp_mem_lem_26 core_arithmetic_eq_lem_20068 core_arithmetic_eq_lem_19028 core_arithmetic_le_lem_5074
  have hz := hz core_arithmetic_eq_lem_8278 cone core_arithmetic_eq_lem_19028 submoduleDef_248 mvpoly_poly_supp_mem_lem_26
  have matrix_linear_eq_lem_10600 := matrix_linear_eq_lem_10600 h_integrable_hyp_88 cone core_arithmetic_eq_lem_19028 mvpoly_poly_supp_mem_lem_26
  have rk := rk zc dim fact (matrix_linear_eq_lem_9946 schemes_curves_eq_zero_of_diff_on_diff_lem dim) h_step_hyp_44756 cone matrix_linear_eq_lem_10600
  have pre := pre matrixDef_52 cone core_arithmetic_eq_lem_19028 mvpoly_poly_supp_mem_lem_26 (matrix_linear_eq_lem_12450 matrix_linear_prop_lem_1924 cone hz matrix_linear_eq_lem_10600) (combinatoricsGraphDef_160 matrixDef_52 cone grp mvpoly_poly_supp_mem_lem_26 (abelianHeightsDef_700 cone))
  have matrix_linear_prop_lem_2426 := matrix_linear_prop_lem_2426 zc dim h_step_hyp_44756 cone rk
  have matrix_linear_le_lem_368 := matrix_linear_le_lem_368 schemes_curves_eq_zero_of_diff_on_diff_lem cone (abs_mem_lem_204 zc dim h_step_hyp_57076 char cone rk) matrix_linear_prop_lem_2426 (abs_exists_lem_314 zc dim schemes_curves_eq_zero_of_diff_on_diff_lem rat cone rk) (h_step_hyp_3174 core_arithmetic_eq_lem_20068 (root schemes_curves_eq_zero_of_diff_on_diff_lem) cone pre matrix_linear_prop_lem_2426)
  exact ⟨matrix_linear_eq_lem_4018 core_arithmetic_exists_lem_182, val_fld_1168 core_arithmetic_eq_lem_8278 core_arithmetic_eq_lem_20068 cone core_arithmetic_eq_lem_19028 core_arithmetic_le_lem_5074 hz, rk, pre, matrix_linear_le_lem_368, 
    conv convex_measure_eq_lem_6468 h_integrable_hyp_88 (matrix_linear_prop_of_diff_lem_2 convex_measure_eq_lem_6468 core) (mvpolyPolyIdealDef_66 convex_measure_eq_lem_6468 dom) (h_step_hyp_59100 convex_measure_eq_lem_6468 dom norm_integral_eq_of_measurable_lem tac_step_4) (core_arithmetic_eq_of_tendsto_lem convex_measure_eq_lem_6468 dom core (matrix_linear_eq_lem_458 convex_measure_eq_lem_6468)) matrix_linear_le_lem_368, norm_exists_lem_134 dim artin_galois_le_of_submodule_sum_lem thm complex_analytic_iff_of_mvpoly_poly_lem_6,
    val_fld_5344 matrix_linear_prop_lem_1924 complex_analytic_iff_of_mvpoly_poly_lem_6 cone, matrixDef_710 core_arithmetic_eq_lem_9110⟩
end PolynomialRingsNs2250.V
