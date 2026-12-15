import Proofs.PolynomialRings.ArtinGaloisNs880LinearRecurrenceNs94
import Proofs.ArtinGalois.TensorLiouvilleNs180CoreArithmeticNs82
import Proofs.MatrixLinear.BinaryPolynomialMatrixLinearStruct116

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs3102
open Matrix Complex Polynomial
open ArtinGaloisNs880 (MatrixLinearNs2040 MatrixLinearNs2044 matrix_linear_prop_lem_28 polynomialRingsDef_620 ev IsMvpolyPolySumEqPred2)
open TensorLiouvilleNs180 (ConvexMeasureConeNs2 One IsMvpolyPolyCoeffNeZeroPred)
open PolynomialRingsNs1684 (ArtinGaloisNs2550)
open Lie (matrix_linear_le_of_matrix_lem_2 MatrixLinearNs34)
open NormedSpace (exp)

def CoreArithmeticNs3204 {V : Type} [Sub V] (B : V → V → V) : V → V → Prop := Relation.ReflTransGen fun x y => B x y = y - x ∨ B x y = x - y
variable {n m : ℕ}
abbrev coeff_deg_sum_mem_lem (α : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) ℂ := α.map Rat.cast
def core_arithmetic_le_lem_90 (y : IsPolynomialRingsEqPred490 n ℝ) : IsPolynomialRingsEqPred490 n ℂ := -I • mvpoly_poly_eq_lem_10 y
def deriv_coeff_abs_mem_lem (A : CoreArithmeticNs1920 n ℂ) (z : ℂ) : CoreArithmeticNs1920 n ℂ := 1 + (z - 1) • (2 : ℂ)⁻¹ • (A ^ 2 + A) + (z⁻¹ - 1) • (2 : ℂ)⁻¹ • (A ^ 2 - A)
def mvpoly_poly_eq_lem_1066 (Q : MatrixLinearNs2040 n ℂ) (A : CoreArithmeticNs1920 n ℂ) : ℂ := MvPolynomial.eval (fun i => A i.1 i.2) Q
def wittSubspaceDef_28 {p : ℕ} [Fact p.Prime] (j : ℚ_[p] →+* ℂ) (a : CoreArithmeticNs1920 n ℤ_[p]) : CoreArithmeticNs1920 n ℂ := (matrix_linear_prop_lem_28 a).map j
def PolynomialRingsStruct214 (g : CoreArithmeticNs1920 n ℂ) : Prop := ∀ z ∈ Subgroup.closure {z : ℂˣ | z.1 ∈ spectrum ℂ g}, IsOfFinOrder z → z = 1
section
variable (L : MatrixMatrixSumStruct n)
def ArtinGaloisNs2546 (x : IsPolynomialRingsEqPred490 n ℂ) : Prop := ad L ℂ x ^ 3 = ad L ℂ x
def MatrixLinearNs974 : Submonoid (CoreArithmeticNs1920 n ℂ) := .closure (Set.range fun a => exp (ad L ℂ a))
def PolynomialRingsNs988 {r : ℕ} (e f : Fin r → IsPolynomialRingsEqPred490 n ℂ) (σ : ℂ ≃+* ℂ) (a : IsPolynomialRingsEqPred490 n ℂ) : Prop := ∀ i, matrix_linear_le_of_matrix_lem_2 L ℂ a (σ ∘ e i) = 0 ∧ matrix_linear_le_of_matrix_lem_2 L ℂ a (σ ∘ f i) = 0
structure CoreArithmeticNs3162 (μ : IsPolynomialRingsEqPred490 n ℂ) (k : ℕ) {d : ℕ} (R : CoreArithmeticNs1920 d (MatrixLinearNs2040 n ℂ)) (derivDef_48 : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] CoreArithmeticNs1920 d ℂ) : Prop where
  mul : ∀ g ∈ MatrixLinearNs974 L, ∀ h, R.map (mvpoly_poly_eq_lem_1066 · (g * h)) = R.map (mvpoly_poly_eq_lem_1066 · g) * R.map (mvpoly_poly_eq_lem_1066 · h)
  lie : ∀ a b, derivDef_48 (matrix_linear_le_of_matrix_lem_2 L ℂ a b) = derivDef_48 a * derivDef_48 b - derivDef_48 b * derivDef_48 a
  ex : ∀ a, R.map (mvpoly_poly_eq_lem_1066 · (exp (ad L ℂ a))) = exp (derivDef_48 a)
  wt : ∀ (P P' : CoreArithmeticNs1920 n ℂ) a x (q : ℂ[X]) h, P' * P = 1 → P * diagonal a * P' ∈ MatrixLinearNs974 L → ad L ℂ h = P * diagonal x * P' →
    (∀ J : Fin k → Fin n, q.eval (∏ s, a (J s)) = ∑ s, x (J s)) → aeval (R.map (mvpoly_poly_eq_lem_1066 · (P * diagonal a * P'))) q = derivDef_48 h
  top : (k : ℂ) ∈ spectrum ℂ (derivDef_48 μ) ∧ ∀ x, ArtinGaloisNs2546 L x → (ad L ℂ x ^ 2).trace = (ad L ℂ μ ^ 2).trace → (k : ℂ) ∈ spectrum ℂ (derivDef_48 x) →
    CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 L ℂ) μ x
end

def IsPrimeDvdPred16 : Prop := ∀ (n p : ℕ) [Fact p.Prime] (j : ℚ_[p] →+* ℂ) (a : CoreArithmeticNs1920 n ℤ_[p]), (∀ i i', (2 * p : ℤ_[p]) ∣ (a - 1) i i') → PolynomialRingsStruct214 (wittSubspaceDef_28 j a)
def IsHasDerivEventuallyPred4 : Prop := ∀ (n p : ℕ) [Fact p.Prime] (j : ℚ_[p] →+* ℂ) (𝒮 : Set (CoreArithmeticNs1920 n ℤ_[p])) (Q : MatrixLinearNs2040 n ℂ), (∀ a ∈ 𝒮, mvpoly_poly_eq_lem_1066 Q (wittSubspaceDef_28 j a) = 0) →
  (∀ a, (∀ m : ℕ, ∃ b ∈ 𝒮, ∀ i i', (p : ℤ_[p]) ^ m ∣ a i i' - b i i') → mvpoly_poly_eq_lem_1066 Q (wittSubspaceDef_28 j a) = 0) ∧
  ∀ Θ, (∀ Q', (∀ a ∈ 𝒮, ev (RingHom.id _) Q' (matrix_linear_prop_lem_28 a) = 0) → polynomialRingsDef_620 j Q' Θ) → ∀ t : ℂ, mvpoly_poly_eq_lem_1066 Q (exp (t • Θ)) = 0
def IsMvpolyPolyIdealExistsPred158 : Prop := ∀ (n : ℕ) (Φ : ℕ ⊕ ℕ → MvPolynomial (Fin n) ℂ) (𝔞 : Ideal (MvPolynomial (Fin n) ℂ)) (c : ℕ ⊕ ℕ → ℂ),
  (∀ j, Φ (.inl j) = ∑ i, .X i ^ j) → (∀ F, MvPolynomial.aeval Φ F ∈ 𝔞 → MvPolynomial.eval c F = 0) →
  ∃ x, (∀ f ∈ 𝔞, MvPolynomial.eval x f = 0) ∧ ∀ s, MvPolynomial.eval x (Φ s) = c s
def IsTendstoEventuallyPred2 : Prop := ∀ r (A : Matrix (Fin r) (Fin r) ℤ), Lie.CombinatoricsGraphAlgNs A → ¬ (Aᵀ = A ∧ 2 ≤ r) → ∃ μ₀, ∀ μ, Lie.IsAbsLePred64 A μ → μ ≠ 0 → Lie.IsMatrixLinearExistsPred280 A μ μ₀

def IsLinearRecurrenceMemPred10 : Prop := ∀ D : PolynomialRingsNs280, (∀ g ∈ MatrixLinearNs974 D.L, MatrixLinearNs34 D.L g ∧ g⁻¹ ∈ MatrixLinearNs974 D.L ∧ ∀ x, ArtinGaloisNs2546 D.L x → CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 D.L ℂ) x (g *ᵥ x)) ∧
  (∀ y ∈ D.X, ArtinGaloisNs2546 D.L (core_arithmetic_le_lem_90 y) ∧ CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 D.L ℂ) (core_arithmetic_le_lem_90 D.y₀) (core_arithmetic_le_lem_90 y)) ∧ ∀ x x', CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 D.L ℂ) x x' → CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 D.L ℂ) x' x ∧ (ArtinGaloisNs2546 D.L x → ArtinGaloisNs2546 D.L x')
def IsPolynomialRingsEqPred18 : Prop := ∀ (D : PolynomialRingsNs280) μ, ArtinGaloisNs2546 D.L μ → ∃ k d R derivDef_48, CoreArithmeticNs3162 D.L μ k (d := d) R derivDef_48
def IsLinearRecurrenceMemPred14 : Prop := ∀ (D : PolynomialRingsNs280) g, MatrixLinearNs34 D.L g → PolynomialRingsStruct214 g → g ∈ MatrixLinearNs974 D.L
def IsFinrankPrimeValExistsPred : Prop := ∀ (D : PolynomialRingsNs280) (d : ℕ) (derivDef_48 : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] CoreArithmeticNs1920 d ℂ) x x', (∀ a b, derivDef_48 (matrix_linear_le_of_matrix_lem_2 D.L ℂ a b) = derivDef_48 a * derivDef_48 b - derivDef_48 b * derivDef_48 a) →
  (∀ Q, ArtinGaloisNs880.MatrixLinearNs92 D Q → MvPolynomial.aeval x Q = MvPolynomial.aeval x' Q) → ∀ t : ℂ, (exp (t • derivDef_48 x)).trace = (exp (t • derivDef_48 x')).trace
def IsMatrixInjExistsPred : Prop := ∀ (D D' : PolynomialRingsNs280) α, (∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) → Function.Injective α.mulVec →
  Top.PolynomialRingsNs232 D' (LinearMap.range α.mulVecLin) → ∃ β : Matrix (Fin D.n) (Fin D'.n) ℂ, β * coeff_deg_sum_mem_lem α = 1 ∧
    ∀ x, β * ad D'.L ℂ x = ad D.L ℂ (β *ᵥ x) * β
def MatrixStruct62 : Prop := ∀ (D : PolynomialRingsNs280) E r A (P : Lie.MatrixLinearNs946 D.L D.y₀ E (r := r) A ⊤), ¬ (Aᵀ = A ∧ 2 ≤ r) → ∀ x x', ArtinGaloisNs2546 D.L x → ArtinGaloisNs2546 D.L x' →
  (∀ σ, PolynomialRingsNs988 D.L P.e P.f σ x ↔ PolynomialRingsNs988 D.L P.e P.f σ x') → CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 D.L ℂ) x x'
def IsLinearRecurrenceEqPred230 : Prop := BinaryPolynomial.IsArtinGaloisExistsPred68 → IsLinearRecurrenceMemPred10 → IsTendstoEventuallyPred2 → MatrixStruct62
def IsSubmoduleMatrixInjIffPred : Prop := ∀ (D : PolynomialRingsNs280) E r A (P : Lie.MatrixLinearNs946 D.L D.y₀ E (r := r) A ⊤), Lie.CombinatoricsGraphNs366 E → D.y₀ ≠ 0 → Lie.Ab A (Set.range P.μ) →
  ∃ (D' : PolynomialRingsNs280) (α : _), Top.SchemesCurvesNs922 D D' α 0 ∧ Function.Injective α.mulVec ∧ Nonempty (Top.CoreArithmeticNs228 D' E) ∧ Lie.ConvexMeasureNs18 D'.L ∧
    (∀ σ, ∃ K : Submodule ℂ (IsPolynomialRingsEqPred490 D'.n ℂ), (∀ x, ∀ y ∈ K, matrix_linear_le_of_matrix_lem_2 D'.L ℂ x y ∈ K) ∧ ∀ a, coeff_deg_sum_mem_lem α *ᵥ a ∈ K ↔ PolynomialRingsNs988 D.L P.e P.f σ a) ∧
    ∀ c, ad D'.L ℂ c * coeff_deg_sum_mem_lem α = 0 → (∀ b, ad D'.L ℂ b * coeff_deg_sum_mem_lem α = 0 → matrix_linear_le_of_matrix_lem_2 D'.L ℂ c b = 0) → c = 0
def IsMatrixEqZeroPred4 (D D' : PolynomialRingsNs280) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop := ∀ x h h', ArtinGaloisNs2546 D'.L (coeff_deg_sum_mem_lem α *ᵥ x) → CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 D'.L ℂ) (coeff_deg_sum_mem_lem α *ᵥ x) h' →
  ad D'.L ℂ h' * coeff_deg_sum_mem_lem α = coeff_deg_sum_mem_lem α * ad D.L ℂ h → (∀ b, ad D'.L ℂ b * coeff_deg_sum_mem_lem α = 0 → matrix_linear_le_of_matrix_lem_2 D'.L ℂ h' b = 0) → CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 D.L ℂ) x h
def IsSubmoduleExistsPred72 : Prop := ∀ D : PolynomialRingsNs280, D.CoreArithmeticNs236 ⊤ D.y₀ → ∃ D' α U₀, D.Hom D' α ∧ Function.Injective α.mulVec ∧ Top.ArtinGaloisNs1640 D' U₀ ∧
  (∀ x, α *ᵥ x ∈ U₀) ∧ IsMatrixEqZeroPred4 D D' α
def IsLinearRecurrenceEqPred68 : Prop := Lie.IsFinrankClosedConvexExistsPred → Lie.IsMatrixLinearExistsPred480 → Lie.IsMatrixExistsPred228 → Top.IsFinrankExistsPred134 → Top.TensorLiouvilleNs96 → IsLinearRecurrenceMemPred10 → IsMatrixInjExistsPred → MatrixStruct62 → IsSubmoduleMatrixInjIffPred → IsSubmoduleExistsPred72

def IsInjExistsPred20 : Prop := (∀ (D : PolynomialRingsNs280) U y, D.CoreArithmeticNs236 U y → ∃ (D₁ : PolynomialRingsNs280) (α : _), MatrixLinearNs806.PolynomialRingsNs756 D₁ D ⊤ α D₁.y₀ y ∧ Function.Injective α.mulVec ∧
    U = LinearMap.range α.mulVecLin) ∧ ∀ (D₁ D : PolynomialRingsNs280) (C₁ : D₁.LinearRecurrenceNs6) (C : D.LinearRecurrenceNs6) α y₁ y, MatrixLinearNs806.PolynomialRingsNs756 D₁ D ⊤ α y₁ y →
  (∀ σ u₁ u, C₁.SchemesCurvesNs244 σ y₁ y₁ u₁ → C.SchemesCurvesNs244 σ y y u → CoreArithmeticNs2200 u₁ u α α) ∧
  ∀ k, (Function.Injective α.mulVec → C.ArtinGaloisNs846 k y → ∃ k', k ≤ k' ∧ C₁.ArtinGaloisNs846 k' y₁) ∧
    (D₁.Hom D α → y = submoduleMatrixMatrixDef_2 α *ᵥ y₁ → C₁.ArtinGaloisNs846 k y₁ → ∃ k', k ≤ k' ∧ C.ArtinGaloisNs846 k' y)
def AnalyticSubmoduleStruct : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) k y (l : ℕ) [Fact l.Prime], C.ArtinGaloisNs846 k y → ∃ ρ : (ℂ ≃+* ℂ) → CoreArithmeticNs1920 D.n ℤ_[l],
  (∀ σ, ConvexMeasureConeNs2 k σ → (∀ a, MatrixLinearNs2044 C σ y y a ↔ a = ρ σ) ∧ MatrixLinearNs34 D.L (ρ σ) ∧ (∀ i : ℕ, ρ (σ ^ i) = ρ σ ^ i) ∧
    ∀ u, C.SchemesCurvesNs244 σ y y u → ∀ j i i', (l : ℤ_[l]) ^ j ∣ ρ σ i i' - u (l ^ j) i i') ∧
  ∀ (k' : Top.CoreArithmeticNs2402) (r m : ℕ) σ, FiniteDimensional ℚ k' → k ≤ k' → 0 < r → ConvexMeasureConeNs2 k' σ → ∃ (q : ℕ) (v : ArtinGaloisNs2550 q), ¬ q ∣ r ∧ One v k' ∧
    ∀ i i', (l : ℤ_[l]) ^ m ∣ ρ σ i i' - ρ v.σ i i'
def IsMatrixDetExistsPred54 (S : WittSubspaceNs1120) : Prop := ∀ D, Top.IsMvpolyPolyMvpolyExistsPred18 D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∀ y k, CoreArithmeticNs1450.CoreArithmeticNs3798 D r₀ y → (S.C D).ArtinGaloisNs846 k y →
  ∃ (c r : ℕ) (k' : Top.CoreArithmeticNs2402), 0 < r ∧ FiniteDimensional ℚ k' ∧ ∀ q (v : ArtinGaloisNs2550 q), ¬ q ∣ r → One v k' → ∃ (e N : ℕ) (δ : CoreArithmeticNs1920 D.n ℚ),
    0 < e ∧ 0 < N ∧ MatrixLinearNs34 D.L (coeff_deg_sum_mem_lem δ) ∧ (minpoly ℚ δ).Separable ∧ (∀ b ∈ IsMvpolyPolyCoeffNeZeroPred δ, ‖b‖ = 1 ∧ IsIntegral ℤ (q ^ c * b)) ∧
    ∀ (l : ℕ) [Fact l.Prime] (j : ℚ_[l] →+* ℂ) a, l ≠ q → MatrixLinearNs2044 (S.C D) v.σ y y a → ∃ W ∈ MatrixLinearNs974 D.L, W * coeff_deg_sum_mem_lem δ ^ e = wittSubspaceDef_28 j a ^ N * W
def IsLinearRecurrenceEqPred154 : Prop := MatrixLinearNs806.PolynomialRingsNs736 → TensorLiouvilleNs180.IsDetSeparableNormNeZeroPred2 → TensorLiouvilleNs180.IsMvpolyPolyMatrixEventuallyPred → TensorLiouvilleNs180.IsAbelianHeightsLtPred4 → IsPrimeDvdPred16 → IsLinearRecurrenceMemPred14 → ∀ S, ArtinGaloisNs1064.IsPrimeExistsPred8 S → IsMatrixDetExistsPred54 S
def IsValExistsPred46 (S : WittSubspaceNs1120) : Prop := ∀ D, Top.IsMvpolyPolyMvpolyExistsPred18 D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∀ y k, CoreArithmeticNs1450.CoreArithmeticNs3798 D r₀ y → (S.C D).ArtinGaloisNs846 k y →
  ∀ (l : ℕ) [Fact l.Prime] (j : ℚ_[l] →+* ℂ), ∃ h, CoreArithmeticNs3204 (matrix_linear_le_of_matrix_lem_2 D.L ℂ) (core_arithmetic_le_lem_90 y) h ∧ ∀ Q,
    (∀ σ a, ConvexMeasureConeNs2 k σ → MatrixLinearNs2044 (S.C D) σ y y a → mvpoly_poly_eq_lem_1066 Q (wittSubspaceDef_28 j a) = 0) → ∀ z, z ≠ 0 → mvpoly_poly_eq_lem_1066 Q (deriv_coeff_abs_mem_lem (ad D.L ℂ h) z) = 0
def IsLinearRecurrenceEqPred46 : Prop := TensorLiouvilleNs180.IsMvpolyPolyMatrixEventuallyPred → TensorLiouvilleNs180.IsPrimeNatDegNormExistsPred → IsPrimeDvdPred16 → IsHasDerivEventuallyPred4 → IsMvpolyPolyIdealExistsPred158 → IsLinearRecurrenceMemPred10 → IsPolynomialRingsEqPred18 → IsLinearRecurrenceMemPred14 → IsFinrankPrimeValExistsPred → AnalyticSubmoduleStruct → ∀ S, IsMatrixDetExistsPred54 S → IsMvpolyPolySumEqPred2 S → IsValExistsPred46 S
def IsSubmodulePrimeExistsPred6 (S : WittSubspaceNs1120) : Prop := ∀ D y k, (S.C D).ArtinGaloisNs846 k y → ∀ (l : ℕ) [Fact l.Prime] (j : ℚ_[l] →+* ℂ), ∃ (s : ℕ) (Z : Fin s → IsPolynomialRingsEqPred490 D.n ℂ)
  (g : CoreArithmeticNs1920 D.n ℂ), (∀ i, Z i ∈ Submodule.span ℂ (mvpoly_poly_eq_lem_10 '' (matrixLinearDef_666 (D.submoduleDef_14 y) : Set (IsPolynomialRingsEqPred490 D.n ℝ))) ∧ ad D.L ℂ (Z i) ^ 3 = 0) ∧
  g = (List.ofFn fun i => D.e2 (Z i)).prod ∧ ∀ (A : CoreArithmeticNs1920 D.n ℚ) (Q : MatrixLinearNs2040 D.n ℂ), (∀ a, A *ᵥ a ∈ D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y)) →
    (∀ σ a, ConvexMeasureConeNs2 k σ → MatrixLinearNs2044 (S.C D) σ y y a → mvpoly_poly_eq_lem_1066 Q (wittSubspaceDef_28 j a * coeff_deg_sum_mem_lem A) = 0) →
    ∀ z : ℂ, z ≠ 0 → mvpoly_poly_eq_lem_1066 Q (g * (1 + (z - 1) • D.mvpoly_poly_coeff_ne_zero_lem y + (z⁻¹ - 1) • D.pm y) * g⁻¹ * coeff_deg_sum_mem_lem A) = 0
def IsLinearRecurrenceEqPred116 : Prop := MatrixLinearNs806.IsMvpolyPolyExistsPred266 → MatrixLinearNs806.PolynomialRingsNs736 → IsMatrixLinearEqPred1402 → CoreArithmeticNs1450.IsPrimeExistsPred156 → IsLinearRecurrenceMemPred10 → IsInjExistsPred20 → AnalyticSubmoduleStruct → IsSubmoduleExistsPred72 → ∀ S, IsValExistsPred46 S → IsSubmodulePrimeExistsPred6 S
def IsLinearRecurrenceEqPred126 : Prop := ∀ S, IsSubmodulePrimeExistsPred6 S → CoreArithmeticNs1450.IsMvpolyPolySubmoduleExistsPred24 S

end PureShimura.ArtinGaloisNs3102
