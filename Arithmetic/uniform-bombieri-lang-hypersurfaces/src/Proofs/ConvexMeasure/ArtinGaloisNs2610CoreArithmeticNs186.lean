import Proofs.CoreArithmetic.ArtinGaloisNs2610PointsArtinGaloisNs2378

noncomputable section

open Polynomial Finset Function Filter Topology MeasureTheory
open scoped Classical ENNReal

namespace Arithmetic2.ArtinGaloisNs2610

def CoreArithmeticNs186 (P : ∀ (L : Type) [Field L] (e n : ℕ) [NeZero n], CoreArithmeticPointsNs L e n → AbsoluteValue L ℝ → Prop) : Prop :=
  ∀ (L : Type) [Field L] [IsAlgClosed L] [CharZero L] (e n : ℕ) [NeZero n] (Z : CoreArithmeticPointsNs L e n) (v : AbsoluteValue L ℝ),
    ArtinGaloisNs2378 v → (∃ t : L, 1 < v t) → P L e n Z v

def ConvexMeasureNs706 : Prop := ∀ (g : ℂ[X]) (h : ℂ → ℝ≥0∞) (W : Set ℂ), 1 ≤ g.natDegree → Measurable h → MeasurableSet W →
  ∫⁻ w in W, ((g - C w).roots.map fun z => h z / ‖(derivative g).eval z‖ₑ ^ 2).sum ≤
    ∫⁻ z in (fun z => g.eval z) ⁻¹' W, h z

def IsDerivNatDegSumNeZeroPred (k : Type) [Field k] : Prop := ∀ (g : k[X]) (T schemes_curves_prop_lem_1272 : Finset k) (s r R : k → k), 2 ≤ g.natDegree →
  (∀ b ∈ T, g.eval b = b) → (∀ b ∈ T, r b ≠ 0 → (derivative g).eval b = 1) →
  (∀ z, R z = ∑ b ∈ T, (s b / (z - b) + r b / (z - b) ^ 2)) →
  (∀ w ∉ schemes_curves_prop_lem_1272, ((g - C w).roots.map fun z => R z / (derivative g).eval z ^ 2).sum = R w) → ∀ b ∈ T, s b = 0 ∧ r b = 0
def IsConvexMeasureEqPred186 : Prop := IsDerivNatDegSumNeZeroPred ℂ
def ArtinGaloisNs68 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k], IsDerivNatDegSumNeZeroPred k

def PolynomialRingsNs106 : Prop := CoreArithmeticNs186 fun L _ _ _ _ Z v => ∀ (z : L) (s : ℝ), 0 < s →
  (∀ y y', v (y - z) ≤ s → v (y' - z) ≤ s → v (Z.f.eval y - Z.f.eval y') ≤ v (y - y') * Z.IsCoeffLtPred10 v z s) ∧
  (∀ w, v (w - Z.f.eval z) ≤ Z.convex_measure_prop_lem_12 v z s →
    ((Z.f - C w).roots.filter fun y => v (y - z) ≤ s).card = Z.IsAbsLePred28 v z s + 1) ∧
  (∀ k, v ((taylor z Z.f).coeff (k + 1)) * s ^ k ≤ Z.IsCoeffLtPred10 v z s) ∧
  v ((taylor z Z.f).coeff (Z.IsAbsLePred28 v z s + 1)) * s ^ Z.IsAbsLePred28 v z s = Z.IsCoeffLtPred10 v z s ∧
  v ((derivative Z.f).eval z) = Z.IsCoeffLtPred10 v z 0

def CoreArithmeticNs908 : Prop := CoreArithmeticNs186 fun _ _ _ _ _ Z v => (∀ i, 1 ≤ Z.IsCoeffLtPred10 v (Z.x i) (v (Z.x i - Z.x (i + 1)))) ∧
  (∀ i, Z.IsCoeffLtPred10 v (Z.x i) (v (Z.x i - Z.x (i + 1))) = 1 → ∀ a, v (Z.x a - Z.x i) ≤ v (Z.x i - Z.x (i + 1))) ∧
  1 ≤ ∏ t, Z.IsCoeffLtPred10 v (Z.x t) (Z.polynomial_rings_eq_lem_2 v t) ∧
  ∀ a, v (Z.x a - Z.x 0) ≤ v (Z.x 0 - Z.x 1) * ∏ i, Z.IsCoeffLtPred10 v (Z.x i) (v (Z.x i - Z.x (i + 1)))

def IsValAbsExistsPred8 : Prop := CoreArithmeticNs186 fun _ _ _ n _ Z v => (1 < v Z.sumDef_10 ∨ ∃ sum_mem_of_ideal_lem_10, Z.Chain2 v sum_mem_of_ideal_lem_10) ∧
  ∀ (b : ℕ → ZMod n) (s : ℕ → ℝ), (∀ k, 0 < s k ∧ Z.convex_measure_prop_lem_12 v (Z.x (b (k + 1))) (s (k + 1)) = s k ∧
    v (Z.x (b (k + 1) + 1) - Z.x (b k)) ≤ s k) → (1 < v Z.sumDef_10 → ∃ k, s k < Z.polynomial_rings_eq_lem_2 v (b k)) ∧
    ∀ sum_mem_of_ideal_lem_10, Z.Chain2 v sum_mem_of_ideal_lem_10 → sum_mem_of_ideal_lem_10 (b 0) ≤ s 0 → ∀ ε > 0, ∃ k, |s k - sum_mem_of_ideal_lem_10 (b k)| < ε

def WittSubspaceAtPrimeNs : Prop := CoreArithmeticNs186 fun _ _ _ n _ Z v => ∀ sum_mem_of_ideal_lem_10, Z.Chain2 v sum_mem_of_ideal_lem_10 →
  (∀ a b, v (Z.x a - Z.x b) ≤ sum_mem_of_ideal_lem_10 a → sum_mem_of_ideal_lem_10 b = sum_mem_of_ideal_lem_10 a ∧ v (Z.x (a - 1) - Z.x (b - 1)) ≤ sum_mem_of_ideal_lem_10 (a - 1)) ∧
  ∀ a₀ b₀, a₀ ≠ b₀ → v (Z.x a₀ - Z.x b₀) < sum_mem_of_ideal_lem_10 a₀ → (∀ a j, sum_mem_of_ideal_lem_10 a ≤ v (Z.x a - Z.c j)) ∧ ∃ m : ℕ, m ∣ n ∧ m < n ∧
    (∀ a b, v (Z.x a - Z.x b) < sum_mem_of_ideal_lem_10 a ↔ ∃ k : ℕ, b = a + (k * m : ℕ)) ∧
    (∀ a b, a ≠ b → v (Z.x a - Z.x b) < sum_mem_of_ideal_lem_10 a → v (Z.x a - Z.x b) = Z.polynomial_rings_eq_lem_2 v a) ∧
    ∀ a, v (Z.sumDef_10 - 1) ≤ (Z.polynomial_rings_eq_lem_2 v a / sum_mem_of_ideal_lem_10 a) ^ (n / m)

def Dual : Prop := ∀ (L ι : Type) [Field L] [IsAlgClosed L] [Fintype ι] [Nonempty ι] (v : AbsoluteValue L ℝ)
  (B r : ι → L) (κ : ℝ), ArtinGaloisNs2378 v → Injective B → ∑ p, r p = 0 → 0 ≤ κ →
    (ConvexMeasurePermNs v B r κ ↔ ∀ β, IsCoreArithmeticLePred310 v B β → v (∑ p, r p * β p) ≤ κ)

def IsSumZmodExistsPred : Prop := CoreArithmeticNs186 fun L _ _ n _ Z v => ∀ r : ZMod n → L, ∑ a, r a = 0 → r ≠ 0 →
  ∃ M, 0 < M ∧ ConvexMeasurePermNs v Z.x r M ∧ ∃ a s, Z.Top v r M a s

def WittSubspaceNs68 : Prop := CoreArithmeticNs186 fun L _ _ n _ Z v => ∀ (r : ZMod n → L) (M : ℝ) (a : ZMod n), 0 < M → ConvexMeasurePermNs v Z.x r M →
  (∀ s < Z.polynomial_rings_eq_lem_2 v a, ¬ Z.Top v r M a s) ∧
  (∀ t : L, t ≠ 0 → ¬ Z.Top v r M a (v t) → ∀ᶠ s in 𝓝 (v t), ¬ Z.Top v r M a s) ∧
  ∀ s (T : Finset L), Z.Top v r M a s → ∃ z, v (z - Z.x a) = s ∧ matrixLinearDef_4 v Z.x z = s ∧
    v (artin_galois_exists_lem_16 Z.x r z) * s ^ 2 = M ∧ ∀ y ∈ T, s ≤ v (z - y)

def MatrixLinearNs86 : Prop := CoreArithmeticNs186 fun L _ e n _ Z _ => ∀ r : ZMod n → L, ∑ p, Z.push r p = 0 ∧
  (∀ w, (∀ p, w ≠ Z.B p) → artin_galois_exists_lem_16 Z.B (Z.push r) w =
    ((Z.f - C w).roots.map fun z => artin_galois_exists_lem_16 Z.x r z / (derivative Z.f).eval z ^ 2).sum) ∧
  ∀ g β, Z.Tangent2 g β → g.degree < e → ∑ p, Z.zmodZmodDef_236 r p * Z.ext g β p = 0

def Lift : Prop := CoreArithmeticNs186 fun _ _ _ _ _ Z v => ∀ z, (∀ p, Z.f.eval z ≠ Z.B p) →
  matrixLinearDef_4 v Z.B (Z.f.eval z) ≤ v ((derivative Z.f).eval z) * matrixLinearDef_4 v Z.x z ∧
  (matrixLinearDef_4 v Z.B (Z.f.eval z) = v ((derivative Z.f).eval z) * matrixLinearDef_4 v Z.x z →
    Z.convex_measure_prop_lem_12 v z (matrixLinearDef_4 v Z.x z) = matrixLinearDef_4 v Z.B (Z.f.eval z))

def FinPlaceStruct16 : Prop := CoreArithmeticNs186 fun _ _ _ _ _ Z v => ∀ r M a s', Z.MatrixLinearExpansionNs v r M → Z.Top v r M a s' →
  ∃ b s, Z.Top v r M b s ∧ Z.convex_measure_prop_lem_12 v (Z.x b) s = s' ∧ v (Z.x (b + 1) - Z.x a) ≤ s'
def IsConvexMeasureEqPred178 : Prop := CoreArithmeticNs186 fun _ _ _ _ _ Z v => ∀ r M sum_mem_of_ideal_lem_10, Z.MatrixLinearExpansionNs v r M → Z.Chain2 v sum_mem_of_ideal_lem_10 → ∀ a, ¬ Z.Top v r M a (sum_mem_of_ideal_lem_10 a)
def Below : Prop := CoreArithmeticNs186 fun _ _ _ _ _ Z v => ∀ r M sum_mem_of_ideal_lem_10, Z.MatrixLinearExpansionNs v r M → Z.Chain2 v sum_mem_of_ideal_lem_10 →
  (∀ a, ¬ Z.Top v r M a (sum_mem_of_ideal_lem_10 a)) → ∀ a s, s < sum_mem_of_ideal_lem_10 a → ¬ Z.Top v r M a s
def IsSumEqZeroPred : Prop := CoreArithmeticNs186 fun _ _ _ _ _ Z v => ∀ r κ, ∑ a, r a = 0 → 0 ≤ κ → ConvexMeasurePermNs v Z.B (Z.zmodZmodDef_236 r) κ →
  ConvexMeasurePermNs v Z.x r κ

def MatrixDetStruct : Prop := ∀ (L μ ν : Type) [Field L] [Fintype μ] [Fintype ν] (v : AbsoluteValue L ℝ)
  (A : Matrix μ μ L) (A' : Matrix μ ν L) (Y : Matrix μ ν L) (Y' : Matrix ν ν L), IsNonarchimedean v →
  (∀ (y : μ → L) (κ : ℝ), 0 ≤ κ → (∀ j, v (Matrix.vecMul y A j) ≤ κ) → (∀ j, v (Matrix.vecMul y A' j) ≤ κ) →
    ∀ i, v (y i) ≤ κ) → A * Y + A' * Y' = 0 → (∀ i j, v (Y i j) ≤ 1) → (∀ i j, v (Y' i j) ≤ 1) →
  ∀ (P : Matrix ν μ L) (P' : Matrix ν ν L), v (P * Y + P' * Y').det ≤ v (Matrix.fromBlocks A A' P P').det

def IsMatrixDetDegLePred : Prop := CoreArithmeticNs186 fun L _ e n _ Z v => ∀ (g : Fin e → L[X]) (β : Fin e → ZMod n → L),
  (∀ i, Z.Tangent2 (g i) (β i) ∧ (g i).degree < e ∧ IsCoreArithmeticLePred310 v Z.B (Z.ext (g i) (β i))) →
  v (Matrix.of fun i j => (g i).eval (Z.c j)).det * v Z.sumDef_10 ≤ v (Z.sumDef_10 - 1) * ∏ j, Z.sum_ne_zero_of_abs_lem v j

def IsCoeffZmodLePred : Prop := CoreArithmeticNs186 fun L _ e n _ Z v => ∀ (g : Fin e → L[X]) (β : Fin e → ZMod n → L),
  (∀ i, Z.Tangent2 (g i) (β i) ∧ v ((g i).coeff (e + 1)) ≤ v Z.f.leadingCoeff ∧ IsCoreArithmeticLePred310 v Z.B (Z.ext (g i) (β i))) →
  v (matrixDetDerivDef_4 Z.f g) ≤ v (Z.sumDef_10 - 1) * Z.bound v

def Smooth2 : Prop := ∀ (L : Type) [Field L] [CharZero L] (e n : ℕ) [NeZero n] (Z : MatrixLinearNs1942 L e n) (v : AbsoluteValue L ℝ)
  (g : Fin e → L[X]) (β : Fin e → ZMod n → L), ArtinGaloisNs2378 v → Z.CoreArithmeticNs1634 v →
  (∀ i, Z.Tangent2 (g i) (β i) ∧ (∀ k, v ((g i).coeff k) ≤ 1) ∧ ∀ a, v (β i a) ≤ 1) → v (matrixDetDerivDef_4 Z.f g) ≤ v (Z.sumDef_10 - 1)

def Count2 : Prop := ∀ u w : Multiset ℝ, u.card = w.card → (∀ y ∈ u, 0 < y) → (∀ y ∈ w, 0 < y) →
  (∀ τ, (w.filter (· ≤ τ)).card ≤ (u.filter (· ≤ τ)).card) → u.prod ≤ w.prod ∧ (u.prod = w.prod → u = w)

def IsConvexMeasureLePred16 : Prop := CoreArithmeticNs186 fun _ _ e n _ Z v => ∀ p ∈ polynomialRingsDef_906 e n,
  Z.bound v * v (Z.sumDef_294 p.2) * Z.wittSubspaceDef_534 v p ≤ 1 ∧ (Z.bound v * v (Z.sumDef_294 p.2) * Z.wittSubspaceDef_534 v p = 1 → Z.CoreArithmeticNs236 v p.2)

def IsConvexMeasureExistsPred : Prop := CoreArithmeticNs186 fun _ _ e n _ Z v => ∀ q W, Z.Place v q W → ∀ p ∈ polynomialRingsDef_906 e n,
  Z.size v W p ≤ q ∨ ∃ m : ℕ, Z.IsCoreArithmeticIffPred32 v q m ∧ ∀ a ∈ p.2, a + m ∉ p.2

def ConvexMeasureNs86 : Prop := CoreArithmeticNs186 fun _ _ e n _ Z v => ∀ q W S, Z.Place v q W → IsMatrixLinearExistsPred472 e n S →
  W ^ n * v (Z.matrixLinearDef_20 S) ≤ q ^ n ∧ (∀ m, Z.IsCoreArithmeticIffPred32 v q m → W ^ n * v (Z.matrixLinearDef_20 S) ≤ q ^ (n + 1)) ∧
  ∀ k, W ^ n * v (Z.matrixLinearDef_20 S) * v (Z.x k) ≤ 1

def Variants : Prop := CoreArithmeticNs186 fun _ _ e n _ Z v => ∀ q W k, Z.Place v q W → 1 < v (Z.x k) →
  ∃ p ∈ polynomialRingsDef_906 e n, Z.size v W p ≤ q ^ 2

def Regular2 : Prop := CoreArithmeticNs186 fun _ _ e n _ Z v => ∀ q W S k, Z.Place v q W → IsMatrixLinearExistsPred472 e n S →
  (W ^ mvpolyPolyIdealDef e n * v (Z.val_exists_lem S)) ^ (mvpolyPolyIdealDef e n + 1) * max 1 (v (Z.x k)) ≤ q ^ (mvpolyPolyIdealDef e n * (mvpolyPolyIdealDef e n + 1))

def IsConvexMeasureExistsPred144 : Prop := ∀ (e n : ℕ) [NeZero n], 2 ≤ e → e + 3 ≤ n → ∃ S, IsMatrixLinearExistsPred472 e n S

end Arithmetic2.ArtinGaloisNs2610
