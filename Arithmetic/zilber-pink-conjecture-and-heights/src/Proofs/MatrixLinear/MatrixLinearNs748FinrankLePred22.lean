import Proofs.ArtinGalois.MatrixLinearNs748ArtinGaloisNs2550
import Proofs.MatrixLinear.MatrixLinearNs1842SubmoduleAbs24
import Proofs.CoreArithmetic.MatrixLinearNs1854MatrixLinearNs2264

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs748
open Matrix Complex NumberField MatrixLinearNs2372
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 absDef_560 WittSubspaceNs1056 IsMvpolyPolyCoeffNeZeroPred core_arithmetic_eq_lem_154 combinatorics_graph_mem_lem_360 PolynomialRingsNs2078 IsFinrankExistsPred20 IsFinrankLtPred2 CardStruct ArtinGaloisNs3102 WittSubspaceWeightNs10 MvpolyPolyStruct108)
open MatrixLinearNs2372.MatrixLinearNs1854 (ArtinGaloisNs846 PolynomialRingsNs56 WittSubspaceNs20)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def IsFinrankLePred22 (M : ℕ) (T : ArtinGaloisNs1088 (g + r)) (k : AlgClosureLoc10) (X : ℝ) : Prop := T ∈ absDef_574 g r ∧ FiniteDimensional ℚ k ∧ MatrixLinearNs1842.hasDerivDef_8 M ∈ k ∧
  ArtinGaloisNs2632 k (co M T) ∧ Module.finrank ℚ k ≤ X ∧ absDef_560 (IsMvpolyPolyCoeffNeZeroPred (co M T)) ≤ X
def polynomial_rings_eq_lem_1228 (T : ArtinGaloisNs1088 (g + r)) (x : artinGaloisDef_1040 g → ℝ) (m : Fin r → ℤ) : ℂ :=
  core_arithmetic_le_lem_36 (tau_2 T) x (polynomial_rings_eq_lem_2610 T *ᵥ MatrixLinearNs790.artinGaloisDef_98 m) * ex (((fun j => (m j : ℂ)) ⬝ᵥ matrixLinearDef_1370 T *ᵥ fun j => (m j : ℂ)) / 2)
def matrixMatrixDef_222 {m n : Type} (q : ℕ) (z : Matrix m n ℤ) : Matrix m n ℚ := (q : ℚ)⁻¹ • z.map Int.cast
def idealDef_4 (T : ArtinGaloisNs1088 (g + r)) (v₀ : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) : ArtinGaloisNs1088 r := matrixLinearDef_1370 T + matrixMatrixDef_14 ((2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 v₀) (polynomial_rings_eq_lem_2610 T))
def ConvexMeasureNs724 (χ : MatrixLinearNs1734 r ℤ) (U : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)) : Prop :=
  χ.IsSymm ∧ ∀ w ∈ U, ∀ w' ∈ U, (χ.map Int.cast * matrixLinearDef_962 w w').trace = 0
def IsSubmoduleSumSubmoduleExistsPred (τ : ArtinGaloisNs1088 g) (v : OptimalSubvarieties.MatrixLinearNs2262 g r ℝ) (v₀ : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) (U : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)) : Prop :=
  (∀ a ∈ MatrixLinearNs2372.submoduleDef_14 τ, ∀ w ∈ U, a * w ∈ U) ∧ v + submoduleMatrixMatrixDef_2 v₀ ∈ submoduleMatrixSubmoduleDef ℝ U ∧ ∀ φ : Fin r → AbelianHeightsNs14 g ℚ, (∀ j, φ j ∈ MatrixLinearNs790.InjTypeclass (-artinGaloisDef_132 τ)) →
    (∃ b : artinGaloisDef_1040 g → ℚ, ∑ j, toR (φ j) *ᵥ vᵀ j = fun i => (b i : ℝ)) → ∀ w ∈ U, ∑ j, φ j *ᵥ wᵀ j = 0
def IsSubmoduleExistsPred100 (s : ArtinGaloisNs1088 r) (U : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)) (s₀ : MatrixLinearNs1734 r ℚ) (L : Sub r) : Prop := s₀.IsSymm ∧ PolynomialRingsNs2078 L ∧
  (∀ w ∈ U, ∀ w' ∈ U, matrixLinearDef_962 w w' ∈ L) ∧ s + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 s₀) ∈ submoduleMatrixSubmoduleDef ℂ L ∧ ∀ χ, ConvexMeasureNs724 χ U →
    (∃ b : ℚ, (χ.map (Int.cast : ℤ → ℂ) * s).trace = (b : ℂ)) → ∀ S ∈ L, (χ.map Int.cast * S).trace = 0

def IsMatrixLinearExistsPred418 : Prop := ∀ g (c : ℝ), 0 < c → ConvexMeasureNs412 fun M => ∃ e : ℕ, ∀ (τ : ArtinGaloisNs1088 g) k η, CombinatoricsGraphNs10 c τ → ArtinGaloisNs846 M k τ → PolynomialRingsNs56 M k τ η →
  let P := (Module.finrank ℚ k + η + 2) ^ e
  (∀ i j, |artinGaloisDef_132 τ i j| ≤ P) ∧ sumDef_590 τ ≤ P ∧ MatrixLinearNs790.ConvexMeasurePermNs (MatrixLinearNs790.InjTypeclass (-artinGaloisDef_132 τ)) P ∧ ∃ 𝔩, WittSubspaceNs20 𝔩 τ ∧ MatrixLinearNs790.ConvexMeasurePermNs (MatrixLinearNs1854.matrix_linear_le_lem_32 𝔩) P
def IsPolynomialRingsIffPred : Prop := ∀ g, ConvexMeasureNs412 fun M => ∃ C : ℕ, ∀ (τ : ArtinGaloisNs1088 g) k, ArtinGaloisNs846 M k τ → ∃ k₁ : AlgClosureLoc10, FiniteDimensional ℚ k₁ ∧ k ≤ k₁ ∧
  Module.finrank ℚ k₁ ≤ C * Module.finrank ℚ k ^ 2 ∧ ∀ r (v : OptimalSubvarieties.MatrixLinearNs2262 g r ℝ) k', k₁ ≤ k' →
    (∀ j, ArtinGaloisNs2632 k' (core_arithmetic_eq_lem_154 (-J (Fin g) ℤ) (MatrixLinearNs1854.IsArtinGaloisLePred46 τ) M (vᵀ j))) → IsMatrixMatrixExistsPred22 (-J (Fin g) ℤ) (MatrixLinearNs1854.IsArtinGaloisLePred46 τ) k' v
def MatrixLinearNs1506 : Prop := ∀ g, ∃ e : ℕ, ∀ r M, 4 ∣ M → 0 < M → ∀ T ∈ absDef_574 g r, ∀ c₀, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T) c₀ ≠ 0 →
  ∀ (N n : ℕ) (x : artinGaloisDef_1040 g → ℤ) (m : Fin r → ℤ), 0 < N → ∑ j, |m j| ≤ n → Le (e * (n ^ 2 + 1))
    ![polynomial_rings_eq_lem_1228 T (MatrixLinearNs790.matrix_linear_exists_lem N x) m / matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T) c₀] ((fun p : Fin 2 × _ => ![1, 1 / 2] p.1 * IsMvpolyPolyCoeffNeZeroPred (co M T) p.2) ^ (e * (n ^ 2 + 1)))
def IsMatrixLinearExistsPred112 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∀ r, 0 < r → ∀ T ∈ absDef_574 g r, ∀ (k : AlgClosureLoc10) σ, MatrixLinearNs1842.hasDerivDef_8 M ∈ k → ArtinGaloisNs2632 k (co M T) → SchemesCurvesNs450 k σ →
  ∃ u, TensorLiouvilleStruct16 σ T T u
def IsFinrankExistsPred62 : Prop := ∀ g r M, 0 < M → ∃ c : ℕ, ∀ (T : ArtinGaloisNs1088 (g + r)) (k : AlgClosureLoc10) [NumberField k] (N : ℕ) (𝓜 : Finset (Fin r → ℤ)),
  0 < N → (∀ σ, SchemesCurvesNs450 k σ → ∃ u, TensorLiouvilleStruct16 σ T T u) → ∃ k' : AlgClosureLoc10, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
    Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ ex (1 / (2 * N ^ 2 : ℕ)) ∈ k' ∧
    ∀ c₀ x, ∀ m ∈ 𝓜, polynomial_rings_eq_lem_1228 T (MatrixLinearNs790.matrix_linear_exists_lem N x) m / matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T) c₀ ∈ k'
def IsAbsExistsPred278 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∀ r, ∃ c : ℕ, ∀ (T : ArtinGaloisNs1088 (g + r)) k (X : ℝ) (Y q : ℕ) v₀ U, IsFinrankLePred22 M T k X →
  0 < q → q ≤ Y → MatrixLinearNs1724 U Y → (∀ w ∈ U, artinGaloisDef_132 (tau_2 T) * submoduleMatrixMatrixDef_2 w ∈ submoduleMatrixSubmoduleDef ℝ U) → polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 (matrixMatrixDef_222 q v₀) ∈ submoduleMatrixSubmoduleDef ℝ U → ∃ n : ℕ, 0 < n ∧ n ≤ (Y + 2) ^ c ∧
  ∀ χ : MatrixLinearNs1734 r ℤ, ConvexMeasureNs724 χ U → (∀ i j, |χ i j| ≤ Y) → let β := ex (n * (χ.map Int.cast * idealDef_4 T (matrixMatrixDef_222 q v₀)).trace)
  ∃ k' : AlgClosureLoc10, FiniteDimensional ℚ k' ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (Y + 2) ^ c ∧ β ∈ k' ∧
    absDef_560 ![1, β] ≤ (Y + 2) ^ c * (absDef_560 (IsMvpolyPolyCoeffNeZeroPred (co M T)) + 1)
def SchemesCurvesNs34 : Prop := ∀ g r m, ∃ c : ℕ, ∀ τ ∈ absDef_314 g, ∀ (v : OptimalSubvarieties.MatrixLinearNs2262 g r ℝ) (ψ : Fin m → AbelianHeightsNs14 g ℤ) (D : Fin m → ℕ) (X : ℕ),
  (∀ i j, |v i j| ≤ 1) → (∀ l, 0 < D l ∧ D l ≤ X ∧ combinatoricsGraphDef_32 (ψ l) ∈ MatrixLinearNs790.InjTypeclass (-artinGaloisDef_132 τ) ∧ ∀ i j, |ψ l i j| ≤ X) →
  MatrixLinearNs790.InjTypeclass (-artinGaloisDef_132 τ) ⊆ Submodule.span ℚ (Set.range fun l => combinatoricsGraphDef_32 (ψ l)) →
  MatrixLinearNs100 (of fun p : Fin (m * r) => (D p.divNat : ℝ)⁻¹ • toR (combinatoricsGraphDef_32 (ψ p.divNat)) *ᵥ vᵀ p.modNat)ᵀ X →
  ∃ (q : ℕ) (v₀ : OptimalSubvarieties.MatrixLinearNs2262 g r ℤ) (U : _), 0 < q ∧ q ≤ (X + 2) ^ c ∧ (∀ i j, |v₀ i j| ≤ (X + 2) ^ c) ∧ MatrixLinearNs1724 U ((X + 2) ^ c) ∧
    IsSubmoduleSumSubmoduleExistsPred τ v (matrixMatrixDef_222 q v₀) U
def ArtinGaloisNs674 : Prop := ∀ g r, ∃ c : ℕ, ∀ (U : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)) (X : ℕ), MatrixLinearNs1724 U X → ∃ χ : Fin (r * r) → MatrixLinearNs1734 r ℤ,
  (∀ l, ConvexMeasureNs724 (χ l) U ∧ ∀ i j, |χ l i j| ≤ (X + 2) ^ c) ∧ ∀ (s : ArtinGaloisNs1088 r) (Y n : ℕ), 0 < n → n ≤ Y → s.IsSymm → X ≤ Y → (∀ i j, |(s i j).re| ≤ Y) →
    MatrixLinearNs100 (replicateRow Unit fun l => (n : ℂ) * ((χ l).map Int.cast * s).trace) Y → ∃ (q : ℕ) (s₀ : MatrixLinearNs1734 r ℤ) (L : _), 0 < q ∧
      q ≤ (Y + 2) ^ c ∧ (∀ i j, |s₀ i j| ≤ (Y + 2) ^ c) ∧ MatrixLinearNs1724 L ((Y + 2) ^ c) ∧ IsSubmoduleExistsPred100 s U (matrixMatrixDef_222 q s₀) L
def IsMatrixLinearMemPred34 : Prop := ∀ g r, ∀ T ∈ absDef_574 g r, ∀ v₀ U s₀ L, IsSubmoduleSumSubmoduleExistsPred (tau_2 T) (polynomial_rings_eq_lem_2610 T) v₀ U → IsSubmoduleExistsPred100 (idealDef_4 T v₀) U s₀ L →
  CoreArithmeticNs3204 (combinatorics_graph_eq_lem_20 1 v₀ s₀) (OptimalSubvarieties.submoduleDef_14 T) (mk true (MatrixLinearNs2372.submoduleDef_14 (tau_2 T)) U L)
def IsSubmoduleAbsIffPred6 : Prop := ∀ g r (τ : ArtinGaloisNs1088 g) 𝔩 (U : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)) L, WittSubspaceNs20 𝔩 τ → CoreArithmeticNs1322 (MatrixLinearNs2372.submoduleDef_14 τ) U L → ∀ A,
  A ∈ (mk true (MatrixLinearNs2372.submoduleDef_14 τ) U L).normalizer ⊓ LieSubalgebra.lieSpan ℚ _ {A | IsTensorLiouvilleExistsPred10 A} ↔ ∃ c a, ∃ v ∈ U, ∃ S ∈ L,
    A = linearRecurrenceDef c a v S ∧ PolynomialRingsNs660 a ∧ (∃ b ∈ 𝔩, a - b ∈ MatrixLinearNs790.InjTypeclass (-artinGaloisDef_132 τ)) ∧ ∀ w ∈ U, a * w ∈ U
def IsSubmoduleAbsIffPred18 : Prop := ∀ g r, ∃ c : ℕ, ∀ (𝔩 𝔢 : Submodule ℚ (AbelianHeightsNs14 g ℚ)) (U : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)) (L : Sub r) (X q q' : ℕ)
  (v₀ : OptimalSubvarieties.MatrixLinearNs2262 g r ℤ) (s₀ : MatrixLinearNs1734 r ℤ) (𝔥 : Lie (g + r)), MatrixLinearNs1724 𝔩 X → MatrixLinearNs1724 𝔢 X → MatrixLinearNs1724 U X → MatrixLinearNs1724 L X → 0 < q → q ≤ X → 0 < q' → q' ≤ X → (∀ i j, |v₀ i j| ≤ X) →
  (∀ i j, |s₀ i j| ≤ X) → s₀.IsSymm → (∀ A, A ∈ 𝔥 ↔ ∃ c a, ∃ v ∈ U, ∃ S ∈ L, combinatorics_graph_eq_lem_20 1 (matrixMatrixDef_222 q v₀) (matrixMatrixDef_222 q' s₀) * A *
    (combinatorics_graph_eq_lem_20 1 (matrixMatrixDef_222 q v₀) (matrixMatrixDef_222 q' s₀))⁻¹ = linearRecurrenceDef c a v S ∧ PolynomialRingsNs660 a ∧ (∃ b ∈ 𝔩, a - b ∈ 𝔢) ∧ ∀ w ∈ U, a * w ∈ U) →
  MatrixLinearNs1724 𝔥.toSubmodule ((X + 2) ^ c)
def MatrixLinearNs192 : Prop := ∀ g (c : ℝ), 0 < c → ConvexMeasureNs412 fun M => ∀ r, ∃ e : ℕ, ∀ (T : ArtinGaloisNs1088 (g + r)) k (X : ℕ), IsSubmoduleMatrixAbsLePred c T → IsFinrankLePred22 M T k X →
  ∃ (𝔩 : Lie g) (q : ℕ) (v₀ : OptimalSubvarieties.MatrixLinearNs2262 g r ℤ) (U : _), WittSubspaceNs20 𝔩 (tau_2 T) ∧ MatrixLinearNs790.ConvexMeasurePermNs (MatrixLinearNs1854.matrix_linear_le_lem_32 𝔩) ((X + 2) ^ e) ∧
    MatrixLinearNs790.ConvexMeasurePermNs (MatrixLinearNs790.InjTypeclass (-artinGaloisDef_132 (tau_2 T))) ((X + 2) ^ e) ∧ 0 < q ∧ q ≤ (X + 2) ^ e ∧ (∀ i j, |v₀ i j| ≤ (X + 2) ^ e) ∧
    MatrixLinearNs1724 U ((X + 2) ^ e) ∧ IsSubmoduleSumSubmoduleExistsPred (tau_2 T) (polynomial_rings_eq_lem_2610 T) (matrixMatrixDef_222 q v₀) U

structure Ext : Prop where
  fr : MatrixLinearNs1854.Frame
  linear_recurrence_eq_lem_228 : MatrixLinearNs790.PolynomialRingsNs2176
  polynomial_rings_exists_lem_148 : MatrixLinearNs790.ArtinGaloisNs1548
  artin_galois_le_lem_818 : IsMatrixLinearIffPred110 ∧ IsMatrixLinearIffPred122 ∧ IsMatrixLinearIffPred138 ∧ IsDetIffPred6 ∧ IsMatrixLinearIffPred6 ∧ IsMatrixLinearMemPred62 ∧ IsMatrixLinearIffPred74
  matrix_linear_eq_lem_11546 : SubmoduleAbsSumStruct
  b : MvpolyPolyIdealStruct148 ∧ WittSubspaceNs1172 ∧ IsMatrixLinearLePred112 ∧ IsAbelianHeightsLtPred4 ∧ ConvexMeasureNs1604 ∧ IsComplexAnalyticExistsPred40
  galois_mem_lem_4 : IsTensorLiouvilleExistsPred28 ∧ IsMatrixExistsPred112 ∧ IsTensorLiouvilleMemPred4
def IsMatrixLinearEqPred1086 : Prop := Ext → IsMatrixLinearExistsPred418
def IsMatrixLinearEqPred1732 : Prop := Ext → IsPolynomialRingsIffPred
def IsComplexAnalyticEqPred294 : Prop := Ext → ArtinGaloisNs3102 → IsAbsExistsPred162 → MatrixLinearNs1506
def IsMatrixLinearEqPred1576 : Prop := Ext → IsMatrixLinearExistsPred112
def IsMatrixLinearEqPred726 : Prop := Ext → IsFinrankExistsPred62
def IsMatrixLinearEqPred192 : Prop := Ext → CardStruct → AbelianHeightsNs24 → IsMatrixMemPred2 → IsNormLePred34 → MatrixLinearNs1506 → IsMatrixLinearExistsPred112 → IsFinrankExistsPred62 → IsAbsExistsPred278
def IsMatrixLinearEqPred70 : Prop := Ext → CardStruct → AbelianHeightsNs24 → WittSubspaceWeightNs10 → IsMatrixMemPred2 → MatrixLinearNs1632 → ArtinGaloisNs26 → IsFinrankExistsPred132 → matrixMatrixDef_282 → IsMatrixLinearExistsPred418 → IsPolynomialRingsIffPred → SchemesCurvesNs34 → MatrixLinearNs192
def IsMatrixLinearEqPred1516 : Prop := Ext → CardStruct → AbelianHeightsNs24 → IsFinrankMatrixExistsPred4 → IsAbsExistsPred278 → ArtinGaloisNs674 → IsMatrixLinearMemPred34 → IsSubmoduleAbsIffPred6 → IsSubmoduleAbsIffPred18 → MatrixLinearNs192 → IsFinrankExistsPred20
def IsMatrixLinearEqPred854 : Prop := Ext → IsSubmoduleAbsIffPred6 → IsFinrankLtPred2

end OptimalSubvarieties.MatrixLinearNs748
