import Proofs.CoreArithmetic.CoreArithmeticNs1418CoreArithmeticLe
import Proofs.MatrixLinear.MatrixLinearNs1698CoreArithmeticNs3878
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1698
open MatrixLinearNs2372
def ArtinGaloisNs636 (g M : ℕ) : Prop := ∃ c 𝒯, OptimalSubvarieties.CoreArithmeticNs3170 g M c 𝒯
def coreArithmeticDef_964 : Prop := ∀ g R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → ∃ c : ℝ, c⁻¹ ≤ CoreArithmeticNs1418.E 1 R₀ ∧ 0 < c ∧
  ∀ τ ∈ absDef_314 g, ∃ γ : IsMultiplicativeSpectrumPoint g, CombinatoricsGraphNs10 c (arithmeticAction γ.1 τ)
end OptimalSubvarieties.MatrixLinearNs1698
section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
def MatrixLinearNs1698.SubmoduleCardAbsStruct2 : Prop := ∀ (κ : Type) [Fintype κ], ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → Fintype.card κ ≤ R₀ → ∃ e : ℕ, e ≤ CoreArithmeticNs1418.E 1 R₀ ∧
  ∀ (ι : Type) (N : ℕ) (A : ι → κ → ℤ) (b : ι → ℤ),
  (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) →
  (∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ (N + 2) ^ e) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}) ∧
  ((∃ x : κ → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : κ → ℤ), 0 < q ∧ q ≤ (N + 2) ^ e ∧
    (∀ k, |z k| ≤ (N + 2) ^ e) ∧ ∀ i, ∑ k, A i k * z k = q * b i)
end OptimalSubvarieties
end
section
namespace OptimalSubvarieties.MatrixLinearNs1842
open Matrix Complex NumberField
open MatrixLinearNs790 (complexAnalyticDef_42 artinGaloisDef_26 matrixNormSumDef artinGaloisDef_98 matrix_linear_exists_lem SchemesCurvesNs116 CoreArithmeticNs1748 ComplexAnalyticNs154 IsSumMatrixExistsPred det_eq_lem_278 ConvexMeasureNs1108 Dual)
def IsMatrixLinearExistsPred406 : Prop := ∃ e : ℕ, e ≤ 6 ∧ ∀ (𝔸 Λ Γ : Type) [AddCommGroup 𝔸] [AddCommGroup Λ] [LinearOrderedCommGroupWithZero Γ]
  (j : Λ →+ 𝔸) (H : ℤ) (K lam : Γ) (φ ψ : 𝔸 → Γ), PolynomialRingsNs1906 j H K lam φ ψ → (∀ a, ψ a ≠ 0) →
  (∀ P Q, ψ (P + Q) * ψ (P - Q) ≤ (K * lam) ^ e * (ψ P * ψ Q) ^ 2 ∧
    (ψ P * ψ Q) ^ 2 ≤ (K * lam) ^ e * (ψ (P + Q) * ψ (P - Q))) ∧
  (∀ P x (n : ℕ), 0 < n → n • x ∈ j.range → ψ (P + x) ≤ (K * lam) ^ e * ψ P) ∧
  (∀ P (n : ℕ), ψ P ^ n ^ 2 ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ (n • P) ∧
    ψ (n • P) ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ P ^ n ^ 2) ∧
  ∀ (r : ℕ) (p : Fin r → 𝔸) (B : Γ) (m : Fin r → ℤ) (n : ℕ), 1 ≤ B → (∀ i, ψ (p i) ≤ B ∧ 1 ≤ B * ψ (p i)) →
    (∀ i i', i ≠ i' → ψ (p i + p i') ≤ B ∧ 1 ≤ B * ψ (p i + p i')) → ∑ i, |m i| ≤ n →
      ψ (∑ i, m i • p i) ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) ∧ 1 ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) * ψ (∑ i, m i • p i)
end OptimalSubvarieties.MatrixLinearNs1842
end
section
namespace OptimalSubvarieties.MatrixLinearNs748
open Matrix Complex NumberField MatrixLinearNs2372
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 absDef_560 WittSubspaceNs1056 IsMvpolyPolyCoeffNeZeroPred core_arithmetic_eq_lem_154 combinatorics_graph_mem_lem_360 PolynomialRingsNs2078 IsFinrankExistsPred20 IsFinrankLtPred2 CardStruct ArtinGaloisNs3102 WittSubspaceWeightNs10 MvpolyPolyStruct108)
open MatrixLinearNs2372.MatrixLinearNs1854 (ArtinGaloisNs846 PolynomialRingsNs56 WittSubspaceNs20)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
def IsAbsSumExistsPred18 : Prop := ∀ g, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → ∃ e : ℕ, e ≤ CoreArithmeticNs1418.E 1 R₀ ∧
  ∀ r M, 4 ∣ M → 0 < M → ∀ T ∈ absDef_574 g r, ∀ c₀, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T) c₀ ≠ 0 →
  ∀ (N n : ℕ) (x : artinGaloisDef_1040 g → ℤ) (m : Fin r → ℤ), 0 < N → ∑ j, |m j| ≤ n → Le (e * (n ^ 2 + 1))
    ![polynomial_rings_eq_lem_1228 T (MatrixLinearNs790.matrix_linear_exists_lem N x) m / matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T) c₀] ((fun p : Fin 2 × _ => ![1, 1 / 2] p.1 * IsMvpolyPolyCoeffNeZeroPred (co M T) p.2) ^ (e * (n ^ 2 + 1)))
def IsFinrankExistsPred126 : Prop := ∀ g r M, 0 < M → ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 1 R₀ ∧
  ∀ (T : ArtinGaloisNs1088 (g + r)) (k : AlgClosureLoc10) [NumberField k] (N : ℕ) (𝓜 : Finset (Fin r → ℤ)),
  0 < N → (∀ σ, SchemesCurvesNs450 k σ → ∃ u, TensorLiouvilleStruct16 σ T T u) → ∃ k' : AlgClosureLoc10, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
    Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ ex (1 / (2 * N ^ 2 : ℕ)) ∈ k' ∧
    ∀ c₀ x, ∀ m ∈ 𝓜, polynomial_rings_eq_lem_1228 T (MatrixLinearNs790.matrix_linear_exists_lem N x) m / matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T) c₀ ∈ k'
def IsAbsExistsPred114 : Prop := ∀ g, ∀ M, MatrixLinearNs1698.ArtinGaloisNs636 g M → ∀ r, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 3 R₀ ∧
  ∀ (T : ArtinGaloisNs1088 (g + r)) k (X : ℝ) (Y q : ℕ) v₀ U, IsFinrankLePred22 M T k X →
  0 < q → q ≤ Y → MatrixLinearNs1724 U Y → (∀ w ∈ U, artinGaloisDef_132 (tau_2 T) * submoduleMatrixMatrixDef_2 w ∈ submoduleMatrixSubmoduleDef ℝ U) → polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 (matrixMatrixDef_222 q v₀) ∈ submoduleMatrixSubmoduleDef ℝ U → ∃ n : ℕ, 0 < n ∧ n ≤ (Y + 2) ^ c ∧
  ∀ χ : MatrixLinearNs1734 r ℤ, ConvexMeasureNs724 χ U → (∀ i j, |χ i j| ≤ Y) → let β := ex (n * (χ.map Int.cast * idealDef_4 T (matrixMatrixDef_222 q v₀)).trace)
  ∃ k' : AlgClosureLoc10, FiniteDimensional ℚ k' ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (Y + 2) ^ c ∧ β ∈ k' ∧
    absDef_560 ![1, β] ≤ (Y + 2) ^ c * (absDef_560 (IsMvpolyPolyCoeffNeZeroPred (co M T)) + 1)
end OptimalSubvarieties.MatrixLinearNs748
end
section
namespace OptimalSubvarieties.MatrixLinearNs1698
open Matrix Complex MatrixLinearNs2372
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 absDef_560 WittSubspaceNs1056 IsMvpolyPolyCoeffNeZeroPred PolynomialRingsNs2078 IsCoreArithmeticExistsPred424 CoreArithmeticStruct472 IsFinrankExistsPred144 CardStruct submoduleAbsDef_24)
open OptimalSubvarieties.MatrixLinearNs748 (ArtinGaloisNs2632 IsMvpolyPolyCardExistsPred10 Ext AbelianHeightsNs24 IsMatrixMemPred2 MatrixLinearNs1506 IsFinrankExistsPred62 IsAbsExistsPred278)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
def IsMatrixLinearExistsPred586 : Prop := ∀ g, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 1 R₀ ∧
  ∀ (X : ℕ) (ε : AbelianHeightsNs14 g ℚ), CoreArithmeticNs3798 X ε → ε * ε = ε → εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε →
  ∃ k ≤ g, ∃ α ∈ symplecticGroup (Fin g) ℚ, CoreArithmeticNs3798 ((X + 2) ^ c) α ∧
    α * ε = diagonal (fun i : artinGaloisDef_1040 g => if k ≤ ((Sum.elim id id i : Fin g) : ℕ) then 1 else 0) * α
def IsMatrixLinearExistsPred650 : Prop := ∀ g r, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 5 R₀ ∧
  ∀ (α : AbelianHeightsNs14 (g + r) ℚ) D, IsMatrixLinearMemPred2 α → CoreArithmeticNs3878 D α → ∃ γ, MatrixLinearNs1276 γ ∧ CoreArithmeticNs3798 ((D + 2) ^ c) (combinatoricsGraphDef_32 γ.1 * α)
def IsMatrixLinearExistsPred176 : Prop := ∀ g r, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 7 R₀ ∧
  ∀ (α α' : AbelianHeightsNs14 (g + r) ℚ) (D : ℕ) (𝔲 : Sub r) (Y : ℝ) T T', IsMatrixLinearMemPred2 α → IsMatrixLinearMemPred2 α' → CoreArithmeticNs3878 D α →
  CoreArithmeticNs3878 D α' → PolynomialRingsNs2078 𝔲 → IsCoreArithmeticExistsPred424 𝔲 Y T T' → IsCoreArithmeticExistsPred424 𝔲 ((D + Y + 2) ^ c) (artinGaloisDef_1512 α T) (artinGaloisDef_1512 α' T')
def IsAbsExistsPred208 : Prop := ∀ r, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 4 R₀ ∧
  ∀ (L : Sub r) (Y : ℕ), PolynomialRingsNs2078 L → MatrixLinearNs1724 L Y → ∃ (D : ℕ) (χ : Fin r → Fin r → MatrixLinearNs1734 r ℤ), 0 < D ∧
  D ≤ (Y + 2) ^ c ∧ (∀ i j, (χ i j).IsSymm ∧ χ i j = χ j i ∧ (∀ a b, |χ i j a b| ≤ (Y + 2) ^ c) ∧
    ∀ S ∈ L, ((χ i j).map (Int.cast : ℤ → ℚ) * S).trace = 0) ∧ ∀ (K : Type) [Field K] [CharZero K] (s : MatrixLinearNs1734 r K), s.IsSymm →
      (D : K) • s - (of fun i j => ((χ i j).map (Int.cast : ℤ → K) * s).trace) ∈ submoduleMatrixSubmoduleDef K L
def IsSubmoduleIffPred28 : Prop := ∀ g r, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 1 R₀ ∧
  ∀ τ ∈ absDef_314 g, ∀ (B : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)) (Y : ℕ), MatrixLinearNs1724 B Y →
  (∀ w ∈ B, artinGaloisDef_132 τ * submoduleMatrixMatrixDef_2 w ∈ submoduleMatrixSubmoduleDef ℝ B) → ∃ D P, D ≤ (Y + 2) ^ c ∧ MatrixLinearNs26 τ D P ∧ ∀ w, w ∈ B ↔ SchemesCurvesNs450 D P w
def IsSubmoduleMatrixIffPred : Prop := ∀ g r, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 11 R₀ ∧
  ∀ τ ∈ absDef_314 g, ∀ D (P : Matrix (artinGaloisDef_1040 g × Fin r) (artinGaloisDef_1040 g × Fin r) ℤ), MatrixLinearNs26 τ D P →
  ∃ (γ : IsMultiplicativeSpectrumPoint g) (𝔨 : Lie g) (B : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)), MatrixLinearNs2372.ConvexMeasureNs1540 𝔨 (arithmeticAction γ.1 τ) ∧ (∀ a ∈ 𝔨, ∀ w ∈ B, a * w ∈ B) ∧
    MatrixLinearNs1724 𝔨.toSubmodule ((D + 2) ^ c) ∧ MatrixLinearNs1724 B ((D + 2) ^ c) ∧ ∀ w : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ, combinatoricsGraphDef_32 γ.1 * w ∈ B ↔ SchemesCurvesNs450 D P w
def IsMatrixLinearExistsPred652 : Prop := ∀ g r, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 12 R₀ ∧
  ∀ σ (T T' : ArtinGaloisNs1088 (g + r)) u (Y : ℕ) 𝔨 B L, TensorLiouvilleStruct16 σ T T' u → IsSubmoduleSubmoduleEqPred Y 𝔨 B L →
  OptimalSubvarieties.ConvexMeasureNs1540 (mk true 𝔨 B L) T → ∃ β D h_step_hyp_25170 B', IsMatrixLinearMemPred2 β ∧ CoreArithmeticNs3878 D β ∧ D ≤ (Y + 2) ^ c ∧ IsSubmoduleSubmoduleEqPred ((Y + 2) ^ c) h_step_hyp_25170 B' L ∧
    OptimalSubvarieties.ConvexMeasureNs1540 (mk true h_step_hyp_25170 B' L) (artinGaloisDef_1512 β T')
def IsMatrixLinearExistsPred56 : Prop := ∀ g r, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 2 R₀ ∧
  ∀ X : ℝ, ∀ T ∈ absDef_574 g r, CoreArithmeticStruct472 X T → ∃ (g₀ g₁ Y : ℕ) (h : g = g₀ + g₁), 0 < g₁ ∧
  (Y : ℝ) ≤ (X + 2) ^ c ∧ IsMatrixLinearExistsPred342 Y (h ▸ T : ArtinGaloisNs1088 ((g₀ + g₁) + r))
def IsMatrixLinearExistsPred382 : Prop := ∀ g, ∀ M, MatrixLinearNs1698.ArtinGaloisNs636 g M → ∀ r (T : ArtinGaloisNs1088 (g + r)) k σ, CoreArithmeticNs1482 M T k → MatrixLinearNs748.SchemesCurvesNs450 k σ → ∃ u, TensorLiouvilleStruct16 σ T T u
def IsFinrankExistsPred68 : Prop := ∀ g, ∀ M, MatrixLinearNs1698.ArtinGaloisNs636 g M → ∀ r, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 3 R₀ ∧
  ∀ (T : ArtinGaloisNs1088 (g + r)) k α D, CoreArithmeticNs1482 M T k → IsMatrixLinearMemPred2 α → CoreArithmeticNs3878 D α → ∃ k', k ≤ k' ∧
  Module.finrank ℚ k' ≤ Module.finrank ℚ k * (D + 2) ^ c ∧ CoreArithmeticNs1482 M (artinGaloisDef_1512 α T) k' ∧
    absDef_560 (co M (artinGaloisDef_1512 α T)) ≤ (D + 2) ^ c * (absDef_560 (co M T) + 1)
def IsFinrankExistsPred90 : Prop := ∀ g₁, ∀ M, MatrixLinearNs1698.ArtinGaloisNs636 g₁ M → ∀ g₀ r, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g₀ ≤ R₀ → g₁ ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 5 R₀ ∧
  ∀ T₀ ∈ absDef_574 g₀ r, ∀ T₁ ∈ absDef_574 g₁ r, ∀ k (Y : ℕ) 𝔨 B L,
  CoreArithmeticNs1482 M (core_arithmetic_eq_lem_10620 T₀ T₁) k → IsSubmoduleSubmoduleEqPred Y 𝔨 B L → MatrixLinearNs2372.ConvexMeasureNs1540 𝔨 (tau_2 T₁) → polynomial_rings_eq_lem_2610 T₁ ∈ submoduleMatrixSubmoduleDef ℝ B → ∃ (S : ArtinGaloisNs1088 r) (k' : AlgClosureLoc10), S.IsSymm ∧
    matrixLinearDef_1370 T₁ - S ∈ submoduleMatrixSubmoduleDef ℂ L ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (Y + 2) ^ c ∧ CoreArithmeticNs1482 M (T₀ + IsMatrixCoeffMatrixEqZeroPred g₀ S) k' ∧
    absDef_560 (co M (T₀ + IsMatrixCoeffMatrixEqZeroPred g₀ S)) ≤ (Y + 2) ^ c * (absDef_560 (co M (core_arithmetic_eq_lem_10620 T₀ T₁)) + 1)
end OptimalSubvarieties.MatrixLinearNs1698
end
section
namespace OptimalSubvarieties.MatrixLinearNs1842
open Matrix Complex MatrixLinearNs2372 NumberField Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct MatrixLinearNs4 IsAbsEqPred26)
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated CoreArithmeticNs1650 MatrixLinearNs1270)
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisFramesNs coreArithmeticDef_62 sumDef_8 coreArithmeticDef_20 coreArithmeticDef_2886 IsCardExistsPred94 CoreArithmeticNs1746 AbelianHeightsNs314 PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 mvpolyPolyMvpolyDef_4 mvpolyPolyDef_574 IsCardExistsPred20 MatrixLinearNs118 convex_measure_eq_lem_4730 IsExpAbsExistsPred ArtinGaloisClosureNs tensor_liouville_le_lem_2 mvpoly_poly_coeff_ne_zero_lem ConvexMeasureNs1988 ConvexMeasureNs104 IsArtinGaloisPropPred116 IsMvpolyPolyAnalyticExistsPred4 IsTendstoExistsPred4 CoreArithmeticNs28)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M m : ℕ}
def IsFinrankExistsPred56 : Prop := ∀ g, ∀ M, (∀ a ≤ g, MatrixLinearNs1698.ArtinGaloisNs636 a M) → ∀ r, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 14 R₀ ∧
  ∀ (X : ℝ) (T : ArtinGaloisNs1088 (g + r)) (k : AlgClosureLoc10) [NumberField k] y, 2 ≤ X →
  PolynomialRingsNs1702 M T k y → CoreArithmeticStruct472 X T → ∃ g₀ < g, ∃ (T₀ : ArtinGaloisNs1088 (g₀ + r)) (val_fld_1400 : Sub r) (k₀ : AlgClosureLoc10) (_ : NumberField k₀) (y₀ : _ → k₀), k ≤ k₀ ∧
    (Module.finrank ℚ k₀ : ℝ) ≤ X ^ c * Module.finrank ℚ k ∧ PolynomialRingsNs1702 M T₀ k₀ y₀ ∧ ht y₀ ≤ X ^ c * (ht y + 1) ∧ PolynomialRingsNs2078 val_fld_1400 ∧
    ∀ (σ : ℂ ≃+* ℂ) T' h_step_hyp_18052 𝔲 (Y : ℝ), PolynomialRingsNs2078 𝔲 → σ (MatrixLinearNs1842.hasDerivDef_8 M) = MatrixLinearNs1842.hasDerivDef_8 M → F.ArtinGaloisNs4 (absDef_574 g r) (OptimalSubvarieties.co M) σ T T' →
      F.ArtinGaloisNs4 (absDef_574 g₀ r) (OptimalSubvarieties.co M) σ T₀ h_step_hyp_18052 → IsCoreArithmeticExistsPred424 (𝔲 ⊔ val_fld_1400) Y h_step_hyp_18052 T₀ → IsCoreArithmeticExistsPred424 𝔲 ((X + Y) ^ c) T' T
end OptimalSubvarieties.MatrixLinearNs1842
end
