import Proofs.MatrixLinear.MatrixLinearNs1698ArtinGaloisNs636
import Proofs.CoreArithmetic.CoreArithmeticNs1418CoreArithmeticEqPart2
set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418.Le
theorem matrix_linear_exists_lem {j R : ℕ} {α β : Type} [Fintype α] [Fintype β] (h : Le j R (Fintype.card α)) (h' : Le j R (Fintype.card β)) :
    Le (j + 1) R (Module.finrank ℚ (Matrix α β ℚ)) :=
  (h.mul h').core_arithmetic_le_lem_78 (by rw [Module.finrank_matrix, Module.finrank_self, mul_one])
end CoreArithmeticNs1418.Le
namespace OptimalSubvarieties
open CoreArithmeticNs1418
def MatrixLinearNs776 (j R : ℕ) (f : ℕ → ℕ) : Prop := ∃ c, Le j R c ∧ CoreArithmeticNs2786 c f
namespace MatrixLinearNs776
variable {j k R a : ℕ} {f h : ℕ → ℕ}
theorem const (x : Le j R a) : MatrixLinearNs776 j R fun _ => a := ⟨a, x, CoreArithmeticNs2786.const a⟩
theorem polynomial_rings_eq_lem_6 : MatrixLinearNs776 j R fun x => x := ⟨1, Le.abelian_heights_le_lem_14, CoreArithmeticNs2786.polynomial_rings_eq_lem_6⟩
theorem mul (x : MatrixLinearNs776 j R f) (y : MatrixLinearNs776 j R h) : MatrixLinearNs776 (j + 1) R fun N => f N * h N :=
  let ⟨_, a, b⟩ := x; let ⟨_, c, d⟩ := y; ⟨_, a.add c, b.mul d⟩
theorem add (x : MatrixLinearNs776 j R f) (y : MatrixLinearNs776 j R h) : MatrixLinearNs776 (j + 2) R fun N => f N + h N :=
  let ⟨_, a, b⟩ := x; let ⟨_, c, d⟩ := y; ⟨_, (a.add c).add Le.abelian_heights_le_lem_14, b.add d⟩
theorem pow (x : MatrixLinearNs776 j R f) (y : Le j R a) : MatrixLinearNs776 (j + 1) R fun N => f N ^ a :=
  let ⟨_, b, c⟩ := x; ⟨_, b.mul y, c.pow a⟩
theorem core_arithmetic_eq_zero_lem_8 (hR : ContainsSpecialLinear R) (x : MatrixLinearNs776 99 (E k R) f) : ∃ c, c ≤ E (k + 1) R ∧ ∀ N, f N ≤ (N + 2) ^ c :=
  let ⟨c, a, b⟩ := x; ⟨c, matrix_linear_eq_lem_192 hR a, b⟩
theorem log_le_lem (hR : ContainsSpecialLinear R) (x : MatrixLinearNs776 98 (E k R) f) : ∃ c, c ≤ E (k + 1) R ∧ ∀ X : ℝ, 0 ≤ X → (f ⌈X⌉₊ : ℝ) ≤ (X + 2) ^ c := by
  obtain ⟨c, a, h⟩ := x
  refine ⟨2 * c, matrix_linear_eq_lem_192 hR (Le.mul Le.abelian_heights_le_lem_14 a), fun X MatrixLinearNs766 => (show _ ≤ ((⌈X⌉₊ : ℝ) + 2) ^ c by exact_mod_cast h _).trans ?_⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith [Nat.ceil_lt_add_one MatrixLinearNs766]) c
end MatrixLinearNs776
end OptimalSubvarieties
section
namespace OptimalSubvarieties.MatrixLinearNs1842
open Matrix Complex NumberField
open MatrixLinearNs790 (complexAnalyticDef_42 artinGaloisDef_26 matrixNormSumDef artinGaloisDef_98 matrix_linear_exists_lem SchemesCurvesNs116 CoreArithmeticNs1748 ComplexAnalyticNs154 IsSumMatrixExistsPred det_eq_lem_278 ConvexMeasureNs1108 Dual)
def SubmoduleMatrixCardStruct10 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℕ), 4 ∣ M → 0 < M → ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → Fintype.card ι ≤ R₀ → M ≤ R₀ → ∃ c : ℝ, c ≤ CoreArithmeticNs1418.E 1 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) J θ g,
  CoreArithmeticNs1748 E J θ → IsSumMatrixExistsPred g E θ → g ≤ Fintype.card ι → WittSubspaceNs1056 (core_arithmetic_eq_lem_154 E θ M 0) → ∃ 𝒜 : Submodule ℚ (ι → ℝ),
    (∀ P, P ∈ 𝒜 ↔ WittSubspaceNs1056 (core_arithmetic_eq_lem_154 E θ M P)) ∧ (∀ a, artinGaloisDef_98 a ∈ 𝒜) ∧ ∀ P ∈ 𝒜, (∀ N, 0 < N → M ∣ N → WittSubspaceNs1056 (core_arithmetic_eq_lem_154 E θ N P) ∧
      absDef_560 (core_arithmetic_eq_lem_154 E θ N P) ≤ absDef_560 (core_arithmetic_eq_lem_154 E θ M P) + c * (absDef_560 (core_arithmetic_eq_lem_154 E θ M 0) + 1)) ∧ ∀ Q ∈ 𝒜,
      |absDef_560 (core_arithmetic_eq_lem_154 E θ M (P + Q)) + absDef_560 (core_arithmetic_eq_lem_154 E θ M (P - Q)) - 2 * absDef_560 (core_arithmetic_eq_lem_154 E θ M P) - 2 * absDef_560 (core_arithmetic_eq_lem_154 E θ M Q)| ≤
        c * (absDef_560 (core_arithmetic_eq_lem_154 E θ M 0) + 1)
def IsMvpolyPolyExistsPred238 : Prop := ∀ n : ℕ, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 1 R₀ ∧
  ∀ (ν : (Fin n → ℤ) → ℝ) (X : ℝ), 1 ≤ X → (∀ a b, ν (a + b) ≤ ν a + ν b) →
  (∀ (t : ℤ) a, ν (t • a) = |(t : ℝ)| * ν a) → (∀ i, ν (Pi.single i 1) ≤ X) → (∀ a, ν a * X < 1 → ν a = 0) →
  ∀ a, ν a = 0 → ∃ q : ℤ, q ≠ 0 ∧ q • a ∈ Submodule.span ℤ {b | ν b = 0 ∧ ∀ i, |(b i : ℝ)| ≤ (X + 1) ^ c}
def IsLogHeightFinrankMatrixExistsPred : Prop := ∃ c : ℕ, c ≤ 5 ∧ ∀ (k : AlgClosureLoc10) [NumberField k] (x : k), x ≠ 0 →
  Height.logHeight₁ x * (Module.finrank ℚ k + 2) ^ c < 1 → ∃ e : ℕ, 0 < e ∧ e ≤ (Module.finrank ℚ k + 2) ^ c ∧ x ^ e = 1
end OptimalSubvarieties.MatrixLinearNs1842
end
section
namespace OptimalSubvarieties.MatrixLinearNs748
open Matrix Complex NumberField OptimalSubvarieties.MatrixLinearNs1842
open MatrixLinearNs790 (complexAnalyticDef_42 artinGaloisDef_26 matrixNormSumDef artinGaloisDef_98 matrix_linear_exists_lem SchemesCurvesNs116 CoreArithmeticNs1748 MatrixLinearNs2040 Std IsSumMatrixExistsPred det_eq_lem_278 IsRat matrixMatrixDef_106 submoduleMatrixMatrixDef_2 InjTypeclass ConvexMeasurePermNs)
def MatrixCardNormStruct : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 1 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) J θ (k : AlgClosureLoc10) [NumberField k]
  (η : ℝ) (N' R : ℕ) (w : ι → ℝ) (y : Fin (4 * R + 3) → ι → ℤ), CoreArithmeticNs1748 E J θ → 0 < N' → 1 ≤ η → 60 * R * matrixNormSumDef E J w ≤ 1 →
  (∀ σ, SchemesCurvesNs450 k σ → ∀ N, 0 < N → ∃ (u : _) (b : ι → ℤ), IsMatrixExistsPred38 E θ N σ u w (N' • b)) →
  (∀ N, 0 < N → N' ∣ N → ∀ t : ℚ, |t| ≤ R → WittSubspaceNs1056 (core_arithmetic_eq_lem_154 E θ N ((t : ℝ) • w)) ∧ absDef_560 (core_arithmetic_eq_lem_154 E θ N ((t : ℝ) • w)) ≤ η) →
  (∀ P x, ∃ a, ‖θ x‖ ≤ Real.exp η * ‖SchemesCurvesNs116 E (matrix_linear_exists_lem N' a) θ P‖) →
  c * Module.finrank ℚ k * (η + Real.log (R + 1)) < R → ∀ n : ℕ, ∃ ξ : Fin _ → ℂ, ξ ≠ 0 ∧ ∀ j : ℤ, |j| ≤ R * 2 ^ n →
    ∀ a : ι → ℤ, ∑ i, ξ i * SchemesCurvesNs116 E (matrix_linear_exists_lem N' (y i)) θ (((j : ℝ) / 2 ^ n) • w + artinGaloisDef_98 (N' • a)) = 0
def FinrankMatrixExpStruct : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M r : ℕ), 4 ∣ M → 0 < M → ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → Fintype.card ι ≤ R₀ → M ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 2 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) J θ g
  (k : AlgClosureLoc10) [NumberField k] (X : ℝ) (v : Matrix ι (Fin r) ℝ), CoreArithmeticNs1748 E J θ → IsSumMatrixExistsPred g E θ → g ≤ Fintype.card ι → Std E →
  Module.finrank ℚ k ≤ X → (∀ i j, |J i j| ≤ X) → WittSubspaceNs1056 (core_arithmetic_eq_lem_154 E θ M 0) → absDef_560 (core_arithmetic_eq_lem_154 E θ M 0) ≤ X →
  (∀ j, WittSubspaceNs1056 (core_arithmetic_eq_lem_154 E θ M (vᵀ j)) ∧ absDef_560 (core_arithmetic_eq_lem_154 E θ M (vᵀ j)) ≤ X) →
  (∀ P x, ∃ a, ‖θ x‖ ≤ Real.exp X * ‖core_arithmetic_eq_lem_154 E θ M P a‖) → IsMatrixMatrixExistsPred22 E θ k v → MatrixLinearNs100 v ((X + 2) ^ c)
def IsFinrankExistsPred30 : Prop := ∀ r : ℕ, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 2 R₀ ∧
  ∀ (k : AlgClosureLoc10) [NumberField k] (X : ℝ) (z : Fin r → ℂ), Module.finrank ℚ k ≤ X →
  (∀ j, MatrixLinearNs2372.ex (z j) ∈ k ∧ absDef_560 ![1, MatrixLinearNs2372.ex (z j)] ≤ X) → MatrixLinearNs100 (replicateRow Unit z) ((X + 2) ^ c)
def SubmoduleMatrixCardStruct : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → Fintype.card ι ≤ R₀ → ∃ m c : ℕ, m ≤ CoreArithmeticNs1418.E 2 R₀ ∧
  c ≤ CoreArithmeticNs1418.E 2 R₀ ∧ ∀ (E : Matrix ι ι ℤ) J (X : ℝ), MatrixLinearNs2040 E J → Std E →
  0 ≤ X → ConvexMeasurePermNs (InjTypeclass J) X → ∃ (A : Fin m → Matrix (ι × Fin 2) (ι × Fin 2) ℤ) (D : Fin m → ℕ),
    (∀ l, MatrixLinearNs62 E J (A l) (D l) ∧ (D l : ℝ) ≤ (X + 2) ^ c ∧ matrixMatrixDef_106 (coreArithmeticDef_1294 (A l)) ∈ InjTypeclass J ∧ ∀ p q, |(A l p q : ℝ)| ≤ (X + 2) ^ c) ∧
      InjTypeclass J ⊆ Submodule.span ℚ (Set.range fun l => matrixMatrixDef_106 (coreArithmeticDef_1294 (A l)))
def FinrankMatrixCardStruct : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 1 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) J θ (k : AlgClosureLoc10) [NumberField k]
  (w : ι → ℝ) (N : ℕ), CoreArithmeticNs1748 E J θ → 0 < N → (∀ σ, SchemesCurvesNs450 k σ → ∃ u b, IsMatrixExistsPred38 E θ N σ u w b) → ∃ k' : AlgClosureLoc10,
    FiniteDimensional ℚ k' ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ ArtinGaloisNs2632 k' (core_arithmetic_eq_lem_154 E θ N w)
def SubmoduleMatrixCardStruct6 : Prop := ∀ (m n : Type) [Fintype m] [Fintype n], ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → Fintype.card m ≤ R₀ → Fintype.card n ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 3 R₀ ∧
  ∀ (X : ℕ) (𝒮 : Set (Matrix m n ℤ)) (x : Matrix m n ℂ),
  (∀ i j, |(x i j).re| ≤ X) → (∀ a ∈ 𝒮, (∀ i j, |a i j| ≤ X) ∧ ∃ (e : ℕ) (z : ℤ), 0 < e ∧ e ≤ X ∧
    e * ∑ i, ∑ j, a i j * x i j = z) →
  ∃ (q : ℕ) (z : Matrix m n ℤ) (U : Submodule ℚ (Matrix m n ℚ)), 0 < q ∧ q ≤ (X + 2) ^ c ∧ (∀ i j, |z i j| ≤ (X + 2) ^ c) ∧
    MatrixLinearNs1724 U ((X + 2) ^ c) ∧ (∀ w, w ∈ U ↔ ∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * w i j = 0) ∧
    (∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * (x i j + z i j / q) = 0) ∧
    ∀ (K : Type) [Field K] [CharZero K] (w : Matrix m n K), w ∈ submoduleMatrixSubmoduleDef K U ↔ ∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * w i j = 0
end OptimalSubvarieties.MatrixLinearNs748
end
section
namespace OptimalSubvarieties.MatrixLinearNs748
open Matrix Complex NumberField MatrixLinearNs2372
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 absDef_560 WittSubspaceNs1056 IsMvpolyPolyCoeffNeZeroPred core_arithmetic_eq_lem_154 combinatorics_graph_mem_lem_360 PolynomialRingsNs2078 IsFinrankExistsPred20 IsFinrankLtPred2 CardStruct ArtinGaloisNs3102 WittSubspaceWeightNs10 MvpolyPolyStruct108)
open MatrixLinearNs2372.MatrixLinearNs1854 (ArtinGaloisNs846 PolynomialRingsNs56 WittSubspaceNs20)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
def IsExpNormLePred8 (g M b : ℕ) : Prop := ∀ τ : ArtinGaloisNs1088 g, CombinatoricsGraphNs10 (1 / N.zmodZmodDef g) τ → ∀ y,
  Real.exp (-(b * (1 + sumDef_590 τ))) ≤ ‖convex_measure_eq_lem_120 M τ y‖ ∧ ‖convex_measure_eq_lem_120 M τ y‖ ≤ b
def MatrixLinearNs618 (g M b : ℕ) : Prop := CoreArithmeticNs1418.CoreArithmeticNs3170 g M b ∧ IsExpNormLePred8 g M b ∧ MatrixLinearNs1698.ArtinGaloisNs636 g M ∧ MatrixLinearNs1698.ArtinGaloisNs636 g (M ^ 2)
def IsAbelianHeightsExistsPred104 : Prop := ∀ g M R₀, CoreArithmeticNs1418.CoreArithmeticNs3170 g M R₀ → ∃ e : ℕ, e ≤ CoreArithmeticNs1418.E 15 R₀ ∧
  ∀ (τ : ArtinGaloisNs1088 g) k η, CombinatoricsGraphNs10 (1 / N.zmodZmodDef g) τ → ArtinGaloisNs846 M k τ → PolynomialRingsNs56 M k τ η →
  let P := (Module.finrank ℚ k + η + 2) ^ e
  (∀ i j, |artinGaloisDef_132 τ i j| ≤ P) ∧ sumDef_590 τ ≤ P ∧ MatrixLinearNs790.ConvexMeasurePermNs (MatrixLinearNs790.InjTypeclass (-artinGaloisDef_132 τ)) P ∧ ∃ 𝔩, WittSubspaceNs20 𝔩 τ ∧ MatrixLinearNs790.ConvexMeasurePermNs (MatrixLinearNs1854.matrix_linear_le_lem_32 𝔩) P
def IsPrimeExistsPred82 : Prop := ∀ g M, MatrixLinearNs1698.ArtinGaloisNs636 g M → MatrixLinearNs1698.ArtinGaloisNs636 g (M ^ 2) → ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → M ≤ R₀ → ∃ C : ℕ, C ≤ CoreArithmeticNs1418.E 3 R₀ ∧
  ∀ (τ : ArtinGaloisNs1088 g) k, ArtinGaloisNs846 M k τ → ∃ k₁ : AlgClosureLoc10, FiniteDimensional ℚ k₁ ∧ k ≤ k₁ ∧
  Module.finrank ℚ k₁ ≤ C * Module.finrank ℚ k ^ 2 ∧ ∀ r (v : OptimalSubvarieties.MatrixLinearNs2262 g r ℝ) k', k₁ ≤ k' →
    (∀ j, ArtinGaloisNs2632 k' (core_arithmetic_eq_lem_154 (-J (Fin g) ℤ) (MatrixLinearNs1854.IsArtinGaloisLePred46 τ) M (vᵀ j))) → IsMatrixMatrixExistsPred22 (-J (Fin g) ℤ) (MatrixLinearNs1854.IsArtinGaloisLePred46 τ) k' v
def IsSubmoduleAbsExistsPred74 : Prop := ∀ g r m, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → r ≤ R₀ → m ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 5 R₀ ∧
  ∀ τ ∈ absDef_314 g, ∀ (v : OptimalSubvarieties.MatrixLinearNs2262 g r ℝ) (ψ : Fin m → AbelianHeightsNs14 g ℤ) (D : Fin m → ℕ) (X : ℕ),
  (∀ i j, |v i j| ≤ 1) → (∀ l, 0 < D l ∧ D l ≤ X ∧ combinatoricsGraphDef_32 (ψ l) ∈ MatrixLinearNs790.InjTypeclass (-artinGaloisDef_132 τ) ∧ ∀ i j, |ψ l i j| ≤ X) →
  MatrixLinearNs790.InjTypeclass (-artinGaloisDef_132 τ) ⊆ Submodule.span ℚ (Set.range fun l => combinatoricsGraphDef_32 (ψ l)) →
  MatrixLinearNs100 (of fun p : Fin (m * r) => (D p.divNat : ℝ)⁻¹ • toR (combinatoricsGraphDef_32 (ψ p.divNat)) *ᵥ vᵀ p.modNat)ᵀ X →
  ∃ (q : ℕ) (v₀ : OptimalSubvarieties.MatrixLinearNs2262 g r ℤ) (U : _), 0 < q ∧ q ≤ (X + 2) ^ c ∧ (∀ i j, |v₀ i j| ≤ (X + 2) ^ c) ∧ MatrixLinearNs1724 U ((X + 2) ^ c) ∧
    IsSubmoduleSumSubmoduleExistsPred τ v (matrixMatrixDef_222 q v₀) U
def IsSubmoduleAbsExistsPred14 : Prop := ∀ g r, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 5 R₀ ∧
  ∀ (U : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)) (X : ℕ), MatrixLinearNs1724 U X → ∃ χ : Fin (r * r) → MatrixLinearNs1734 r ℤ,
  (∀ l, ConvexMeasureNs724 (χ l) U ∧ ∀ i j, |χ l i j| ≤ (X + 2) ^ c) ∧ ∀ (s : ArtinGaloisNs1088 r) (Y n : ℕ), 0 < n → n ≤ Y → s.IsSymm → X ≤ Y → (∀ i j, |(s i j).re| ≤ Y) →
    MatrixLinearNs100 (replicateRow Unit fun l => (n : ℂ) * ((χ l).map Int.cast * s).trace) Y → ∃ (q : ℕ) (s₀ : MatrixLinearNs1734 r ℤ) (L : _), 0 < q ∧
      q ≤ (Y + 2) ^ c ∧ (∀ i j, |s₀ i j| ≤ (Y + 2) ^ c) ∧ MatrixLinearNs1724 L ((Y + 2) ^ c) ∧ IsSubmoduleExistsPred100 s U (matrixMatrixDef_222 q s₀) L
def IsSubmoduleAbsIffPred10 : Prop := ∀ g r, ∀ R₀ : ℕ, CoreArithmeticNs1418.ContainsSpecialLinear R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 5 R₀ ∧
  ∀ (𝔩 𝔢 : Submodule ℚ (AbelianHeightsNs14 g ℚ)) (U : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)) (L : Sub r) (X q q' : ℕ)
  (v₀ : OptimalSubvarieties.MatrixLinearNs2262 g r ℤ) (s₀ : MatrixLinearNs1734 r ℤ) (𝔥 : Lie (g + r)), MatrixLinearNs1724 𝔩 X → MatrixLinearNs1724 𝔢 X → MatrixLinearNs1724 U X → MatrixLinearNs1724 L X → 0 < q → q ≤ X → 0 < q' → q' ≤ X → (∀ i j, |v₀ i j| ≤ X) →
  (∀ i j, |s₀ i j| ≤ X) → s₀.IsSymm → (∀ A, A ∈ 𝔥 ↔ ∃ c a, ∃ v ∈ U, ∃ S ∈ L, combinatorics_graph_eq_lem_20 1 (matrixMatrixDef_222 q v₀) (matrixMatrixDef_222 q' s₀) * A *
    (combinatorics_graph_eq_lem_20 1 (matrixMatrixDef_222 q v₀) (matrixMatrixDef_222 q' s₀))⁻¹ = linearRecurrenceDef c a v S ∧ PolynomialRingsNs660 a ∧ (∃ b ∈ 𝔩, a - b ∈ 𝔢) ∧ ∀ w ∈ U, a * w ∈ U) →
  MatrixLinearNs1724 𝔥.toSubmodule ((X + 2) ^ c)
def IsAbsExistsPred176 : Prop := ∀ g M b, MatrixLinearNs618 g M b → ∀ r R₀, b ≤ R₀ → r ≤ R₀ → ∃ e : ℕ, e ≤ CoreArithmeticNs1418.E 16 R₀ ∧
  ∀ (T : ArtinGaloisNs1088 (g + r)) k (X : ℕ), IsSubmoduleMatrixAbsLePred (1 / N.zmodZmodDef g) T → IsFinrankLePred22 M T k X →
  ∃ (𝔩 : Lie g) (q : ℕ) (v₀ : OptimalSubvarieties.MatrixLinearNs2262 g r ℤ) (U : _), WittSubspaceNs20 𝔩 (tau_2 T) ∧ MatrixLinearNs790.ConvexMeasurePermNs (MatrixLinearNs1854.matrix_linear_le_lem_32 𝔩) ((X + 2) ^ e) ∧
    MatrixLinearNs790.ConvexMeasurePermNs (MatrixLinearNs790.InjTypeclass (-artinGaloisDef_132 (tau_2 T))) ((X + 2) ^ e) ∧ 0 < q ∧ q ≤ (X + 2) ^ e ∧ (∀ i j, |v₀ i j| ≤ (X + 2) ^ e) ∧
    MatrixLinearNs1724 U ((X + 2) ^ e) ∧ IsSubmoduleSumSubmoduleExistsPred (tau_2 T) (polynomial_rings_eq_lem_2610 T) (matrixMatrixDef_222 q v₀) U
def IsFinrankExistsPred164 : Prop := ∀ g M b, MatrixLinearNs618 g M b → ∀ r R₀, b ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 17 R₀ ∧
  ∀ (T : ArtinGaloisNs1088 (g + r)) (k : AlgClosureLoc10) [NumberField k] y, MatrixLinearNs1842.PolynomialRingsNs1702 M T k y →
    ∃ N : ℕ, MatrixLinearNs466 (combinatorics_graph_mem_lem_360 ⊥ T) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + MatrixLinearNs1842.ht y + 2) ^ c
end OptimalSubvarieties.MatrixLinearNs748
end
