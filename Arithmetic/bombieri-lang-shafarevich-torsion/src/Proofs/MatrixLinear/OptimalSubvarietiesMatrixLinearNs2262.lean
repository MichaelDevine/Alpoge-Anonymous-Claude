import Proofs.TensorLiouville.OptimalSubvarietiesSub
import Proofs.MatrixLinear.MatrixLinearNs2372ConvexMeasureNs1494

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

abbrev MatrixLinearNs2262 (g r : ℕ) (R : Type) := Matrix (artinGaloisDef_1040 g) (Fin r) R
abbrev MatrixLinearNs1734 (r : ℕ) (R : Type) := Matrix (Fin r) (Fin r) R
def matrix_linear_eq_lem_9940 (g r : ℕ) : artinGaloisDef_1040 g ⊕ (Fin r ⊕ Fin r) ≃ artinGaloisDef_1040 (g + r) :=
  (Equiv.sumSumSumComm _ _ _ _).trans (finSumFinEquiv.sumCongr finSumFinEquiv)
section
variable {R : Type} [Field R]
def core_arithmetic_eq_lem_17920 (a : AbelianHeightsNs14 g R) (v : MatrixLinearNs2262 g r R) (v' : Matrix (Fin r) (artinGaloisDef_1040 g) R) (S c d : MatrixLinearNs1734 r R) : AbelianHeightsNs14 (g + r) R :=
  reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) (fromBlocks a (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 d))
def linearRecurrenceDef (c : R) (a : AbelianHeightsNs14 g R) (v : MatrixLinearNs2262 g r R) (S : MatrixLinearNs1734 r R) : AbelianHeightsNs14 (g + r) R :=
  core_arithmetic_eq_lem_17920 a v (-(vᵀ * J (Fin g) R)) S (-c • 1) (c • 1)
def matrixLinearDef_962 (p q : MatrixLinearNs2262 g r R) : MatrixLinearNs1734 r R := qᵀ * J (Fin g) R * p - pᵀ * J (Fin g) R * q
def combinatorics_graph_eq_lem_20 (γ : AbelianHeightsNs14 g R) (b : MatrixLinearNs2262 g r R) (c : MatrixLinearNs1734 r R) : AbelianHeightsNs14 (g + r) R :=
  core_arithmetic_eq_lem_17920 γ b (-(bᵀ * J (Fin g) R * γ)) (c - (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b)) 1 1
def submoduleMatrixSubmoduleDef (K : Type) [Field K] {m n : Type} (U : Submodule ℚ (Matrix m n ℚ)) : Submodule K (Matrix m n K) :=
  Submodule.span K ((fun A => A.map (Rat.cast : ℚ → K)) '' (U : Set (Matrix m n ℚ)))
end
def matrixMatrixDef_14 {m n : Type} (A : Matrix m n ℝ) : Matrix m n ℂ := A.map ofReal
def submoduleMatrixMatrixDef_2 {m n : Type} (A : Matrix m n ℚ) : Matrix m n ℝ := A.map (Rat.cast : ℚ → ℝ)
def IsConvexMeasureExistsPred2 (τ : ArtinGaloisNs1088 g) (v : MatrixLinearNs2262 g r ℝ) (s : ArtinGaloisNs1088 r) : ArtinGaloisNs1088 (g + r) :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks τ (matrixDef_792 τ * matrixMatrixDef_14 v) (matrixDef_792 τ * matrixMatrixDef_14 v)ᵀ
    (s - (2 : ℂ)⁻¹ • ((matrixMatrixDef_14 v.toRows₂)ᵀ * (matrixDef_792 τ * matrixMatrixDef_14 v) + (matrixDef_792 τ * matrixMatrixDef_14 v)ᵀ * matrixMatrixDef_14 v.toRows₂)))
def submoduleDef_176 (T : ArtinGaloisNs1088 (g + r)) : Matrix (Fin g) (Fin r) ℂ := T.submatrix (Fin.castAdd r) (Fin.natAdd g)
def polynomial_rings_eq_lem_2610 (T : ArtinGaloisNs1088 (g + r)) : MatrixLinearNs2262 g r ℝ :=
  fromRows ((submoduleDef_176 T).map re - (tau_2 T).map re * (((tau_2 T).map im)⁻¹ * (submoduleDef_176 T).map im))
    (-(((tau_2 T).map im)⁻¹ * (submoduleDef_176 T).map im))
def matrixLinearDef_1370 (T : ArtinGaloisNs1088 (g + r)) : ArtinGaloisNs1088 r := T.submatrix (Fin.natAdd g) (Fin.natAdd g) +
  (2 : ℂ)⁻¹ • ((matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T).toRows₂)ᵀ * submoduleDef_176 T + (submoduleDef_176 T)ᵀ * matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T).toRows₂)
def IsMatrixLinearMemPred2 (α : AbelianHeightsNs14 (g + r) ℚ) : Prop := α ∈ symplecticGroup (Fin (g + r)) ℚ ∧ ∀ j, α *ᵥ low ℚ g j = low ℚ g j
def tensorLiouvilleDef_20 (𝔩 : Lie (g + r)) : Lie g := LieSubalgebra.lieSpan ℚ _ {a | linearRecurrenceDef 0 a (0 : MatrixLinearNs2262 g r ℚ) 0 ∈ 𝔩}
def submoduleAbsDef_2 (𝔩 : Lie (g + r)) : Submodule ℚ (MatrixLinearNs2262 g r ℚ) := Submodule.span ℚ {v | linearRecurrenceDef 0 0 v 0 ∈ 𝔩}
def core_arithmetic_eq_lem_192 (𝔩 : Lie (g + r)) : Sub r := Submodule.span ℚ {S | linearRecurrenceDef 0 0 (0 : MatrixLinearNs2262 g r ℚ) S ∈ 𝔩}
def IsConvexMeasureLtPred (g r : ℕ) : AbelianHeightsNs14 (g + r) ℚ := linearRecurrenceDef 1 0 (0 : MatrixLinearNs2262 g r ℚ) 0
def mk (ε : Bool) (𝔥 : Lie g) (B : Submodule ℚ (MatrixLinearNs2262 g r ℚ)) (L : Sub r) : Lie (g + r) :=
  LieSubalgebra.lieSpan ℚ _ {A | ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = linearRecurrenceDef c a v S}
def CoreArithmeticNs1322 (𝔥 : Lie g) (B : Submodule ℚ (MatrixLinearNs2262 g r ℚ)) (L : Sub r) : Prop := IsMatrixMatrixEqZeroPred2 𝔥 ∧ (∀ S ∈ L, S.IsSymm) ∧
  (∀ a ∈ 𝔥, ∀ v ∈ B, a * v ∈ B) ∧ ∀ v ∈ B, ∀ v' ∈ B, matrixLinearDef_962 v v' ∈ L
def submodule_abs_mem_lem_20 {G : ℕ} (𝔩 : Lie G) (T : ArtinGaloisNs1088 G) : Submodule ℂ (ArtinGaloisNs1088 G) :=
  Submodule.span ℂ ((fun A => matrixDef_792 T * toC A * matrixDef_106 T) '' (𝔩 : Set (AbelianHeightsNs14 G ℚ)))
def IsSubmoduleMatrixAbsLePred (c : ℝ) (T : ArtinGaloisNs1088 (g + r)) : Prop :=
  T ∈ absDef_574 g r ∧ CombinatoricsGraphNs10 c (tau_2 T) ∧ (∀ i j, |polynomial_rings_eq_lem_2610 T i j| ≤ 1) ∧ ∀ i j, |(matrixLinearDef_1370 T i j).re| ≤ 1
def MatrixLinearNs1724 {m n : Type} (U : Submodule ℚ (Matrix m n ℚ)) (N : ℕ) : Prop :=
  U ≤ Submodule.span ℚ {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N) ∧ B.map (Int.cast : ℤ → ℚ) = A}
structure MatrixLinearStruct100 (𝔩 : Lie (g + r)) (T : ArtinGaloisNs1088 (g + r)) (D : Set (Fin (finrankDef_12 𝔩 T) → ℂ))
    (Φ : (Fin (finrankDef_12 𝔩 T) → ℂ) → ArtinGaloisNs1088 (g + r)) (Ξ : Fin (finrankDef_12 𝔩 T) → ArtinGaloisNs1088 (g + r)) : Prop where
  op : IsOpen D ∧ Convex ℝ D ∧ 0 ∈ D ∧ Φ 0 = T ∧ Φ '' D = submoduleAbsDef 𝔩 T
  matrix_linear_eq_lem_6810 : ∀ i j, AnalyticOnNhd ℂ (fun w => Φ w i j) D
  ind : LinearIndependent ℂ Ξ
  rat : ∀ w ∈ D, ∃ k : ArtinGaloisNs1088 (g + r), k.det ≠ 0 ∧ matrixDef_106 (Φ w) * k = matrixLinearDef_1116 T * fromRows 1 (∑ i, w i • Ξ i)
  tan : ∀ w ∈ D, Function.Injective (fderiv ℂ (fun w i j => Φ w i j) w) ∧
    ∀ Δ : ArtinGaloisNs1088 (g + r), Δ ∈ submodule_abs_mem_lem_20 𝔩 (Φ w) ↔ ∃ y, Δ = Matrix.of (fderiv ℂ (fun w i j => Φ w i j) w y)
  sub : ∀ 𝔨, ArtinGaloisNs1668 𝔨 T → ∃ U : Submodule ℂ (Fin (finrankDef_12 𝔩 T) → ℂ), Module.finrank ℂ U = finrankDef_12 (𝔩 ⊓ 𝔨) T ∧
    (∀ w ∈ D, Φ w ∈ submoduleAbsDef 𝔨 T ↔ w ∈ U) ∧ ∀ y, Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y) ∈ submodule_abs_mem_lem_20 𝔨 T ↔ y ∈ U
def matrixLinearDef_806 {g₁ r₁ : ℕ} {R : Type} [Zero R] (A : AbelianHeightsNs14 (g₁ + r₁) R) (B : AbelianHeightsNs14 (g + r) R) : AbelianHeightsNs14 ((g₁ + g) + (r₁ + r)) R :=
  let e := (Equiv.sumSumSumComm _ _ _ _).trans ((convex_measure_eq_lem_4402 g₁ r₁ g r).sumCongr (convex_measure_eq_lem_4402 g₁ r₁ g r))
  reindex e e (fromBlocks A 0 0 B)
def pull {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℚ) (T : ArtinGaloisNs1088 (g + r)) : ArtinGaloisNs1088 (g + r') :=
  IsConvexMeasureExistsPred2 (tau_2 T) (polynomial_rings_eq_lem_2610 T * submoduleMatrixMatrixDef_2 D) ((matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 D))ᵀ * matrixLinearDef_1370 T * matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 D))
def mvpoly_poly_coeff_ne_zero_lem {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℚ) (𝔩 : Lie (g + r)) : Lie (g + r') :=
  LieSubalgebra.lieSpan ℚ _ {A | ∃ c a v S, linearRecurrenceDef c a v S ∈ 𝔩 ∧ A = linearRecurrenceDef c a (v * D) (Dᵀ * S * D)}

def IsMatrixLinearIffPred110 : Prop := ∀ g r, (∀ (R : Type) [Field R] (c c' t : R) (a a' : AbelianHeightsNs14 g R) (v v' : MatrixLinearNs2262 g r R) (S S' : MatrixLinearNs1734 r R),
    linearRecurrenceDef c a v S + t • linearRecurrenceDef c' a' v' S' = linearRecurrenceDef (c + t * c') (a + t • a') (v + t • v') (S + t • S') ∧
    (linearRecurrenceDef c a v S = linearRecurrenceDef c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S') ∧ artin_galois_mem_lem_1100 (linearRecurrenceDef c a v S) = a ∧
    (matrixLinearDef_962 v v').IsSymm ∧ (PolynomialRingsNs660 a → PolynomialRingsNs660 a' → linearRecurrenceDef c a v S * linearRecurrenceDef c' a' v' S' - linearRecurrenceDef c' a' v' S' * linearRecurrenceDef c a v S =
      linearRecurrenceDef 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (matrixLinearDef_962 v v' + (2 * c') • S - (2 * c) • S'))) ∧
  (∀ (R : Type) [Field R] (A : AbelianHeightsNs14 (g + r) R) (c : R), (PolynomialRingsNs660 A ∧ ∀ j, A *ᵥ low R g j = -c • low R g j) ↔
    ∃ a v S, PolynomialRingsNs660 a ∧ S.IsSymm ∧ A = linearRecurrenceDef c a v S) ∧
  (∀ 𝔲 : Sub r, ∀ A, A ∈ subsetEqualIndicator g 𝔲 ↔ ∃ S ∈ 𝔲, A = linearRecurrenceDef 0 0 0 S) ∧
  ∀ ε 𝔥 (B : Submodule ℚ (MatrixLinearNs2262 g r ℚ)) L, CoreArithmeticNs1322 𝔥 B L → (∀ A, A ∈ mk ε 𝔥 B L ↔
    ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = linearRecurrenceDef c a v S) ∧
    tensorLiouvilleDef_20 (mk ε 𝔥 B L) = 𝔥 ∧ submoduleAbsDef_2 (mk ε 𝔥 B L) = B ∧ core_arithmetic_eq_lem_192 (mk ε 𝔥 B L) = L
def IsMatrixLinearIffPred122 : Prop := ∀ g r, (∀ (R : Type) [Field R] [CharZero R],
    (∀ α : AbelianHeightsNs14 (g + r) R, (α ∈ symplecticGroup (Fin (g + r)) R ∧ ∀ j, α *ᵥ low R g j = low R g j) ↔
      ∃ γ ∈ symplecticGroup (Fin g) R, ∃ b c, c.IsSymm ∧ α = combinatorics_graph_eq_lem_20 γ b c) ∧ combinatorics_graph_eq_lem_20 1 (0 : MatrixLinearNs2262 g r R) 0 = 1 ∧
    ∀ γ ∈ symplecticGroup (Fin g) R, ∀ (b : MatrixLinearNs2262 g r R) c, artin_galois_mem_lem_1100 (combinatorics_graph_eq_lem_20 γ b c) = γ ∧
      (∀ γ' b' c', combinatorics_graph_eq_lem_20 γ b c * combinatorics_graph_eq_lem_20 γ' b' c' = combinatorics_graph_eq_lem_20 (γ * γ') (b + γ * b') (c + c' + (2 : R)⁻¹ • matrixLinearDef_962 b (γ * b'))) ∧
      ∀ t a v S, PolynomialRingsNs660 a → combinatorics_graph_eq_lem_20 γ b c * linearRecurrenceDef t a v S = linearRecurrenceDef t (γ * a * γ⁻¹) (γ * v - γ * a * γ⁻¹ * b + t • b)
        (S + matrixLinearDef_962 b (γ * v) - (2 : R)⁻¹ • matrixLinearDef_962 b (γ * a * γ⁻¹ * b) + (2 * t) • c) * combinatorics_graph_eq_lem_20 γ b c) ∧
  (∃ P : Subgroup (IsMultiplicativeSpectrumPoint (g + r)), ∀ γ, γ ∈ P ↔ MatrixLinearNs1276 γ) ∧
  (∀ γ : IsMultiplicativeSpectrumPoint (g + r), MatrixLinearNs1276 γ → IsMatrixLinearMemPred2 (combinatoricsGraphDef_32 γ.1) ∧ ∃ (γ₀ : IsMultiplicativeSpectrumPoint g) (b : MatrixLinearNs2262 g r ℤ) (c : MatrixLinearNs1734 r ℤ), γ₀.1 = artin_galois_mem_lem_1100 γ.1 ∧
    combinatoricsGraphDef_32 γ.1 = combinatorics_graph_eq_lem_20 (combinatoricsGraphDef_32 γ₀.1) (b.map Int.cast) ((2 : ℚ)⁻¹ • c.map Int.cast)) ∧
  ∀ (γ₀ : IsMultiplicativeSpectrumPoint g) (b : MatrixLinearNs2262 g r ℤ) (x : MatrixLinearNs1734 r ℝ), x.IsSymm → ∃ γ : IsMultiplicativeSpectrumPoint (g + r), MatrixLinearNs1276 γ ∧ ∃ c : MatrixLinearNs1734 r ℚ,
    combinatoricsGraphDef_32 γ.1 = combinatorics_graph_eq_lem_20 (combinatoricsGraphDef_32 γ₀.1) (b.map Int.cast) c ∧ ∀ i j, |x i j + c i j| ≤ 1 / 2
def IsMatrixLinearIffPred138 : Prop := ∀ g r, (∀ T ∈ absDef_574 g r, IsConvexMeasureExistsPred2 (tau_2 T) (polynomial_rings_eq_lem_2610 T) (matrixLinearDef_1370 T) = T ∧ (matrixLinearDef_1370 T).IsSymm ∧
    (T ∈ absDef_314 (g + r) ↔ ((matrixLinearDef_1370 T).map im).PosDef) ∧ ∀ S, T + IsMatrixCoeffMatrixEqZeroPred g S = IsConvexMeasureExistsPred2 (tau_2 T) (polynomial_rings_eq_lem_2610 T) (matrixLinearDef_1370 T + S)) ∧
  (∀ τ ∈ absDef_314 g, ∀ (v : MatrixLinearNs2262 g r ℝ) s, s.IsSymm → IsConvexMeasureExistsPred2 τ v s ∈ absDef_574 g r ∧ tau_2 (IsConvexMeasureExistsPred2 τ v s) = τ ∧ polynomial_rings_eq_lem_2610 (IsConvexMeasureExistsPred2 τ v s) = v ∧
    matrixLinearDef_1370 (IsConvexMeasureExistsPred2 τ v s) = s ∧ ∀ γ ∈ symplecticGroup (Fin g) ℚ, ∀ b c, c.IsSymm → artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 γ b c) (IsConvexMeasureExistsPred2 τ v s) =
      IsConvexMeasureExistsPred2 (artinGaloisDef_1512 γ τ) (toR γ * v + submoduleMatrixMatrixDef_2 b) (s + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 c + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) (toR γ * v)))) ∧
  (∀ γ : IsMultiplicativeSpectrumPoint (g + r), MatrixLinearNs1276 γ → ∀ T, (den γ.1 T).det = (den (artin_galois_mem_lem_1100 γ.1) (tau_2 T)).det) ∧
  ContinuousOn polynomial_rings_eq_lem_2610 (absDef_574 g r) ∧ ContinuousOn matrixLinearDef_1370 (absDef_574 g r) ∧
  (Continuous fun p : ArtinGaloisNs1088 g × MatrixLinearNs2262 g r ℝ × ArtinGaloisNs1088 r => IsConvexMeasureExistsPred2 p.1 p.2.1 p.2.2) ∧
  ∀ c, (∀ τ ∈ absDef_314 g, ∃ γ : IsMultiplicativeSpectrumPoint g, CombinatoricsGraphNs10 c (arithmeticAction γ.1 τ)) → ∀ T ∈ absDef_574 g r, ∃ γ, MatrixLinearNs1276 γ ∧ IsSubmoduleMatrixAbsLePred c (arithmeticAction γ.1 T)
def IsDetIffPred6 : Prop := ∀ g r, ∀ T ∈ absDef_574 g r, (matrixLinearDef_1116 T).det ≠ 0 ∧ (∀ A, IsMatrixLinearEqPred1162 T A ↔ A = matrixLinearDef_1292 T) ∧
  matrixLinearDef_1292 T = linearRecurrenceDef I (matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T))) (I • matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T) - matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T) * polynomial_rings_eq_lem_2610 T))
    ((2 * I) • matrixLinearDef_1370 T - (2 : ℂ)⁻¹ • matrixMatrixDef_14 (matrixLinearDef_962 (polynomial_rings_eq_lem_2610 T) (artinGaloisDef_132 (tau_2 T) * polynomial_rings_eq_lem_2610 T))) ∧
  ∀ α, IsMatrixLinearMemPred2 α → artinGaloisDef_1512 α T ∈ absDef_574 g r ∧ matrixLinearDef_1292 (artinGaloisDef_1512 α T) = toC α * matrixLinearDef_1292 T * (toC α)⁻¹ ∧
    ∀ β, IsMatrixLinearMemPred2 β → artinGaloisDef_1512 (β * α) T = artinGaloisDef_1512 β (artinGaloisDef_1512 α T)
def IsMatrixLinearIffPred6 : Prop := ∀ g r, (∀ 𝒮 : Set (Lie (g + r)), core_arithmetic_le_lem (sInf 𝒮) = ⨅ 𝔥 ∈ 𝒮, core_arithmetic_le_lem 𝔥) ∧
  (∃ 𝔭 : Lie (g + r), (∀ A, A ∈ 𝔭 ↔ IsTensorLiouvilleExistsPred10 A) ∧ ∀ T ∈ absDef_574 g r, ConvexMeasureNs1540 𝔭 T ∧ submoduleAbsDef 𝔭 T = absDef_574 g r ∧
    finrankDef_12 𝔭 T = (g + r) * (g + r + 1) / 2) ∧
  ∀ T ∈ absDef_574 g r, ConvexMeasureNs1540 (submoduleDef_14 T) T ∧ (∀ 𝔥, matrixLinearDef_1292 T ∈ core_arithmetic_le_lem 𝔥 → submoduleDef_14 T ≤ 𝔥) ∧ (∀ 𝔥, ConvexMeasureNs1540 𝔥 T → ArtinGaloisNs1668 𝔥 T ∧ submoduleAbsDef 𝔥 T = IsSubmoduleAbsExistsPred22 𝔥) ∧
    (∀ 𝔩 : Lie (g + r), (∀ A ∈ 𝔩, IsTensorLiouvilleExistsPred10 A) → (ArtinGaloisNs1668 𝔩 T ↔ submoduleDef_14 T ≤ 𝔩.normalizer)) ∧
    (∀ 𝔥, T ∈ IsSubmoduleAbsExistsPred22 𝔥 → ∃ h_step_hyp_41076, ConvexMeasureNs1540 h_step_hyp_41076 T ∧ IsSubmoduleAbsExistsPred22 h_step_hyp_41076 = IsSubmoduleAbsExistsPred22 𝔥) ∧
    ∀ 𝔲 : Sub r, (∀ S ∈ 𝔲, S.IsSymm) → ConvexMeasureNs1540 (tensorLiouvilleDef_70 𝔲 T) T ∧ ArtinGaloisNs1668 (subsetEqualIndicator g 𝔲) T ∧ finrankDef_12 (subsetEqualIndicator g 𝔲) T = Module.finrank ℚ 𝔲 ∧
      submoduleAbsDef (subsetEqualIndicator g 𝔲) T = {T' | ∃ S ∈ submoduleMatrixSubmoduleDef ℂ 𝔲, T' = T + IsMatrixCoeffMatrixEqZeroPred g S}
def IsMatrixLinearMemPred62 : Prop := ∀ g r (α : AbelianHeightsNs14 (g + r) ℚ), IsMatrixLinearMemPred2 α → IsMatrixLinearMemPred2 α⁻¹ ∧ (∀ 𝔲 : Sub r, CoreArithmeticNs3204 α (subsetEqualIndicator g 𝔲) (subsetEqualIndicator g 𝔲)) ∧
  (∀ 𝔲, ∀ T ∈ absDef_574 g r, CoreArithmeticNs3204 α (tensorLiouvilleDef_70 𝔲 T) (tensorLiouvilleDef_70 𝔲 (artinGaloisDef_1512 α T))) ∧ ∀ 𝔩 h_step_hyp_27536, CoreArithmeticNs3204 α 𝔩 h_step_hyp_27536 →
    (∀ γ : IsMultiplicativeSpectrumPoint (g + r), α = combinatoricsGraphDef_32 γ.1 → ∀ N, MatrixLinearNs466 𝔩 N → MatrixLinearNs466 h_step_hyp_27536 N) ∧ (∀ A, A ∈ matrix_linear_prop_of_matrix_lem 𝔩 → (∀ B ∈ 𝔩, IsTensorLiouvilleExistsPred10 B) → α * A * α⁻¹ ∈ matrix_linear_prop_of_matrix_lem h_step_hyp_27536) ∧
    ∀ T ∈ absDef_574 g r, (ArtinGaloisNs1668 𝔩 T → ArtinGaloisNs1668 h_step_hyp_27536 (artinGaloisDef_1512 α T)) ∧ (ConvexMeasureNs1540 𝔩 T → ConvexMeasureNs1540 h_step_hyp_27536 (artinGaloisDef_1512 α T)) ∧
      artinGaloisDef_1512 α '' submoduleAbsDef 𝔩 T = submoduleAbsDef h_step_hyp_27536 (artinGaloisDef_1512 α T) ∧ finrankDef_12 h_step_hyp_27536 (artinGaloisDef_1512 α T) = finrankDef_12 𝔩 T
def IsMatrixLinearIffPred74 : Prop := ∀ g r, ∀ T ∈ absDef_574 g r, (∃ v₀ s₀, s₀.IsSymm ∧ IsConvexMeasureLtPred g r ∈ submoduleDef_14 (artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 v₀ s₀) T)) ∧
  (∀ 𝔥 B L, CoreArithmeticNs1322 𝔥 B L → (ConvexMeasureNs1540 (mk true 𝔥 B L) T ↔ MatrixLinearNs2372.ConvexMeasureNs1540 𝔥 (tau_2 T) ∧ polynomial_rings_eq_lem_2610 T ∈ submoduleMatrixSubmoduleDef ℝ B ∧ matrixLinearDef_1370 T ∈ submoduleMatrixSubmoduleDef ℂ L) ∧
    (ArtinGaloisNs1668 (mk false 𝔥 B L) T ↔ MatrixLinearNs2372.ArtinGaloisNs1668 𝔥 (tau_2 T) ∧ (∀ b ∈ B, artinGaloisDef_132 (tau_2 T) * submoduleMatrixMatrixDef_2 b ∈ submoduleMatrixSubmoduleDef ℝ B ∧ matrixLinearDef_962 (polynomial_rings_eq_lem_2610 T) (submoduleMatrixMatrixDef_2 b) ∈ submoduleMatrixSubmoduleDef ℝ L) ∧
      ∀ a ∈ 𝔥, toR a * polynomial_rings_eq_lem_2610 T ∈ submoduleMatrixSubmoduleDef ℝ B)) ∧
  (∀ 𝔩 : Lie (g + r), (∀ A ∈ 𝔩, IsTensorLiouvilleExistsPred10 A) → IsConvexMeasureLtPred g r ∈ 𝔩.normalizer → CoreArithmeticNs1322 (tensorLiouvilleDef_20 𝔩) (submoduleAbsDef_2 𝔩) (core_arithmetic_eq_lem_192 𝔩) ∧
    mk false (tensorLiouvilleDef_20 𝔩) (submoduleAbsDef_2 𝔩) (core_arithmetic_eq_lem_192 𝔩) ≤ 𝔩 ∧ (IsConvexMeasureLtPred g r ∈ 𝔩 → 𝔩 = mk true (tensorLiouvilleDef_20 𝔩) (submoduleAbsDef_2 𝔩) (core_arithmetic_eq_lem_192 𝔩)) ∧
    (ArtinGaloisNs1668 𝔩 T → ArtinGaloisNs1668 (mk false (tensorLiouvilleDef_20 𝔩) (submoduleAbsDef_2 𝔩) (core_arithmetic_eq_lem_192 𝔩)) T ∧
      submoduleAbsDef 𝔩 T = {T' ∈ absDef_574 g r | tau_2 T' ∈ MatrixLinearNs2372.submoduleAbsDef (tensorLiouvilleDef_20 𝔩) (tau_2 T) ∧ polynomial_rings_eq_lem_2610 T' - polynomial_rings_eq_lem_2610 T ∈ submoduleMatrixSubmoduleDef ℝ (submoduleAbsDef_2 𝔩) ∧
        matrixLinearDef_1370 T' - matrixLinearDef_1370 T ∈ submoduleMatrixSubmoduleDef ℂ (core_arithmetic_eq_lem_192 𝔩)} ∧
      2 * finrankDef_12 𝔩 T = 2 * MatrixLinearNs2372.finrankDef_12 (tensorLiouvilleDef_20 𝔩) (tau_2 T) + Module.finrank ℚ (submoduleAbsDef_2 𝔩) + 2 * Module.finrank ℚ (core_arithmetic_eq_lem_192 𝔩))) ∧
  (IsConvexMeasureLtPred g r ∈ submoduleDef_14 T → tensorLiouvilleDef_20 (submoduleDef_14 T) = MatrixLinearNs2372.submoduleDef_14 (tau_2 T))
def IsMatrixLinearExistsPred552 : Prop := ∀ g r (𝔩 : Lie (g + r)) T, ArtinGaloisNs1668 𝔩 T → ∃ D Φ Ξ, MatrixLinearStruct100 𝔩 T D Φ Ξ
def IsMatrixLinearIffPred28 : Prop := ∀ g r (𝔩 : Lie (g + r)) T, ArtinGaloisNs1668 𝔩 T → T ∈ submoduleAbsDef 𝔩 T ∧
  (∀ T' ∈ submoduleAbsDef 𝔩 T, ArtinGaloisNs1668 𝔩 T' ∧ submoduleAbsDef 𝔩 T' = submoduleAbsDef 𝔩 T ∧ finrankDef_12 𝔩 T' = finrankDef_12 𝔩 T) ∧
  (∀ T' ∈ absDef_574 g r, T' ∈ closure (submoduleAbsDef 𝔩 T) → T' ∈ submoduleAbsDef 𝔩 T) ∧
  (∀ 𝔨, ArtinGaloisNs1668 𝔨 T → ArtinGaloisNs1668 (𝔩 ⊓ 𝔨) T ∧ submoduleAbsDef (𝔩 ⊓ 𝔨) T = submoduleAbsDef 𝔩 T ∩ submoduleAbsDef 𝔨 T ∧ submodule_abs_mem_lem_20 (𝔩 ⊓ 𝔨) T = submodule_abs_mem_lem_20 𝔩 T ⊓ submodule_abs_mem_lem_20 𝔨 T ∧
    (submoduleAbsDef 𝔩 T ⊆ submoduleAbsDef 𝔨 T ↔ finrankDef_12 𝔩 T ≤ finrankDef_12 (𝔩 ⊓ 𝔨) T) ∧ (𝔨 ≤ 𝔩.normalizer → ArtinGaloisNs1668 (𝔩 ⊔ 𝔨) T ∧
      finrankDef_12 (𝔩 ⊔ 𝔨) T + finrankDef_12 (𝔩 ⊓ 𝔨) T = finrankDef_12 𝔩 T + finrankDef_12 𝔨 T)) ∧
  (∀ S : MatrixLinearNs1734 r ℚ, IsMatrixCoeffMatrixEqZeroPred g (matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 S)) ∈ submodule_abs_mem_lem_20 𝔩 T → linearRecurrenceDef 0 0 0 S ∈ 𝔩)
def AnalyticStruct : Prop := ∀ g r (κ : Type) [Fintype κ] (D : Set (κ → ℂ)) (β : (κ → ℂ) → ArtinGaloisNs1088 (g + r))
  (𝒳 : Set (Set (ArtinGaloisNs1088 (g + r)))), IsOpen D → IsConnected D → (∀ i j, AnalyticOnNhd ℂ (fun w => β w i j) D) →
    𝒳.Countable → (∀ X ∈ 𝒳, ∃ 𝔩 T, ArtinGaloisNs1668 𝔩 T ∧ X = submoduleAbsDef 𝔩 T) → β '' D ⊆ absDef_574 g r →
    (∃ w ∈ D, ∀ᶠ w' in 𝓝 w, β w' ∈ ⋃₀ 𝒳) → ∃ X ∈ 𝒳, β '' D ⊆ X
def IsMatrixLinearIffPred48 : Prop := ∀ g₁ r₁ g r, (∀ (s : ArtinGaloisNs1088 (g₁ + r₁)) (T : ArtinGaloisNs1088 (g + r)),
    (zmodDef_96 s T ∈ absDef_574 _ _ ↔ s ∈ absDef_574 g₁ r₁ ∧ T ∈ absDef_574 g r) ∧ (∀ c, IsSubmoduleMatrixAbsLePred c s → IsSubmoduleMatrixAbsLePred c T → IsSubmoduleMatrixAbsLePred c (zmodDef_96 s T)) ∧
    (zmodDef_96 s T ∈ absDef_574 _ _ → matrixLinearDef_1292 (zmodDef_96 s T) = matrixLinearDef_806 (matrixLinearDef_1292 s) (matrixLinearDef_1292 T))) ∧
  (∀ (γ₁ : IsMultiplicativeSpectrumPoint (g₁ + r₁)) (γ : IsMultiplicativeSpectrumPoint (g + r)), MatrixLinearNs1276 γ₁ → MatrixLinearNs1276 γ → ∃ δ, MatrixLinearNs1276 δ ∧ δ.1 = matrixLinearDef_806 γ₁.1 γ.1 ∧
    ∀ s ∈ absDef_574 g₁ r₁, ∀ T ∈ absDef_574 g r, arithmeticAction δ.1 (zmodDef_96 s T) = zmodDef_96 (arithmeticAction γ₁.1 s) (arithmeticAction γ.1 T)) ∧
  (∀ 𝔥 (s : ArtinGaloisNs1088 (g₁ + r₁)) (T : ArtinGaloisNs1088 (g + r)), ConvexMeasureNs1540 𝔥 (zmodDef_96 s T) → ∃ 𝔨, ArtinGaloisNs1668 𝔨 T ∧
    submoduleAbsDef 𝔨 T = {T' | ConvexMeasureNs1540 𝔥 (zmodDef_96 s T')} ∧ ∀ Δ, Δ ∈ submodule_abs_mem_lem_20 𝔨 T ↔ zmodDef_96 0 Δ ∈ submodule_abs_mem_lem_20 𝔥 (zmodDef_96 s T)) ∧
  ∀ 𝔮 𝔟 val_fld_1926 : Lie (g + r), (∀ A ∈ 𝔮, IsTensorLiouvilleExistsPred10 A) → 𝔟 ≤ 𝔮 → 𝔮 ≤ 𝔟.normalizer → val_fld_1926 ≤ 𝔮 → ∃ 𝔥 : Lie ((g + g) + (r + r)),
    ∀ X, ConvexMeasureNs1540 𝔥 X ↔ ∃ T T', X = zmodDef_96 T T' ∧ ConvexMeasureNs1540 𝔮 T ∧ ConvexMeasureNs1540 val_fld_1926 T' ∧ T' ∈ submoduleAbsDef 𝔟 T
def IsMatrixLePred6 : Prop := ∀ g r r' (D : Matrix (Fin r) (Fin r') ℚ), (∀ T ∈ absDef_574 g r, pull D T ∈ absDef_574 g r' ∧
    submoduleDef_14 (pull D T) = mvpoly_poly_coeff_ne_zero_lem D (submoduleDef_14 T) ∧ submoduleDef_176 (pull D T) = submoduleDef_176 T * matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 D) ∧
    (pull D T).submatrix (Fin.natAdd g) (Fin.natAdd g) =
      (matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 D))ᵀ * T.submatrix (Fin.natAdd g) (Fin.natAdd g) * matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 D) ∧
    ∀ 𝔩, ArtinGaloisNs1668 𝔩 T → ArtinGaloisNs1668 (mvpoly_poly_coeff_ne_zero_lem D 𝔩) (pull D T) ∧ pull D '' submoduleAbsDef 𝔩 T = submoduleAbsDef (mvpoly_poly_coeff_ne_zero_lem D 𝔩) (pull D T) ∧
      ∀ 𝔢 : Sub r, subsetEqualIndicator g 𝔢 ≤ 𝔩 → (∀ S ∈ 𝔢, Dᵀ * S * D = 0) →
        finrankDef_12 (mvpoly_poly_coeff_ne_zero_lem D 𝔩) (pull D T) + Module.finrank ℚ 𝔢 ≤ finrankDef_12 𝔩 T) ∧
  ∀ 𝔩 : Lie (g + r), (∀ A ∈ 𝔩, IsTensorLiouvilleExistsPred10 A) → ∀ A, A ∈ mvpoly_poly_coeff_ne_zero_lem D 𝔩 ↔ ∃ c a v S, linearRecurrenceDef c a v S ∈ 𝔩 ∧ A = linearRecurrenceDef c a (v * D) (Dᵀ * S * D)

def SubmoduleAbsSumStruct : Prop := ∀ (κ : Type) [Fintype κ], ∃ e : ℕ, ∀ (ι : Type) (N : ℕ) (A : ι → κ → ℤ) (b : ι → ℤ),
  (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) →
  (∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ (N + 2) ^ e) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}) ∧
  ((∃ x : κ → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : κ → ℤ), 0 < q ∧ q ≤ (N + 2) ^ e ∧
    (∀ k, |z k| ≤ (N + 2) ^ e) ∧ ∀ i, ∑ k, A i k * z k = q * b i)
def IsSubmoduleAbsExistsPred44 : Prop := ∀ g r (c : ℝ), 0 < c → ∃ e : ℕ, ∀ (𝔩 : Lie (g + r)) T N, IsSubmoduleMatrixAbsLePred c T → ArtinGaloisNs1668 𝔩 T → MatrixLinearNs466 𝔩 N →
  ∃ (q : ℕ) (v₀ : MatrixLinearNs2262 g r ℤ) (s₀ : MatrixLinearNs1734 r ℤ) (h_step_hyp_27536 : Lie (g + r)), 0 < q ∧ q ≤ (N + 2) ^ e ∧ s₀.IsSymm ∧
    (∀ i j, |v₀ i j| ≤ (N + 2) ^ e) ∧ (∀ i j, |s₀ i j| ≤ (N + 2) ^ e) ∧
    CoreArithmeticNs3204 (combinatorics_graph_eq_lem_20 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) h_step_hyp_27536 𝔩 ∧ IsConvexMeasureLtPred g r ∈ h_step_hyp_27536.normalizer ∧
    (ConvexMeasureNs1540 𝔩 T → IsConvexMeasureLtPred g r ∈ h_step_hyp_27536) ∧ MatrixLinearNs1724 (tensorLiouvilleDef_20 h_step_hyp_27536).toSubmodule ((N + 2) ^ e) ∧ MatrixLinearNs1724 (submoduleAbsDef_2 h_step_hyp_27536) ((N + 2) ^ e) ∧
    MatrixLinearNs1724 (core_arithmetic_eq_lem_192 h_step_hyp_27536) ((N + 2) ^ e)
def PolynomialRingsNs1434 : Prop := ∀ g r, (∀ 𝔩 : Lie (g + r), ∃ N, MatrixLinearNs466 𝔩 N) ∧
  (∀ (c : ℝ) N, 0 < c → ∃ 𝒩 : Set (Lie (g + r)), 𝒩.Finite ∧ ∀ 𝔩 T, IsSubmoduleMatrixAbsLePred c T → MatrixLinearNs466 𝔩 N →
    (ConvexMeasureNs1540 𝔩 T → 𝔩 ∈ 𝒩) ∧ (ArtinGaloisNs1668 𝔩 T → ∃ h_step_hyp_27536 ∈ 𝒩, h_step_hyp_27536 ≤ 𝔩 ∧ ArtinGaloisNs1668 h_step_hyp_27536 T ∧ submoduleAbsDef h_step_hyp_27536 T = submoduleAbsDef 𝔩 T ∧ ∀ 𝔲, subsetEqualIndicator g 𝔲 ≤ 𝔩 → subsetEqualIndicator g 𝔲 ≤ h_step_hyp_27536)) ∧
  ∀ (Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + r))) 𝔥 T, (∀ γ ∈ Γ, MatrixLinearNs1276 γ) → ConvexMeasureNs1540 𝔥 T →
    ∀ T' ∈ absDef_574 g r, T' ∈ closure (abelian_heights_le_lem_94 Γ (submoduleAbsDef 𝔥 T)) → T' ∈ abelian_heights_le_lem_94 Γ (submoduleAbsDef 𝔥 T)
def MatrixLinearNs2180 : Prop := ∀ g (𝔫 : Lie g), ∃ t ∈ 𝔫, ∀ τ, MatrixLinearNs2372.ArtinGaloisNs1668 𝔫 τ → ∃ τ' ∈ MatrixLinearNs2372.submoduleAbsDef 𝔫 τ, artinGaloisDef_132 τ' * toR t = toR t * artinGaloisDef_132 τ' ∧
  ∀ A ∈ 𝔫, A * t = t * A → artinGaloisDef_132 τ' * toR A = toR A * artinGaloisDef_132 τ'
def IsFinrankLePred76 : Prop := ∀ g r (𝔮 𝔟 val_fld_1926 : Lie (g + r)) (𝔲 val_fld_1400 : Sub r) a a', ConvexMeasureNs80 𝔮 𝔟 val_fld_1926 val_fld_1400 → subsetEqualIndicator g 𝔲 ≤ 𝔟 → ConvexMeasureNs1540 𝔮 a →
  a' ∈ submoduleAbsDef 𝔟 a → ConvexMeasureNs1540 val_fld_1926 a' →
    finrankDef_12 (tensorLiouvilleDef_70 val_fld_1400 a') a' + finrankDef_12 (𝔟 ⊓ tensorLiouvilleDef_70 𝔲 a) a = finrankDef_12 (tensorLiouvilleDef_70 𝔲 a) a + Module.finrank ℚ val_fld_1400 ∧
    finrankDef_12 val_fld_1926 a' + finrankDef_12 𝔟 a = finrankDef_12 𝔮 a + Module.finrank ℚ val_fld_1400 ∧ submoduleAbsDef 𝔟 a ∩ submoduleAbsDef val_fld_1926 a' = submoduleAbsDef (subsetEqualIndicator g val_fld_1400) a'
end OptimalSubvarieties
