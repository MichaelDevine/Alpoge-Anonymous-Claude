import Proofs.ZetaLSeries.PureShimuraPolynomialRingsNs6
import Proofs.MatrixLinear.MatrixLinearNs642CombinatoricsGraphNs30

set_option autoImplicit false
noncomputable section
namespace PureShimura.Lie
open Matrix Complex
variable {n : ℕ} (L : MatrixMatrixSumStruct n)

def matrix_linear_le_of_matrix_lem_2 (R : Type) [CommRing R] (x y : Fin n → R) : Fin n → R := ad L R x *ᵥ y
def Sub {R : Type} [Field R] (U : Submodule R (Fin n → R)) : Prop := ∀ x ∈ U, ∀ y ∈ U, matrix_linear_le_of_matrix_lem_2 L R x y ∈ U
def MatrixLinearNs34 {R : Type} [CommRing R] (g : Matrix (Fin n) (Fin n) R) : Prop := IsUnit g ∧ ∀ x, g * ad L R x = ad L R (g *ᵥ x) * g

def matrixMatrixDef_250 (J : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := -(matrix_linear_mem_lem_2370 L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))
def pp (J : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) := LinearMap.ker (mulVecLin (1 + ad L ℝ J ^ 2))
def core_arithmetic_mem_lem_4 (J : Fin n → ℝ) : Set (Fin n → ℝ) := {b ∈ pp L J | (matrixMatrixDef_250 L J * (1 - ad L ℝ b ^ 2)).PosDef}
def MatrixLinearNs1182 (J b : Fin n → ℝ) : Fin n → ℝ := ((1 - ad L ℝ b)⁻¹ * (1 + ad L ℝ b)) *ᵥ J
def IsMvpolyPolyMvpolyLePred2 (J b : Fin n → ℝ) : Fin n → ℂ := mvpoly_poly_eq_lem_10 b + I • mvpoly_poly_eq_lem_10 (matrix_linear_le_of_matrix_lem_2 L ℝ J b)
def matrixDef_140 (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := 1 + ad L ℂ x + (2 : ℂ)⁻¹ • ad L ℂ x ^ 2
structure ArtinGaloisNs1316 (J b : Fin n → ℝ) {s : ℕ} (t : Fin s → ℝ) (c : Fin s → Fin n → ℝ) : Prop where
  sum : b = ∑ a, t a • c a
  pos : ∀ a, 0 < t a ∧ c a ≠ 0 ∧ c a ∈ pp L J ∧ ad L ℝ (c a) ^ 3 *ᵥ J = ad L ℝ (c a) *ᵥ J
  matrix_linear_eq_lem_5210 : ∀ a a', a ≠ a' → matrix_linear_le_of_matrix_lem_2 L ℝ (c a) (c a') = 0 ∧ matrix_linear_le_of_matrix_lem_2 L ℝ (c a) (matrix_linear_le_of_matrix_lem_2 L ℝ (c a') J) = 0
  IsConvexMeasureLtPred44 : ∀ ε : Fin s → ℤˣ, let A := ad L ℝ (∑ a, ε a • c a); A * (A ^ 2 - 1) * ((4 : ℝ) • A ^ 2 - 1) = 0
def MvpolyPolyCoeffStruct60 : Prop := ∀ n (L : MatrixMatrixSumStruct n), ∀ J ∈ matrix_linear_nonempty_lem_12 L, ∀ b ∈ pp L J, ∃ (s : ℕ) (t : Fin s → ℝ) (c : Fin s → Fin n → ℝ),
  ArtinGaloisNs1316 L J b t c ∧ (b ∈ core_arithmetic_mem_lem_4 L J ↔ ∀ a, t a < 1) ∧ ∀ U, Sub L U → (∀ x ∈ U, matrix_linear_le_of_matrix_lem_2 L ℝ J x ∈ U) → b ∈ U → ∀ a, c a ∈ U
def IsFinrankClosedConvexExistsPred : Prop := ∀ n (L : MatrixMatrixSumStruct n), ∀ J ∈ matrix_linear_nonempty_lem_12 L, Set.BijOn (MatrixLinearNs1182 L J) (core_arithmetic_mem_lem_4 L J) (matrix_linear_prop_of_mvpoly_poly_lem_2 L J) ∧ Convex ℝ (core_arithmetic_mem_lem_4 L J) ∧
  Bornology.IsBounded (core_arithmetic_mem_lem_4 L J) ∧ IsClosed (matrix_linear_prop_of_mvpoly_poly_lem_2 L J) ∧ Module.finrank ℝ (pp L J) = 2 * matrixLinearDef_510 L J ∧
  (∀ J' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J, ∃ Y ∈ pp L J, MatrixLinearNs34 L (NormedSpace.exp (ad L ℝ Y)) ∧ J' = NormedSpace.exp (ad L ℝ Y) *ᵥ J) ∧
  ∀ b ∈ core_arithmetic_mem_lem_4 L J, MatrixLinearNs34 L (matrixDef_140 L (IsMvpolyPolyMvpolyLePred2 L J b)) ∧ (∀ B, IsFrame L J J B → IsFrame L J (MatrixLinearNs1182 L J b) (matrixDef_140 L (IsMvpolyPolyMvpolyLePred2 L J b) * of B)) ∧
    ∀ U, Sub L U → (∀ x ∈ U, matrix_linear_le_of_matrix_lem_2 L ℝ J x ∈ U) → (MatrixLinearNs1182 L J b - J ∈ U ↔ b ∈ U)
def CoreArithmeticNs1244 : Prop := ∀ D : PolynomialRingsNs280, ∀ y ∈ D.X, matrix_linear_prop_of_mvpoly_poly_lem_2 D.L y = D.X ∧ pp D.L y = D.pp y ∧ ∀ b ∈ core_arithmetic_mem_lem_4 D.L y,
  D.co y (MatrixLinearNs1182 D.L y b) = IsMvpolyPolyMvpolyLePred2 D.L y b ∧ D.SchemesCurvesNs116 (IsMvpolyPolyMvpolyLePred2 D.L y b) y (MatrixLinearNs1182 D.L y b)
def MatrixLinearNs2598 : Prop := ∀ n (L : MatrixMatrixSumStruct n), ∀ J ∈ matrix_linear_nonempty_lem_12 L, ∀ b ∈ core_arithmetic_mem_lem_4 L J, ∀ s (t : Fin s → ℝ) c, ArtinGaloisNs1316 L J b t c → ∀ B, IsFrame L J J B →
  ((matrixDef_140 L (IsMvpolyPolyMvpolyLePred2 L J b) * of B)ᴴ * matrix_linear_mem_lem_2370 L ℂ * (matrixDef_140 L (IsMvpolyPolyMvpolyLePred2 L J b) * of B)).det =
    (∏ a, (1 - t a ^ 2) ^ (c a ⬝ᵥ matrix_linear_mem_lem_2370 L ℝ *ᵥ c a) : ℝ) * ((of B)ᴴ * matrix_linear_mem_lem_2370 L ℂ * of B).det
def MatrixLinearNs1244 : Prop := ∀ n (L : MatrixMatrixSumStruct n) (K : Type) [Field K] [CharZero K], (matrix_linear_nonempty_lem_12 L).Nonempty → ∀ U : Submodule K (Fin n → K),
  Sub L U → U ≠ ⊥ → (∀ x ∈ U, IsNilpotent (ad L K x)) → ∃ h : Fin n → K,
    let W := fun k : ℤ => Module.End.eigenspace (mulVecLin (ad L K h)) k
    ⨆ k, W k = ⊤ ∧ U ≤ ⨆ k > 0, W k ∧
      ∀ g, MatrixLinearNs34 L g → U.map (mulVecLin g) = U → (⨆ k > 0, W k).map (mulVecLin g) = ⨆ k > 0, W k

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
inductive AbsVariant (ϖ : ι → ℤ) : (ι → ℤ) → Prop
  | z : AbsVariant ϖ 0
  | s (m : ι → ℤ) (i : ι) : AbsVariant ϖ m → AbsVariant ϖ (m + Pi.single i ((ϖ - m ᵥ* A) i))
def ComplexAnalyticNs2 (v : ι → ℤ) : Prop := ∃ i m, AbsVariant A (A i) m ∧ v = Pi.single i 1 - m
def IsAbsLePred64 (μ : ι → ℤ) : Prop := ∀ v, ComplexAnalyticNs2 A v → |v ⬝ᵥ μ| ≤ 1
def IsMatrixLinearNeZeroPred30 (ϖ : ι → ℤ) : Prop := ϖ ≠ 0 ∧ IsAbsLePred64 Aᵀ ϖ
def IsMatrixLinearExistsPred280 (μ μ' : ι → ℤ) : Prop := ∃ m, AbsVariant Aᵀ μ m ∧ μ' = μ - A *ᵥ m
def CoreArithmeticNs6 (ϖ μ : ι → ℤ) : Prop := ∀ m m', AbsVariant A ϖ m → AbsVariant A ϖ m' → (m - m') ⬝ᵥ μ ≤ 1
structure CombinatoricsGraphAlgNs : Prop where
  two : ∀ i, A i i = 2
  neg : ∀ i j, i ≠ j → A i j ≤ 0
  pos : ∃ d : ι → ℤ, (∀ i, 0 < d i) ∧ (A * diagonal d).PosDef
  con : ∀ S : Set ι, S.Nonempty → (∀ i ∈ S, ∀ j, A i j ≠ 0 → j ∈ S) → S = Set.univ
def Is {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) : Prop := ∃ e : ι ≃ Fin r, reindex e e A = B
def Ab (𝓜 : Set (ι → ℤ)) : Prop := ∃ ϖ, IsMatrixLinearNeZeroPred30 A ϖ ∧ ∀ μ ∈ 𝓜, CoreArithmeticNs6 A ϖ μ
end
open CartanMatrix in
def IsMatrixLePred18 : Prop := ∀ r (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ), CombinatoricsGraphAlgNs M → Is M (A (r + 1)) ∨ Is M (B (r + 1)) ∨ Is M (C (r + 1)) ∨
  (3 ≤ r ∧ Is M (D (r + 1))) ∨ Is M E₆ ∨ Is M E₇ ∨ Is M E₈ ∨ Is M F₄ ∨ Is M G₂
open CartanMatrix in
def IsMatrixExistsPred228 : Prop := ∀ r (M : Matrix (Fin r) (Fin r) ℤ) (𝓜 : Set (Fin r → ℤ)), CombinatoricsGraphAlgNs M → (∀ μ ∈ 𝓜, IsAbsLePred64 M μ) → (∃ μ ∈ 𝓜, μ ≠ 0) →
  Ab M 𝓜 ∨ Is M E₆ ∨ Is M E₇ ∨ (4 ≤ r ∧ Is M (D r))

def CombinatoricsGraphNs366 (E : IntermediateField ℚ ℂ) : Prop := FiniteDimensional ℚ E ∧ (∃ a ∈ E, a.im ≠ 0) ∧
  ∀ σ : ℂ ≃+* ℂ, ∀ a ∈ E, σ a ∈ E ∧ σ (star a) = star (σ a)
structure MatrixLinearNs946 (J : Fin n → ℝ) (E : IntermediateField ℚ ℂ) {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    (U : Submodule ℚ (Fin n → ℚ)) where
  e : Fin r → Fin n → ℂ
  f : Fin r → Fin n → ℂ
  c : Fin r → ℂ
  μ : (ℂ ≃+* ℂ) → Fin r → ℤ
  matrix_linear_le_lem_378 : CombinatoricsGraphAlgNs A ∧ 0 < r
  mem : ∀ i, e i ≠ 0 ∧ (∀ k, e i k ∈ E ∧ f i k ∈ E) ∧ star (e i) = c i • f i
  rel : ∀ i j, matrix_linear_le_of_matrix_lem_2 L ℂ (matrix_linear_le_of_matrix_lem_2 L ℂ (e j) (f j)) (e i) = A i j • e i ∧ (i ≠ j → matrix_linear_le_of_matrix_lem_2 L ℂ (e i) (f j) = 0)
  matrix_linear_eq_lem_5466 : ∀ (σ : ℂ ≃+* ℂ) i, matrix_linear_le_of_matrix_lem_2 L ℂ (mvpoly_poly_eq_lem_10 J) (σ ∘ e i) = (I * μ σ i) • σ ∘ e i
  tor : ∀ (σ : ℂ ≃+* ℂ) i j, matrix_linear_le_of_matrix_lem_2 L ℂ (σ ∘ matrix_linear_le_of_matrix_lem_2 L ℂ (e i) (f i)) (matrix_linear_le_of_matrix_lem_2 L ℂ (e j) (f j)) = 0
  gen : IsLeast {W : Submodule ℂ (Fin n → ℂ) | Sub L W ∧ ∀ (σ : ℂ ≃+* ℂ) i, σ ∘ e i ∈ W}
    (Submodule.span ℂ ((fun (x : Fin n → ℚ) k => (x k : ℂ)) '' U))
  polyIdealPrimeDef : ∀ W : Submodule ℂ (Fin n → ℂ), Sub L W → (∀ i, e i ∈ W ∧ f i ∈ W) → ∀ (σ : ℂ ≃+* ℂ) i j,
    matrix_linear_le_of_matrix_lem_2 L ℂ (σ ∘ e i) (e j) ∈ W
variable {L}
def MatrixLinearNs946.Full {J E r U} {A : Matrix (Fin r) (Fin r) ℤ} (P : MatrixLinearNs946 L J E A U) : Prop := ∀ σ : ℂ ≃+* ℂ,
  (∀ a ∈ E, star a = a → σ a = a) ∨ ∀ i j, matrix_linear_le_of_matrix_lem_2 L ℂ (σ ∘ P.e i) (P.e j) = 0 ∧ matrix_linear_le_of_matrix_lem_2 L ℂ (σ ∘ P.e i) (P.f j) = 0
variable (L)
def ConvexMeasureNs18 : Prop := 0 < n ∧ ∀ U : Submodule ℚ (Fin n → ℚ), (∀ x, ∀ y ∈ U, matrix_linear_le_of_matrix_lem_2 L ℚ x y ∈ U) → U = ⊥ ∨ U = ⊤
def CoreArithmeticNs40 {m : ℕ} (L' : MatrixMatrixSumStruct m) (φ : Matrix (Fin n) (Fin m) ℤ) : Prop :=
  φ.rank = m ∧ ∀ x, φ * ad L' ℤ x = ad L ℤ (φ *ᵥ x) * φ
def matrixMatrixDef_34 {a b : Type} (φ : Matrix a b ℤ) : Matrix a b ℝ := φ.map Int.cast
def IsMatrixLinearExistsPred480 : Prop := ∀ n (L : MatrixMatrixSumStruct n), ∀ J ∈ matrix_linear_nonempty_lem_12 L, ConvexMeasureNs18 L → ∃ J' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J, ∃ E r A, CombinatoricsGraphNs366 E ∧
  ∃ P : MatrixLinearNs946 L J' E (r := r) A ⊤, ∀ σ, IsAbsLePred64 A (P.μ σ)
def IsMatrixExistsPred210 : Prop := ∀ m (L' : MatrixMatrixSumStruct m), ∀ J' ∈ matrix_linear_nonempty_lem_12 L', ∀ E' r A (P' : MatrixLinearNs946 L' J' E' (r := r) A ⊤) E, CombinatoricsGraphNs366 E' → CombinatoricsGraphNs366 E → E' ≤ E →
  ∃ (n : ℕ) (L : MatrixMatrixSumStruct n) (φ : Matrix (Fin n) (Fin m) ℤ), CoreArithmeticNs40 L L' φ ∧ matrixMatrixDef_34 φ *ᵥ J' ∈ matrix_linear_nonempty_lem_12 L ∧
    ∃ P : MatrixLinearNs946 L (matrixMatrixDef_34 φ *ᵥ J') E A ⊤, P.Full ∧ P.μ = P'.μ
def PolynomialRingsStruct36 : Prop := ∀ n (L : MatrixMatrixSumStruct n), ∀ J ∈ matrix_linear_nonempty_lem_12 L, ∀ E r A (P : MatrixLinearNs946 L J E (r := r) A ⊤), CombinatoricsGraphNs366 E → P.Full →
  ∀ μ : (ℂ ≃+* ℂ) → Fin r → ℤ, (∀ σ, IsMatrixLinearExistsPred280 A (P.μ σ) (μ σ)) → (∀ σ σ', (∀ a ∈ E, σ' a = star (σ a)) → μ σ' = -μ σ) →
    ∃ J' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J, ∃ P' : MatrixLinearNs946 L J' E A ⊤, P'.Full ∧ P'.μ = μ
def IsPolynomialRingsExistsPred364 : Prop := ∀ n (L : MatrixMatrixSumStruct n), ∀ J ∈ matrix_linear_nonempty_lem_12 L, ∀ E r A (P : MatrixLinearNs946 L J E (r := r) A ⊤), CombinatoricsGraphNs366 E →
  ((J = 0 ∨ Ab A (Set.range P.μ)) ↔ ∃ g m, Nonempty (MatrixLinearNs642.CombinatoricsGraphNs30 L J g m))
structure MatrixLinearNs1300 (J : Fin n → ℝ) (E : IntermediateField ℚ ℂ) (U : Submodule ℚ (Fin n → ℚ)) : Prop where
  core_arithmetic_eq_lem_13896 : ∃ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : MatrixLinearNs946 L J E A U), 3 ≤ r ∧ P.Full ∧ Ab A (Set.range P.μ) ∧
    ∃ σ v w, ComplexAnalyticNs2 A v ∧ ComplexAnalyticNs2 A w ∧ v ⬝ᵥ P.μ σ = 1 ∧ w ⬝ᵥ P.μ σ = 1 ∧ v ≠ w ∧ ¬ ComplexAnalyticNs2 A (v - w)
  inv : ∃ t : Matrix (Fin n) (Fin n) ℚ, MatrixLinearNs34 L t ∧ t * t = 1 ∧ (∀ x ∈ U, t *ᵥ x = x) ∧ ∀ x ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J,
    t.map (Rat.cast : ℚ → ℝ) *ᵥ x = x ↔ x - J ∈ Submodule.span ℝ ((fun (y : Fin n → ℚ) k => (y k : ℝ)) '' U)
def IsMatrixLinearExistsPred224 : Prop := ∀ n (L : MatrixMatrixSumStruct n), ∀ J ∈ matrix_linear_nonempty_lem_12 L, ∀ E r A (P : MatrixLinearNs946 L J E (r := r) A ⊤), CombinatoricsGraphNs366 E → P.Full → J ≠ 0 →
  ¬ Ab A (Set.range P.μ) → ∃ J' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J, ∃ U₁ U₂, MatrixLinearNs1300 L J' E U₁ ∧ MatrixLinearNs1300 L J' E U₂ ∧ ∃ y, matrix_linear_le_of_matrix_lem_2 L ℝ y J' = 0 ∧
    let S := fun U : Submodule ℚ (Fin n → ℚ) => Submodule.span ℝ ((fun (x : Fin n → ℚ) k => (x k : ℝ)) '' U)
    pp L J' ≤ S U₁ ⊔ (S U₂).map (mulVecLin (NormedSpace.exp (ad L ℝ y)))
def IsMatrixAbsIffPred2 : Prop := ∀ n (L : MatrixMatrixSumStruct n), ∀ J ∈ matrix_linear_nonempty_lem_12 L, ∀ E r A U (P : MatrixLinearNs946 L J E (r := r) A U), CombinatoricsGraphNs366 E →
  ∃ (m : ℕ) (L' : MatrixMatrixSumStruct m) (φ : Matrix (Fin n) (Fin m) ℤ), ∃ J' ∈ matrix_linear_nonempty_lem_12 L', CoreArithmeticNs40 L L' φ ∧ ad L ℝ (J - matrixMatrixDef_34 φ *ᵥ J') * matrixMatrixDef_34 φ = 0 ∧
    (∀ x, submoduleDef_248 x ∈ U ↔ ∃ y, x = φ *ᵥ y) ∧ (fun y => J + matrixMatrixDef_34 φ *ᵥ (y - J')) '' matrix_linear_prop_of_mvpoly_poly_lem_2 L' J' = {x ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J | x - J ∈ matrixLinearDef_666 U} ∧
    (∃ q : ℚ, 0 < q ∧ (matrixMatrixDef_34 φ)ᵀ * matrix_linear_mem_lem_2370 L ℝ * matrixMatrixDef_34 φ = q • matrix_linear_mem_lem_2370 L' ℝ) ∧ ∃ P' : MatrixLinearNs946 L' J' E A ⊤, P'.μ = P.μ ∧ (P.Full → P'.Full)

section
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {H : LieSubalgebra ℂ 𝔤} {r : ℕ} (b : LieAlgebra.Basis (Fin r) H)
def polynomial_rings_exists_lem (x : 𝔤) : Submodule ℂ 𝔤 := ⨆ k : ℤ, Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) k
def convexMeasureDef_14 (𝔥 : LieSubalgebra ℂ 𝔤) : Set (Fin r → ℤ) := {μ | IsAbsLePred64 b.A μ ∧ ∃ x ∈ 𝔥 ⊓ H, ∀ i, ⁅x, b.e i⁆ = μ i • b.e i}
def PolynomialRingsNs6 (H 𝔥 : LieSubalgebra ℂ 𝔤) : Prop := (∀ x ∈ 𝔥, (∀ y ∈ 𝔥, killingForm ℂ 𝔤 x y = 0) → x = 0) ∧
  (∀ x ∈ 𝔥, (∀ y ∈ 𝔥 ⊓ H, ⁅x, y⁆ = 0) → x ∈ H) ∧ (𝔥 ⊓ H).toSubmodule ≤ Submodule.span ℂ {x ∈ 𝔥 ⊓ H | polynomial_rings_exists_lem x = ⊤}
end
def IsMatrixLinearPropPred20 (P : ∀ {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {H : LieSubalgebra ℂ 𝔤} {r : ℕ}, LieAlgebra.Basis (Fin r) H → Prop) :
    Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsSimple ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) r
  (b : LieAlgebra.Basis (Fin r) H), P b
def IsSubmoduleExistsPred80 : Prop := IsMatrixLinearPropPred20 fun {𝔤 _ _ H _} b => ∀ 𝔥, PolynomialRingsNs6 H 𝔥 → 𝔥 ≠ ⊤ → (∃ μ ∈ convexMeasureDef_14 b 𝔥, μ ≠ 0) → ¬ Ab b.A (convexMeasureDef_14 b 𝔥) →
  ∃ x ∈ 𝔥 ⊓ H, polynomial_rings_exists_lem x ≠ ⊤ ∧ ∃ 𝔰 : LieSubalgebra ℂ 𝔤, 𝔰 ≠ ⊥ ∧ LieAlgebra.IsKilling ℂ 𝔰 ∧ 𝔥 ≤ 𝔰.normalizer ∧ 𝔰.toSubmodule ≤ polynomial_rings_exists_lem x
def ArtinGaloisStruct8 : Prop := IsMatrixLinearPropPred20 fun {𝔤 _ _ _ r} b => ∀ ϖ, IsMatrixLinearNeZeroPred30 b.A ϖ → ∃ (s : Finset (Fin r → ℤ)) (ρ : 𝔤 →ₗ[ℂ] Matrix s s ℂ),
  (∀ m, m ∈ s ↔ AbsVariant b.A ϖ m) ∧ (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧ ∀ i,
    ρ (b.e i) = (of fun m m' : s => if m'.1 = m.1 + Pi.single i 1 then 1 else 0) ∧ ρ (b.f i) = (ρ (b.e i))ᵀ

def MatrixLinearNs30 : Prop := ∃ S : Set (Fin n), (∀ i ∈ S, (L.c i).IsDiag) ∧ ∀ j, j ∈ S ↔ ∀ i ∈ S, L.c i j j = 0
def CoreArithmeticNs2082 : Prop := ∀ n, ∃ (c : ℕ) (𝒮 : Set (MatrixMatrixSumStruct n)), 𝒮.Finite ∧ (∀ L₀ ∈ 𝒮, MatrixLinearNs30 L₀) ∧
  ∀ (R : Type) [CommRing R] [IsDomain R] [HenselianLocalRing R] [IsAlgClosed (IsLocalRing.ResidueField R)],
    IsUnit (c.factorial : R) → ∀ C : Fin n → Matrix (Fin n) (Fin n) R, (∀ i j k, C i k j = -C j k i) →
      (∀ i j, C i * C j - C j * C i = ∑ k, C i k j • C k) → IsUnit (of fun i j => (C i * C j).trace).det →
        ∃ L₀ ∈ 𝒮, ∃ P : Matrix (Fin n) (Fin n) R, IsUnit P ∧ ∀ x, P * ad L₀ R x = (∑ k, (P *ᵥ x) k • C k) * P

end PureShimura.Lie
